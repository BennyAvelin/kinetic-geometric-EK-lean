/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsIdentitiesSmoothIdentities
public import GeometricKineticEK.Frozen.Defs.adjOp
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.Wkp.ApproximateIdentity
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! # Compactly supported C¹,¹ kinetic Cauchy--Schwarz identities

Equation (cp:eq:kinetic-cs-identities). -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open TopologicalSpace
open scoped Convolution Gradient InnerProductSpace ENNReal Topology ContDiff Laplacian

namespace GKEK.Internal.Diffusive

/- The two private Sobolev helpers below are adapted verbatim from
   `GeometricKineticEK/Helper/Std/StdSobolevMollification.lean` (Apache-2.0; Benny Avelin, 2026).
   They provide the mollification of compactly supported Sobolev functions locally. -/

private theorem stdSobolevMollificationApproximation
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (K : Set E) (hK : IsCompact K) {ι : Type*} [Finite ι]
    (Ki : ι → Set E) (hKi : ∀ i, IsCompact (Ki i))
    (Oi : ι → Set E) (hOi : ∀ i, IsOpen (Oi i)) (hKiOi : ∀ i, Ki i ⊆ Oi i)
    (ci : ι → ℝ) (k : ℕ) (u : TauCeti.Wkp volume ⊤ 1 k)
    (hzero : ∀ᵐ x ∂volume, x ∉ K → TauCeti.Wkp.value k u x = 0)
    (hconstant : ∀ i, ∀ᵐ x ∂(volume.restrict (Oi i)),
      TauCeti.Wkp.value k u x = ci i) :
    ∃ φ : ℕ → ContDiffBump (0 : E),
      Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0) ∧
      (∀ j, (φ (j + 1)).rOut ≤ (φ j).rOut) ∧
      ∃ K' : Set E, IsCompact K' ∧ K ⊆ K' ∧
        ∃ V : ι → Set E,
          (∀ i, IsOpen (V i) ∧ Ki i ⊆ V i ∧ V i ⊆ Oi i) ∧
          ∃ v : ℕ → E → ℝ,
            (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ tsupport (v j) ⊆ K' ∧
              (∀ i x, x ∈ V i → v j x = ci i) ∧
              (fun x ↦ TauCeti.Wkp.value k
                ((TauCeti.Wkp.normedBumpL (p := (1 : ℝ≥0∞)) (by norm_num) (φ j) k) u) x)
                =ᵐ[volume] v j) ∧
            Tendsto (fun j ↦ TauCeti.Wkp.normedBumpL
              (p := (1 : ℝ≥0∞)) (by norm_num) (φ j) k u) atTop (𝓝 u) := by
  classical
  let indices : Finset ι := @Finset.univ ι (Fintype.ofFinite ι)
  let δi : ι → ℝ := fun i => Classical.choose
    ((hKi i).exists_cthickening_subset_open (hOi i) (hKiOi i))
  have hδi : ∀ i, 0 < δi i ∧ Metric.cthickening (δi i) (Ki i) ⊆ Oi i := by
    intro i
    exact Classical.choose_spec
      ((hKi i).exists_cthickening_subset_open (hOi i) (hKiOi i))
  let S : ℝ := ∑ i ∈ indices, (δi i)⁻¹
  let δ : ℝ := (1 + S)⁻¹
  have hδpos : 0 < δ := by
    dsimp [δ]
    have hS : 0 ≤ S := Finset.sum_nonneg fun i _ => (inv_nonneg.mpr (le_of_lt (hδi i).1))
    positivity
  have hSnonneg : 0 ≤ S := by
    dsimp [S]
    exact Finset.sum_nonneg fun i _ => inv_nonneg.mpr (le_of_lt (hδi i).1)
  have hδle : ∀ i, δ ≤ δi i := by
    intro i
    have hi : 0 < δi i := (hδi i).1
    have hsum : (δi i)⁻¹ ≤ S := by
      dsimp [S]
      exact Finset.single_le_sum
        (fun j _ => inv_nonneg.mpr (le_of_lt (hδi j).1)) (by simp [indices])
    dsimp only [δ]
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul : 1 ≤ S * δi i := by
      calc
        1 = (δi i)⁻¹ * δi i := by rw [inv_mul_cancel₀ (ne_of_gt hi)]
        _ ≤ S * δi i := mul_le_mul_of_nonneg_right hsum hi.le
    nlinarith [mul_nonneg hSnonneg hi.le]
  let φ : ℕ → ContDiffBump (0 : E) := fun j =>
    let R : ℝ := δ / (2 * ((j : ℝ) + 1))
    ⟨R / 2, R, by positivity, half_lt_self (by positivity)⟩
  have hφlim : Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0) := by
    have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (δ / 2))
    simpa [φ, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using ht
  have hφmono : ∀ j, (φ (j + 1)).rOut ≤ (φ j).rOut := by
    intro j
    dsimp [φ]
    have hδ := le_of_lt hδpos
    have hden : 2 * ((j : ℝ) + 1) ≤ 2 * (((j + 1 : ℕ) : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_one]
      nlinarith
    exact div_le_div_of_nonneg_left hδ (by positivity) hden
  have hφsmall : ∀ j, (φ j).rOut ≤ δ / 2 := by
    intro j
    dsimp [φ]
    have hden : 2 ≤ 2 * ((j : ℝ) + 1) := by nlinarith
    exact div_le_div_of_nonneg_left (le_of_lt hδpos) (by positivity) hden
  let V : ι → Set E := fun i => Metric.thickening (δi i / 2) (Ki i)
  have hVopen : ∀ i, IsOpen (V i) := fun _ => Metric.isOpen_thickening
  have hKiV : ∀ i, Ki i ⊆ V i := by
    intro i x hx
    rw [Metric.mem_thickening_iff]
    exact ⟨x, hx, by simpa using half_pos (hδi i).1⟩
  have hVOi : ∀ i, V i ⊆ Oi i := by
    intro i x hx
    exact ((Metric.thickening_subset_cthickening (δi i / 2) (Ki i)).trans
      ((Metric.cthickening_mono (by nlinarith [(hδi i).1] : δi i / 2 ≤ δi i) (Ki i)).trans
        (hδi i).2)) hx
  let K' : Set E := Metric.cthickening 1 K
  have hK' : IsCompact K' := hK.cthickening
  let f : E → ℝ := TauCeti.Wkp.value k u
  let gK : E → ℝ := K.indicator f
  have hfK : f =ᵐ[volume] gK := by
    filter_upwards [hzero] with x hx
    by_cases hxK : x ∈ K
    · simp [gK, hxK]
    · have hx0 : f x = 0 := by simpa [f] using hx hxK
      simp [gK, hxK, hx0]
  let ψ : ℕ → E → ℝ := fun j =>
    (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hψsmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (ψ j) := by
    intro j
    have hfmem : MemLp f 1 volume := by
      simpa [f, Measure.restrict_univ] using (Lp.memLp (TauCeti.Wkp.value k u))
    exact (φ j).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ j).contDiff_normed
      (hfmem.locallyIntegrable Fact.out)
  have hψsupport : ∀ j, tsupport (ψ j) ⊆ K' := by
    intro j
    have hconv : ψ j = (φ j).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] gK := by
      exact MeasureTheory.convolution_congr (L := ContinuousLinearMap.lsmul ℝ ℝ)
        (Filter.Eventually.of_forall fun _ => rfl) hfK
    have hsupp : Function.support (ψ j) ⊆ K' := by
      rw [hconv]
      refine (MeasureTheory.support_convolution_subset
        (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
      rintro z ⟨a, ha, b, hb, rfl⟩
      have ha1 : dist a 0 ≤ 1 := by
        rw [(φ j).support_normed_eq, Metric.mem_ball, dist_zero_right] at ha
        calc
          dist a 0 = ‖a‖ := dist_zero_right a
          _ ≤ (φ j).rOut := ha.le
          _ ≤ δ / 2 := hφsmall j
          _ ≤ 1 := by
            have hδ1 : δ ≤ 1 := by
              rw [show δ = (1 + S)⁻¹ by rfl, inv_le_one₀ (by positivity)]
              linarith
            linarith
      have hbK : b ∈ K := by
        by_contra hbK
        exact hb (by simp [gK, hbK])
      apply Metric.mem_cthickening_of_dist_le (a + b) b 1 K hbK
      simpa [dist_eq_norm, add_sub_cancel_right] using ha1
    simpa only [tsupport] using closure_minimal hsupp hK'.isClosed
  have hψconstant : ∀ j i x, x ∈ V i → ψ j x = ci i := by
    intro j i x hx
    have hball : Metric.ball x (φ j).rOut ⊆ Oi i := by
      intro y hy
      have hy' : y ∈ Metric.thickening ((φ j).rOut) (V i) := by
        exact Metric.ball_subset_thickening (x := x) hx _ hy
      have hsum : (φ j).rOut + δi i / 2 ≤ δi i := by
        have := hφsmall j
        have := hδle i
        nlinarith
      have hthick : y ∈ Metric.thickening ((φ j).rOut + δi i / 2) (Ki i) := by
        exact (Metric.thickening_thickening_subset (φ j).rOut (δi i / 2) (Ki i))
          (by simpa [V] using hy')
      have hsub : Metric.thickening ((φ j).rOut + δi i / 2) (Ki i) ⊆
          Metric.cthickening (δi i) (Ki i) :=
        (Metric.thickening_subset_cthickening _ _).trans (Metric.cthickening_mono hsum _)
      exact (hδi i).2 (hsub hthick)
    have hxO : x ∈ Oi i := hVOi i hx
    have hg : ∀ y ∈ Metric.ball x (φ j).rOut,
        (if y ∈ Oi i then ci i else f y) = (if x ∈ Oi i then ci i else f x) := by
      intro y hy
      simp [hball hy, hxO]
    have hconv := ContDiffBump.normed_convolution_eq_right
      (μ := volume) (φ := φ j) (x₀ := x) hg
    have hae : f =ᵐ[volume] fun y => if y ∈ Oi i then ci i else f y := by
      have hc := (ae_restrict_iff' (hOi i).measurableSet).1 (hconstant i)
      filter_upwards [hc] with y hy
      by_cases hyO : y ∈ Oi i
      · simp [f, hyO, hy hyO]
      · simp [hyO]
    have hconv' := MeasureTheory.convolution_congr
      (f := (φ j).normed volume) (f' := (φ j).normed volume)
      (g := f) (g' := fun y => if y ∈ Oi i then ci i else f y)
      (L := ContinuousLinearMap.lsmul ℝ ℝ)
      (Filter.Eventually.of_forall fun _ => rfl) hae
    rw [← hconv'] at hconv
    simpa [hxO] using hconv
  have hψae : ∀ j,
      (fun x ↦ TauCeti.Wkp.value k
        ((TauCeti.Wkp.normedBumpL (p := (1 : ℝ≥0∞)) (by norm_num) (φ j) k) u) x)
        =ᵐ[volume] ψ j := by
    intro j
    rw [TauCeti.Wkp.value_normedBumpL]
    simpa [ψ, Measure.restrict_univ] using
      (TauCeti.normedBumpLp_ae_eq_convolution (p := (1 : ℝ≥0∞)) (by norm_num)
        (φ j) (Lp.memLp (TauCeti.Wkp.value k u)))
  refine ⟨φ, hφlim, hφmono, K', hK', ?_, V, ?_, ψ, ?_, ?_⟩
  · intro x hx
    apply Metric.mem_cthickening_of_dist_le x x 1 K hx
    simp
  · intro i
    exact ⟨hVopen i, hKiV i, hVOi i⟩
  · intro j
    exact ⟨hψsmooth j, hψsupport j, hψconstant j, hψae j⟩
  · exact TauCeti.Wkp.tendsto_normedBumpL (p := (1 : ℝ≥0∞)) (by norm_num)
      hφlim k u

private theorem stdSobolevMollificationLift
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] :
    ∀ f : E → ℝ, HasCompactSupport f → ContDiff ℝ 1 f →
      LocallyLipschitzOn Set.univ (fderiv ℝ f) →
      ∃ w : TauCeti.Wkp volume ⊤ 1 2,
        (fun x ↦ TauCeti.Wkp.value 2 w x) =ᵐ[volume] f ∧
        (fun x ↦ TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x)
          =ᵐ[volume] gradient f ∧
        (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x)
          =ᵐ[volume] (fun x ↦ fderiv ℝ (gradient f) x) := by
  classical
  intro f hcompact hf hLip
  have hgradLip : LocallyLipschitzOn Set.univ (gradient f) := by
    have hgrad : gradient f = fun x => (InnerProductSpace.toDual ℝ E).symm
        (fderiv ℝ f x) := TauCeti.gradient_eq_toDual_symm_comp_fderiv f
    intro x _
    obtain ⟨C, s, hs, hC⟩ := hLip (Set.mem_univ x)
    refine ⟨C, s, hs, ?_⟩
    have hcomp : LipschitzOnWith C
        (fun y => (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f y)) s := by
      have h := ((InnerProductSpace.toDual ℝ E).symm.lipschitzWith).comp_lipschitzOnWith hC
      change LipschitzOnWith C
        (((InnerProductSpace.toDual ℝ E).symm) ∘ fderiv ℝ f) s
      simpa only [one_mul] using h
    intro y hy z hz
    simpa only [hgrad] using hcomp hy hz
  have hweakGrad : TauCeti.HasWeakFDerivOn volume ⊤
      (gradient f) (fderiv ℝ (gradient f)) :=
    hgradLip.hasWeakFDerivOn_fderiv
  obtain ⟨u, hu, hgrad, -, -⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasCompactSupport
      (mu := volume) (p := (1 : ℝ≥0∞)) hf hcompact
  let b := stdOrthonormalBasis ℝ E
  have hcomponent : ∀ i j : Fin (Module.finrank ℝ E),
      ∃ d : Lp ℝ 1 (volume.restrict (⊤ : Opens E)),
        TauCeti.HasWeakLineDerivOn volume ⊤
          (fun x => ⟪TauCeti.W1p.gradient u x, b j⟫_ℝ) d (b i) := by
    intro i j
    let D : E → ℝ := fun x => ⟪fderiv ℝ (gradient f) x (b i), b j⟫_ℝ
    let T : (E →L[ℝ] E) →L[ℝ] ℝ :=
      (innerSL ℝ (b j)).comp (ContinuousLinearMap.apply ℝ E (b i))
    have hDloc : LocallyIntegrableOn D Set.univ (volume.restrict (⊤ : Opens E)) := by
      have h := T.locallyIntegrableOn_comp hweakGrad.locallyIntegrableOn_deriv
      simpa [D, T, Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.apply_apply, real_inner_comm] using h
    have hDsupport : HasCompactSupport D := by
      have hgradCompact : HasCompactSupport (gradient f) := hcompact.gradient
      have hEvalCompact : HasCompactSupport (fun x => fderiv ℝ (gradient f) x (b i)) :=
        hgradCompact.fderiv_apply (𝕜 := ℝ) (b i)
      have hsupport : Function.support D ⊆
          Function.support (fun x => fderiv ℝ (gradient f) x (b i)) := by
        intro x hx
        rw [Function.mem_support] at hx ⊢
        intro hz
        apply hx
        simp [D, hz]
      exact hEvalCompact.mono hsupport
    have hDint : Integrable D (volume.restrict (⊤ : Opens E)) := by
      apply (integrableOn_iff_integrable_of_support_subset (subset_tsupport D)).mp
      have hDloc' : LocallyIntegrableOn D (tsupport D)
          (volume.restrict (⊤ : Opens E)) :=
        hDloc.mono_set (subset_univ _)
      exact hDloc'.integrableOn_isCompact hDsupport
    have hDmem : MemLp D 1 (volume.restrict (⊤ : Opens E)) := by
      exact MeasureTheory.memLp_one_iff_integrable.mpr hDint
    have hDweak : TauCeti.HasWeakLineDerivOn volume ⊤
        (fun x => ⟪gradient f x, b j⟫_ℝ) D (b i) := by
      have h := (hweakGrad.clm_comp (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)
      simpa [D, real_inner_comm] using h
    refine ⟨hDmem.toLp D, ?_⟩
    have hDrep : (hDmem.toLp D : E → ℝ) =ᵐ[volume.restrict (⊤ : Opens E)] D :=
      hDmem.coeFn_toLp
    have hsource : (fun x => ⟪gradient f x, b j⟫_ℝ) =ᵐ[volume.restrict (⊤ : Opens E)]
        (fun x => ⟪TauCeti.W1p.gradient u x, b j⟫_ℝ) := by
      filter_upwards [show TauCeti.W1p.gradient u =ᵐ[volume.restrict (⊤ : Opens E)]
          gradient f by simpa [Measure.restrict_univ] using hgrad] with x hx
      rw [← hx]
    exact (hDweak.congr_ae_deriv hDrep.symm).congr_ae hsource
  obtain ⟨w, hlow⟩ := TauCeti.W1p.exists_lowerOrder_eq_of_forall_hasWeakLineDerivOn
    (mu := volume) (Omega := ⊤) (p := (1 : ℝ≥0∞)) u b hcomponent
  have hvalue : (fun x => TauCeti.Wkp.value 2 w x) =ᵐ[volume] f := by
    have hvalueLp : TauCeti.Wkp.value 2 w = TauCeti.Wkp.value 1
        (TauCeti.Wkp.lowerOrder 1 w) := by rw [TauCeti.Wkp.value_succ]
    have hvalueOne : TauCeti.Wkp.value 1
        (show TauCeti.Wkp volume ⊤ 1 1 from u) = TauCeti.W1p.value u :=
      TauCeti.Wkp.value_one (show TauCeti.Wkp volume ⊤ 1 1 from u)
    have hu1 : (fun x => TauCeti.Wkp.value 1
        (show TauCeti.Wkp volume ⊤ 1 1 from u) x) =ᵐ[volume] f := by
      rw [hvalueOne]
      exact hu
    rw [hvalueLp, hlow]
    change (fun x => TauCeti.Wkp.value 1
      (show TauCeti.Wkp volume ⊤ 1 1 from u) x) =ᵐ[volume] f
    exact hu1
  have hgradientZero : TauCeti.Wkp.iteratedGradient 0
      (show TauCeti.Wkp volume ⊤ 1 1 from u) = TauCeti.W1p.gradient u :=
    TauCeti.Wkp.iteratedGradient_zero (show TauCeti.Wkp volume ⊤ 1 1 from u)
  have hgrad1 : (fun x => TauCeti.Wkp.iteratedGradient 0
      (show TauCeti.Wkp volume ⊤ 1 1 from u) x) =ᵐ[volume] gradient f := by
    rw [hgradientZero]
    exact hgrad
  have hgradient :
      (fun x => TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x)
        =ᵐ[volume] gradient f := by
    rw [hlow]
    change (fun x => TauCeti.Wkp.iteratedGradient 0
      (show TauCeti.Wkp volume ⊤ 1 1 from u) x) =ᵐ[volume] gradient f
    exact hgrad1
  have hweakW : TauCeti.HasWeakFDerivOn volume ⊤
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))
      (TauCeti.Wkp.iteratedGradient 1 w) :=
    TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 w
  have hessian :
      (fun x => TauCeti.Wkp.iteratedGradient 1 w x)
        =ᵐ[volume] (fun x => fderiv ℝ (gradient f) x) := by
    have hgradientRestrict :
        (fun x => TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x)
          =ᵐ[volume.restrict (⊤ : Opens E)] gradient f := by
      simpa [Measure.restrict_univ] using hgradient
    have hEq := (hweakGrad.ae_eq (hweakW.congr_ae hgradientRestrict)).symm
    simpa [Measure.restrict_univ] using hEq
  exact ⟨w, hvalue, hgradient, hessian⟩

private def kineticCsTiltedEllipsoidMap {d : ℕ} (q : GKEK.Pos d) (θ : ℝ) :
    GKEK.Phase d ≃ₜ GKEK.Phase d where
  toFun := fun x => GKEK.Phase.mk (x.q - q) (x.p + θ • (x.q - q))
  invFun := fun x => GKEK.Phase.mk (x.q + q) (x.p - θ • x.q)
  left_inv := by
    intro x
    apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    ext <;> simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  right_inv := by
    intro x
    apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
    ext <;> simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  continuous_toFun := by
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
      exact continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
      exact continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have htheta : Continuous (fun _ : GKEK.Phase d => θ) := continuous_const
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
        (x.q - q, x.p + θ • (x.q - q)))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp
      ((hq.sub continuous_const).prodMk
        (hp.add (htheta.smul (hq.sub continuous_const))))
  continuous_invFun := by
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).1)
      exact continuous_fst.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
      change Continuous (fun x : GKEK.Phase d =>
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x).2)
      exact continuous_snd.comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous
    have htheta : Continuous (fun _ : GKEK.Phase d => θ) := continuous_const
    change Continuous (fun x : GKEK.Phase d =>
      (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm
        (x.q + q, x.p - θ • x.q))
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.continuous.comp
      ((hq.add continuous_const).prodMk (hp.sub (htheta.smul hq)))

private theorem kineticCsTiltedEllipsoidCompact {d : ℕ} (q : GKEK.Pos d)
    (θ r : ℝ) (hr : 0 < r) : IsCompact (GKEK.tiltedEllipsoid q θ r) := by
  let F := kineticCsTiltedEllipsoidMap q θ
  have hnorm (x : GKEK.Phase d) :
      ‖F x‖ ^ 2 = ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 := by
    rw [show F x = GKEK.Phase.mk (x.q - q) (x.p + θ • (x.q - q)) by rfl]
    rw [WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hpre : GKEK.tiltedEllipsoid q θ r =
      F ⁻¹' Metric.closedBall (0 : GKEK.Phase d) r := by
    ext x
    change (‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ r ^ 2) ↔
      dist (F x) 0 ≤ r
    rw [dist_zero_right, ← hnorm x]
    exact sq_le_sq₀ (norm_nonneg _) hr.le
  have himage : F ⁻¹' Metric.closedBall (0 : GKEK.Phase d) r =
      F.symm '' Metric.closedBall (0 : GKEK.Phase d) r := by
    ext x
    constructor
    · intro hx
      exact ⟨F x, hx, F.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  rw [hpre, himage]
  exact (isCompact_closedBall _ _).image F.symm.continuous

private theorem kineticCsLiftApproximation {d : ℕ} (qA qB : GKEK.Pos d)
    (A B : Set (GKEK.Phase d))
    (hA : ∃ θ r, 0 < θ ∧ 0 < r ∧ A = GKEK.tiltedEllipsoid qA θ r)
    (hB : ∃ θ r, 0 < θ ∧ 0 < r ∧ B = GKEK.tiltedEllipsoid qB θ r)
    (u : GKEK.Phase d → ℝ) (huSupport : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u) (hLip : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ)
    (OA OB : Set (GKEK.Phase d)) (hOA : IsOpen OA) (hOB : IsOpen OB)
    (hAOA : A ⊆ OA) (hBOB : B ⊆ OB) (hDisj : Disjoint OA OB)
    (hAu : ∀ x ∈ OA, u x = 1) (hBu : ∀ x ∈ OB, u x = 0) :
    ∃ w : TauCeti.Wkp volume ⊤ 1 2,
      (fun x => TauCeti.Wkp.value 2 w x) =ᵐ[volume] u ∧
      (fun x => TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 w) x) =ᵐ[volume] gradient u ∧
      (fun x => TauCeti.Wkp.iteratedGradient 1 w x) =ᵐ[volume]
        (fun x => fderiv ℝ (gradient u) x) ∧
      ∃ φ : ℕ → ContDiffBump (0 : GKEK.Phase d),
        Tendsto (fun j => (φ j).rOut) atTop (𝓝 0) ∧
        ∃ K' : Set (GKEK.Phase d), IsCompact K' ∧
          tsupport u ⊆ K' ∧
          ∃ v : ℕ → GKEK.Phase d → ℝ,
            (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j)) ∧
            (∀ j, tsupport (v j) ⊆ K') ∧
            (∀ j, GKEK.Internal.Capacity.IsKineticBoundaryC2Lifting A B (v j)) ∧
            (∀ j, (fun x => TauCeti.Wkp.value 2
              ((TauCeti.Wkp.normedBumpL (p := (1 : ℝ≥0∞)) (by norm_num)
                (φ j) 2) w) x) =ᵐ[volume] v j) ∧
            Tendsto (fun j => TauCeti.Wkp.normedBumpL
              (p := (1 : ℝ≥0∞)) (by norm_num) (φ j) 2 w) atTop (𝓝 w) := by
  classical
  obtain ⟨C, hC⟩ := hLip
  have hlocal : LocallyLipschitzOn Set.univ (fderiv ℝ u) := by
    intro x hx
    exact ⟨C, Set.univ, by simp, hC⟩
  obtain ⟨w, hwValue, hwGradient, hwHessian⟩ :=
    stdSobolevMollificationLift u huSupport hu hlocal
  let K : Set (GKEK.Phase d) := tsupport u
  have hK : IsCompact K := huSupport
  have hzero : ∀ᵐ x ∂volume, x ∉ K → TauCeti.Wkp.value 2 w x = 0 := by
    filter_upwards [hwValue] with x hx hxK
    have hu0 : u x = 0 := by
      have hx' : x ∉ Function.support u := fun h => hxK (subset_tsupport u h)
      exact not_ne_iff.mp (by simpa [Function.mem_support] using hx')
    rw [hx, hu0]
  let Ki : Fin 2 → Set (GKEK.Phase d) := fun i => if i.val = 0 then A else B
  let Oi : Fin 2 → Set (GKEK.Phase d) := fun i => if i.val = 0 then OA else OB
  let ci : Fin 2 → ℝ := fun i => if i.val = 0 then 1 else 0
  have hKi : ∀ i, IsCompact (Ki i) := by
    intro i
    fin_cases i
    · rcases hA with ⟨θ, r, hθ, hr, hEq⟩
      simpa [Ki, hEq] using kineticCsTiltedEllipsoidCompact qA θ r hr
    · rcases hB with ⟨θ, r, hθ, hr, hEq⟩
      simpa [Ki, hEq] using kineticCsTiltedEllipsoidCompact qB θ r hr
  have hOi : ∀ i, IsOpen (Oi i) := by
    intro i
    fin_cases i <;> simp [Oi, hOA, hOB]
  have hKiOi : ∀ i, Ki i ⊆ Oi i := by
    intro i
    fin_cases i <;> simp [Ki, Oi, hAOA, hBOB]
  have hconstant : ∀ i, ∀ᵐ x ∂(volume.restrict (Oi i)),
      TauCeti.Wkp.value 2 w x = ci i := by
    intro i
    fin_cases i
    · simp only [Oi, ci, ↓reduceIte]
      rw [ae_restrict_iff' hOA.measurableSet]
      filter_upwards [hwValue] with x hx
      intro hxO
      rw [hx]
      exact hAu x hxO
    · norm_num [Oi, ci]
      rw [ae_restrict_iff' hOB.measurableSet]
      filter_upwards [hwValue] with x hx
      intro hxO
      rw [hx]
      exact hBu x hxO
  obtain ⟨φ, hφlim, -, K', hK', hKK', V, hV, v, hv, hTendsto⟩ :=
    stdSobolevMollificationApproximation K hK Ki hKi Oi hOi hKiOi ci 2 w hzero hconstant
  refine ⟨w, hwValue, hwGradient, hwHessian, φ, hφlim, K', hK', ?_, v,
    ?_, ?_, ?_, ?_, hTendsto⟩
  · simpa [K] using hKK'
  · intro j
    exact (hv j).1
  · intro j
    exact (hv j).2.1
  · intro j
    have hSmooth := (hv j).1
    have hSupport := (hv j).2.1
    have hC2 : ContDiff ℝ 2 (v j) :=
      hSmooth.of_le (show (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by norm_num)
    have hSupport' : HasCompactSupport (v j) :=
      hK'.of_isClosed_subset (isClosed_tsupport _) hSupport
    refine ⟨⟨hC2, ?_⟩, ?_⟩
    · exact hSupport'
    · let iA : Fin 2 := ⟨0, by omega⟩
      let iB : Fin 2 := ⟨1, by omega⟩
      let VA := V iA
      let VB := V iB
      have hVA : IsOpen VA ∧ A ⊆ VA ∧ VA ⊆ OA := by
        simpa [VA, iA, Ki, Oi] using hV iA
      have hVB : IsOpen VB ∧ B ⊆ VB ∧ VB ⊆ OB := by
        simpa [VB, iB, Ki, Oi] using hV iB
      refine ⟨VA, VB, hVA.1, hVB.1, hVA.2.1, hVB.2.1, ?_, ?_, ?_⟩
      · exact Set.disjoint_of_subset (hVA.2.2) (hVB.2.2) hDisj
      · intro x hx
        have hvconst := (hv j).2.2.1 iA x (by simpa [VA] using hx)
        simpa [ci, iA] using hvconst
      · intro x hx
        have hvconst := (hv j).2.2.1 iB x (by simpa [VB] using hx)
        simpa [ci, iB] using hvconst
  · intro j
    exact (hv j).2.2.2

private theorem kineticCsMollificationDerivativeAgreement {d : ℕ}
    (w : ℕ → TauCeti.Wkp volume ⊤ 1 2) (v : ℕ → GKEK.Phase d → ℝ)
    (hv : ∀ j, (fun x => TauCeti.Wkp.value 2 (w j) x) =ᵐ[volume] v j)
    (hSmooth : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j)) :
    ∀ j,
      (fun x => gradient (v j) x) =ᵐ[volume]
        (fun x => TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (w j)) x) ∧
      (fun x => fderiv ℝ (gradient (v j)) x) =ᵐ[volume]
        (fun x => TauCeti.Wkp.iteratedGradient 1 (w j) x) := by
  intro j
  let g : GKEK.Phase d → GKEK.Phase d := fun x =>
    TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (w j)) x
  have hweakValue : TauCeti.HasWeakFDerivOn volume ⊤ (v j)
      (fun x => innerSL ℝ (g x)) := by
    have h := TauCeti.Wkp.hasWeakFDerivOn_value (TauCeti.Wkp.lowerOrder 1 (w j))
    rw [← TauCeti.Wkp.value_succ 1 (w j)] at h
    change TauCeti.HasWeakFDerivOn volume ⊤
      (fun x => TauCeti.Wkp.value 2 (w j) x) (fun x => innerSL ℝ (g x)) at h
    have hv' : (fun x => TauCeti.Wkp.value 2 (w j) x) =ᵐ[
        volume.restrict (⊤ : Set (GKEK.Phase d))] v j := by
      simpa [Measure.restrict_univ] using hv j
    exact h.congr_ae hv'
  have hC1 : ContDiff ℝ 1 (v j) :=
    (hSmooth j).of_le <| WithTop.coe_le_coe.mpr
      (show (1 : ℕ∞) ≤ (⊤ : ℕ∞) by norm_num)
  have hclass : TauCeti.HasWeakFDerivOn volume ⊤ (v j) (fderiv ℝ (v j)) :=
    hC1.contDiffOn.hasWeakFDerivOn_fderiv
  have hderiv : (fun x => innerSL ℝ (g x)) =ᵐ[volume] fderiv ℝ (v j) :=
    by
      have hderiv' := hweakValue.ae_eq_fderiv hclass.locallyIntegrableOn_deriv
        (fun x _ => (hC1.differentiable (by norm_num) x))
      simpa [Measure.restrict_univ] using hderiv'
  have hgrad : (fun x => gradient (v j) x) =ᵐ[volume] g := by
    filter_upwards [hderiv] with x hx
    have hdual : InnerProductSpace.toDual ℝ (GKEK.Phase d) (g x) =
        fderiv ℝ (v j) x := by
      ext y
      have hxEval := congrArg (fun T : GKEK.Phase d →L[ℝ] ℝ => T y) hx
      simpa [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply] using hxEval
    simpa [TauCeti.gradient_eq_toDual_symm_comp_fderiv] using
      congrArg (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm hdual.symm
  have hweakGradient : TauCeti.HasWeakFDerivOn volume ⊤ g
      (TauCeti.Wkp.iteratedGradient 1 (w j) :
        GKEK.Phase d → GKEK.Phase d →L[ℝ] GKEK.Phase d) :=
    TauCeti.Wkp.hasWeakFDerivOn_iteratedGradient 0 (w j)
  have hGradC1 : ContDiff ℝ 1 (gradient (v j)) :=
    (hSmooth j).gradient_right (m := 1) (n := (⊤ : ℕ∞)) <|
      WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ (⊤ : ℕ∞) by norm_num)
  have hweakSmoothGradient : TauCeti.HasWeakFDerivOn volume ⊤
      (gradient (v j)) (fderiv ℝ (gradient (v j))) :=
    hGradC1.contDiffOn.hasWeakFDerivOn_fderiv
  have hgrad' : (fun x => gradient (v j) x) =ᵐ[
      volume.restrict (⊤ : Set (GKEK.Phase d))]
      (fun x => g x) := by
    simpa [Measure.restrict_univ] using hgrad
  have hHessian' : (TauCeti.Wkp.iteratedGradient 1 (w j) :
      GKEK.Phase d → GKEK.Phase d →L[ℝ] GKEK.Phase d) =ᵐ[volume.restrict (⊤ : Set (GKEK.Phase d))]
      fun x => fderiv ℝ (gradient (v j)) x :=
    (hweakGradient.congr_ae hgrad'.symm).ae_eq_fderiv
      hweakSmoothGradient.locallyIntegrableOn_deriv
      (fun x _ => (hGradC1.differentiable (by norm_num) x))
  have hHessian : (fun x => TauCeti.Wkp.iteratedGradient 1 (w j) x) =ᵐ[volume]
      fun x => fderiv ℝ (gradient (v j)) x := by
    simpa [Measure.restrict_univ] using hHessian'
  exact ⟨hgrad, hHessian.symm⟩

/-- **Equation (cp:eq:kinetic-cs-identities)**: the phase-space unit vector in momentum coordinate
`i`. -/
def kineticCsPhasePDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem kineticCsWkpGradientProjectionTendsto {d : ℕ}
    {wseq : ℕ → TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    {w : TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    (hseq : Tendsto wseq atTop (𝓝 w)) :
    Tendsto (fun j => TauCeti.Wkp.iteratedGradient 0
      (TauCeti.Wkp.lowerOrder 1 (wseq j))) atTop
      (𝓝 (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))) := by
  let T : TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2 →L[ℝ]
      Lp (GKEK.Phase d) 1
        (volume.restrict (Set.univ : Set (GKEK.Phase d))) :=
    (TauCeti.Wkp.iteratedGradientL 0).comp (TauCeti.Wkp.lowerOrderL 1)
  simp only [← TauCeti.Wkp.iteratedGradientL_apply,
    ← TauCeti.Wkp.lowerOrderL_apply]
  change Tendsto (fun j => T (wseq j)) atTop (𝓝 (T w))
  exact T.continuous.tendsto w |>.comp hseq

private theorem kineticCsWkpHessianProjectionTendsto {d : ℕ}
    {wseq : ℕ → TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    {w : TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    (hseq : Tendsto wseq atTop (𝓝 w)) :
    Tendsto (fun j => TauCeti.Wkp.iteratedGradient 1 (wseq j)) atTop
      (𝓝 (TauCeti.Wkp.iteratedGradient 1 w)) := by
  let T : TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2 →L[ℝ]
      Lp (TauCeti.IteratedGradient (GKEK.Phase d) 1) 1
        (volume.restrict (Set.univ : Set (GKEK.Phase d))) :=
    TauCeti.Wkp.iteratedGradientL 1
  simp only [← TauCeti.Wkp.iteratedGradientL_apply]
  change Tendsto (fun j => T (wseq j)) atTop (𝓝 (T w))
  exact T.continuous.tendsto w |>.comp hseq

private theorem kineticCsWkpProjectedGradientTendsto {d : ℕ}
    {wseq : ℕ → TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    {w : TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    (hseq : Tendsto wseq atTop (𝓝 w)) (P : GKEK.Phase d →L[ℝ] GKEK.Pos d) :
    Tendsto (fun j => P.compLpL 1
      (volume.restrict (Set.univ : Set (GKEK.Phase d)))
      (TauCeti.Wkp.iteratedGradient 0
        (TauCeti.Wkp.lowerOrder 1 (wseq j)))) atTop
      (𝓝 (P.compLpL 1 (volume.restrict (Set.univ : Set (GKEK.Phase d)))
        (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w)))) := by
  let μ : Measure (GKEK.Phase d) := volume.restrict Set.univ
  let T : Lp (GKEK.Phase d) 1 μ →L[ℝ] Lp (GKEK.Pos d) 1 μ := P.compLpL 1 μ
  have hgradient := kineticCsWkpGradientProjectionTendsto hseq
  have hgradient' : Tendsto (fun j => TauCeti.Wkp.iteratedGradient 0
      (TauCeti.Wkp.lowerOrder 1 (wseq j))) atTop
      (𝓝 (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))) := by
    simpa [Measure.restrict_univ] using hgradient
  simpa only [Function.comp_def, T, μ] using
    (T.continuous.tendsto (TauCeti.Wkp.iteratedGradient 0
      (TauCeti.Wkp.lowerOrder 1 w))).comp hgradient'

private def kineticCsMomentumTraceCLM {d : ℕ} :
    (GKEK.Phase d →L[ℝ] GKEK.Phase d) →L[ℝ] ℝ :=
  ∑ i : Fin d,
    (InnerProductSpace.toDual ℝ (GKEK.Phase d) (kineticCsPhasePDirection i)).comp
      (ContinuousLinearMap.apply ℝ (GKEK.Phase d)
        (kineticCsPhasePDirection i))

private theorem kineticCsMomentumTraceCLMAsSum {d : ℕ}
    (L : GKEK.Phase d →L[ℝ] GKEK.Phase d) :
    kineticCsMomentumTraceCLM (d := d) L =
      ∑ i : Fin d, (L (kineticCsPhasePDirection i)).p i := by
  classical
  simp [kineticCsMomentumTraceCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, InnerProductSpace.toDual_apply_apply,
    kineticCsPhasePDirection, GKEK.Phase.mk, GKEK.Phase.p,
    WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

private theorem kineticCsWkpTraceProjectionTendsto {d : ℕ}
    {wseq : ℕ → TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    {w : TauCeti.Wkp (volume : Measure (GKEK.Phase d)) ⊤ 1 2}
    (hseq : Tendsto wseq atTop (𝓝 w)) :
    Tendsto (fun j =>
      (kineticCsMomentumTraceCLM (d := d)).compLpL 1
        (volume.restrict (Set.univ : Set (GKEK.Phase d)))
        (TauCeti.Wkp.iteratedGradient 1 (wseq j))) atTop
      (𝓝 ((kineticCsMomentumTraceCLM (d := d)).compLpL 1
        (volume.restrict (Set.univ : Set (GKEK.Phase d)))
        (TauCeti.Wkp.iteratedGradient 1 w))) := by
  let T : Lp (TauCeti.IteratedGradient (GKEK.Phase d) 1) 1
      (volume.restrict (Set.univ : Set (GKEK.Phase d))) →L[ℝ]
      Lp ℝ 1 (volume.restrict (Set.univ : Set (GKEK.Phase d))) :=
    (kineticCsMomentumTraceCLM (d := d)).compLpL 1
      (volume.restrict (Set.univ : Set (GKEK.Phase d)))
  have hTendsto := kineticCsWkpHessianProjectionTendsto hseq
  have hTendsto' : Tendsto (fun j => TauCeti.Wkp.iteratedGradient 1 (wseq j))
      atTop (𝓝 (TauCeti.Wkp.iteratedGradient 1 w)) := by
    simpa [Measure.restrict_univ] using hTendsto
  simpa only [Function.comp_def, T] using
    (T.continuous.tendsto (TauCeti.Wkp.iteratedGradient 1 w)).comp hTendsto'

private def kineticCsPhaseMomentumIncl {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private def kineticCsPhasePositionIncl {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))

private def kineticCsPhaseMomentumProjection {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap

private def kineticCsPhasePositionProjection {d : ℕ} :
    GKEK.Phase d →L[ℝ] GKEK.Pos d :=
  (ContinuousLinearMap.fst ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap

private def kineticCsPhasePositionDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem kineticCsPhasePositionPartialEqFDeriv {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (i : Fin d) (x : GKEK.Phase d) :
    fderiv ℝ (fun q => u (GKEK.Phase.mk q x.p)) x.q
      (EuclideanSpace.single i 1) =
      fderiv ℝ u x (kineticCsPhasePositionDirection i) := by
  let J : GKEK.Pos d →L[ℝ] GKEK.Phase d := kineticCsPhasePositionIncl
  let slice : GKEK.Pos d → ℝ := fun q => u (GKEK.Phase.mk q x.p)
  have hmk : (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) =
      fun q => GKEK.Phase.mk 0 x.p + J q := by
    funext q
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    simp [J, kineticCsPhasePositionIncl, GKEK.Phase.mk]
  have hJ : HasFDerivAt (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)
      J x.q := by
    rw [hmk]
    exact J.hasFDerivAt.const_add (GKEK.Phase.mk 0 x.p)
  have hmkx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hcomp : HasFDerivAt slice ((fderiv ℝ u x).comp J) x.q := by
    have h := (hu.differentiable (by norm_num) x).hasFDerivAt.comp x.q
      (by simpa [hmkx] using hJ)
    simpa [slice, Function.comp_def] using h
  rw [hcomp.fderiv]
  rfl

private theorem kineticCsGradQEqPhaseGradientQ {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => u z.2) (0, x) = (gradient u x).q := by
  let slice : GKEK.Pos d → ℝ := fun q => u (GKEK.Phase.mk q x.p)
  have hdual : InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.q) =
      fderiv ℝ slice x.q := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  ext i
  have hcoord : (gradient slice x.q) i =
      fderiv ℝ slice x.q (EuclideanSpace.single i 1) := by
    have h := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hdual
    calc
      (gradient slice x.q) i =
          InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.q)
            (EuclideanSpace.single i 1) := by
          change (WithLp.ofLp (gradient slice x.q)) i =
            inner ℝ (gradient slice x.q) (EuclideanSpace.single i 1)
          rw [EuclideanSpace.inner_single_right]
          simp
      _ = fderiv ℝ slice x.q (EuclideanSpace.single i 1) := h
  have hgrad : InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x) =
      fderiv ℝ u x := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  have hqcoord : fderiv ℝ u x (kineticCsPhasePositionDirection i) =
      (gradient u x).q i := by
    calc
      fderiv ℝ u x (kineticCsPhasePositionDirection i) =
          InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x)
            (kineticCsPhasePositionDirection i) := by rw [hgrad]
      _ = (gradient u x).q i := by
        change inner ℝ (gradient u x)
          (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) =
          (gradient u x).q i
        rw [WithLp.prod_inner_apply]
        simp only [GKEK.Phase.mk, WithLp.ofLp_toLp, GKEK.Phase.q]
        rw [EuclideanSpace.inner_single_right, inner_zero_right]
        simp
  calc
    (gradient slice x.q) i = fderiv ℝ slice x.q (EuclideanSpace.single i 1) := hcoord
    _ = fderiv ℝ u x (kineticCsPhasePositionDirection i) :=
      kineticCsPhasePositionPartialEqFDeriv u hu i x
    _ = (gradient u x).q i := hqcoord

private theorem kineticCsGradientBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  have hqContinuous : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q := hK.image hqContinuous
  obtain ⟨δ, hδ, _hQext⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hULip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hUlip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simp [hδ]
  have hULipInterior : LipschitzOnWith C U (interior Qext) :=
    hULip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hULipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := TauCeti.norm_gradient_eq_norm_fderiv U x.q
    _ ≤ C := hderiv

private theorem kineticCsGibbsDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (ε : ℝ) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hUlip.continuous.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  change Continuous (fun x : GKEK.Phase d =>
    Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact Real.continuous_exp.comp (hUq.add ((continuous_pow 2).comp hp |>.div_const 2)
    |>.neg.div_const ε)

private theorem kineticCsPhaseMomentumPartialEqFDeriv {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial u i x =
      fderiv ℝ u x (kineticCsPhasePDirection i) := by
  let J : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let slice : GKEK.Pos d → ℝ := fun p => u (GKEK.Phase.mk x.q p)
  have hmk : (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) =
      fun p => GKEK.Phase.mk x.q 0 + J p := by
    funext p
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).injective
    simp [J, GKEK.Phase.mk]
  have hJ : HasFDerivAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) J x.p := by
    rw [hmk]
    exact J.hasFDerivAt.const_add (GKEK.Phase.mk x.q 0)
  have hmkx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hcomp : HasFDerivAt slice ((fderiv ℝ u x).comp J) x.p := by
    have h := (hu.differentiable (by norm_num) x).hasFDerivAt.comp x.p
      (by simpa [hmkx] using hJ)
    simpa [slice, Function.comp_def] using h
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ slice x.p (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  rfl

private def kineticCsRieszEquiv {d : ℕ} :
    StrongDual ℝ (GKEK.Pos d) ≃L[ℝ] GKEK.Pos d :=
  (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.toContinuousLinearEquiv

private def kineticCsRieszMap {d : ℕ} :
    StrongDual ℝ (GKEK.Pos d) →L[ℝ] GKEK.Pos d :=
  (kineticCsRieszEquiv (d := d)).toContinuousLinearMap

private def kineticCsMomentumGradientMap {d : ℕ} :
    (GKEK.Phase d →L[ℝ] ℝ) →L[ℝ] GKEK.Pos d :=
  (kineticCsRieszMap (d := d)).comp
    ((ContinuousLinearMap.compL ℝ (GKEK.Pos d) (GKEK.Phase d) ℝ).flip
      (kineticCsPhaseMomentumIncl (d := d)))

private def kineticCsMomentumGradientRep {d : ℕ} (f : GKEK.Phase d → ℝ) :
    GKEK.Phase d → GKEK.Pos d :=
  fun x => kineticCsMomentumGradientMap (d := d) (fderiv ℝ f x)

private instance instDiffusiveCpEqKineticCsIdentitiesPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instDiffusiveCpEqKineticCsIdentitiesPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem kineticCsPhaseMomentumPartialAsGradientInner {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u) (i : Fin d) :
    GKEK.phaseMomentumPartial u i = fun x =>
      inner ℝ (gradient u x) (kineticCsPhasePDirection i) := by
  funext x
  rw [kineticCsPhaseMomentumPartialEqFDeriv u hu i x]
  have hgrad : InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x) =
      fderiv ℝ u x := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  rw [← InnerProductSpace.toDual_apply_apply, hgrad]

private theorem kineticCsGradPEqPhaseGradientP {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => u z.2) (0, x) = (gradient u x).p := by
  let slice : GKEK.Pos d → ℝ := fun p => u (GKEK.Phase.mk x.q p)
  have hdual : InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.p) =
      fderiv ℝ slice x.p := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  ext i
  have hcoord : (gradient slice x.p) i =
      fderiv ℝ slice x.p (EuclideanSpace.single i 1) := by
    have h := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hdual
    calc
      (gradient slice x.p) i =
          InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.p)
            (EuclideanSpace.single i 1) := by
          change (WithLp.ofLp (gradient slice x.p)) i =
            inner ℝ (gradient slice x.p) (EuclideanSpace.single i 1)
          rw [EuclideanSpace.inner_single_right]
          simp
      _ = fderiv ℝ slice x.p (EuclideanSpace.single i 1) := h
  have hgrad : InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x) =
      fderiv ℝ u x := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  have hpcoord : fderiv ℝ u x (kineticCsPhasePDirection i) =
      (gradient u x).p i := by
    calc
      fderiv ℝ u x (kineticCsPhasePDirection i) =
          InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x)
            (kineticCsPhasePDirection i) := by rw [hgrad]
      _ = (gradient u x).p i := by
        change inner ℝ (gradient u x)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
          (gradient u x).p i
        rw [WithLp.prod_inner_apply]
        simp only [GKEK.Phase.mk, WithLp.ofLp_toLp, GKEK.Phase.p]
        rw [inner_zero_right, EuclideanSpace.inner_single_right]
        simp
  calc
    (gradient slice x.p) i = fderiv ℝ slice x.p (EuclideanSpace.single i 1) := hcoord
    _ = GKEK.phaseMomentumPartial u i x := rfl
    _ = fderiv ℝ u x (kineticCsPhasePDirection i) :=
      kineticCsPhaseMomentumPartialEqFDeriv u hu i x
    _ = (gradient u x).p i := hpcoord

private theorem kineticCsGradientZeroOutsideSupport {d : ℕ}
    (u : GKEK.Phase d → ℝ) (x : GKEK.Phase d)
    (hx : x ∉ tsupport u) : gradient u x = 0 := by
  rw [show gradient u x = (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm
      (fderiv ℝ u x) by
        simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]]
  rw [fderiv_of_notMem_tsupport ℝ hx]
  simp

private theorem kineticCsGradientSupportSubset {d : ℕ}
    (u : GKEK.Phase d → ℝ) :
    tsupport (gradient u) ⊆ tsupport u := by
  let R : StrongDual ℝ (GKEK.Phase d) →L[ℝ] GKEK.Phase d :=
    (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.toContinuousLinearMap
  have hgrad : gradient u = fun x => R (fderiv ℝ u x) := by
    simpa [R, Function.comp_def] using
      (TauCeti.gradient_eq_toDual_symm_comp_fderiv u)
  rw [hgrad]
  exact (tsupport_comp_subset (g := R) (map_zero R) _).trans
    (tsupport_fderiv_subset ℝ)

private theorem kineticCsPhaseMomentumSecondDerivative {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u) (i : Fin d)
    (x : GKEK.Phase d) (hgrad : DifferentiableAt ℝ (gradient u) x) :
    fderiv ℝ (GKEK.phaseMomentumPartial u i) x (kineticCsPhasePDirection i) =
      ((fderiv ℝ (gradient u) x (kineticCsPhasePDirection i)).p) i := by
  let e : GKEK.Phase d := kineticCsPhasePDirection i
  let L : GKEK.Phase d →L[ℝ] ℝ :=
    InnerProductSpace.toDual ℝ (GKEK.Phase d) e
  have hL : HasFDerivAt (fun y => L (gradient u y))
      (L.comp (fderiv ℝ (gradient u) x)) x :=
    L.hasFDerivAt.comp x hgrad.hasFDerivAt
  have hEq : GKEK.phaseMomentumPartial u i = fun y => L (gradient u y) := by
    simpa [L, e] using kineticCsPhaseMomentumPartialAsGradientInner u hu i
  rw [hEq, hL.fderiv]
  simp [L, e, InnerProductSpace.toDual_apply_apply,
    kineticCsPhasePDirection, GKEK.Phase.mk, GKEK.Phase.p,
    WithLp.prod_inner_apply, EuclideanSpace.inner_single_left]

private theorem kineticCsMomentumTraceEqWeakGradientTrace {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (H : Fin d → GKEK.Phase d → GKEK.Pos d) (x : GKEK.Phase d)
    (hgrad : DifferentiableAt ℝ (gradient u) x)
    (hcoord : ∀ i y j, H i y j =
      fderiv ℝ (GKEK.phaseMomentumPartial u i) y (kineticCsPhasePDirection j)) :
    (∑ i : Fin d,
      (fderiv ℝ (gradient u) x (kineticCsPhasePDirection i)).p i) =
      ∑ i : Fin d, H i x i := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hcoord i x i]
  exact (kineticCsPhaseMomentumSecondDerivative u hu i x hgrad).symm

private theorem kineticCsPhaseMomentumSecondDerivativeIterated {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 2 u) (i : Fin d)
    (x : GKEK.Phase d) :
    fderiv ℝ (GKEK.phaseMomentumPartial u i) x (kineticCsPhasePDirection i) =
      iteratedFDeriv ℝ 2 u x
        ![kineticCsPhasePDirection i, kineticCsPhasePDirection i] := by
  let e : GKEK.Phase d := kineticCsPhasePDirection i
  have hEq : GKEK.phaseMomentumPartial u i = fun y => fderiv ℝ u y e := by
    funext y
    exact kineticCsPhaseMomentumPartialEqFDeriv u (hu.of_le (by norm_num)) i y
  rw [hEq]
  have hfdCont : ContDiff ℝ 1 (fderiv ℝ u) :=
    hu.fderiv_right (m := 1)
      (show (1 : ℕ∞ω) + 1 ≤ (2 : ℕ∞ω) by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    hfdCont.differentiable (by norm_num) x
  rw [fderiv_clm_apply hdiff (differentiableAt_const _)]
  simp [iteratedFDeriv_two_apply, e]

private theorem kineticCsLapPTrace {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 2 u) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => u z.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 u x
        ![kineticCsPhasePDirection i, kineticCsPhasePDirection i] := by
  classical
  let s : GKEK.Pos d →L[ℝ] GKEK.Phase d := kineticCsPhaseMomentumIncl
  let c : GKEK.Phase d := GKEK.Phase.mk x.q 0
  let gc : GKEK.Phase d → ℝ := fun z => u (c + z)
  let slice : GKEK.Pos d → ℝ := fun p => gc (s p)
  have htrans : ContDiff ℝ 2 (fun z : GKEK.Phase d => c + z) :=
    contDiff_const.add contDiff_id
  have hgc : ContDiff ℝ 2 gc := by
    change ContDiff ℝ 2 (u ∘ fun z : GKEK.Phase d => c + z)
    simpa [Function.comp_def, gc] using hu.comp htrans
  have hslice : (fun p : GKEK.Pos d => u (GKEK.Phase.mk x.q p)) = slice := by
    funext p
    change u (GKEK.Phase.mk x.q p) = u (c + s p)
    congr 1
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    simp [c, s, kineticCsPhaseMomentumIncl, GKEK.Phase.mk,
      ← WithLp.toLp_add]
  rw [GKEK.lapP, hslice]
  change Δ slice x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ i : Fin d, iteratedFDeriv ℝ 2 slice x.p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp : iteratedFDeriv ℝ 2 slice x.p
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i,
        (EuclideanSpace.basisFun (Fin d) ℝ) i] =
      iteratedFDeriv ℝ 2 gc (s x.p)
        ![s ((EuclideanSpace.basisFun (Fin d) ℝ) i),
          s ((EuclideanSpace.basisFun (Fin d) ℝ) i)] := by
    rw [show slice = gc ∘ s from rfl]
    rw [s.iteratedFDeriv_comp_right hgc x.p (i := 2) (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [GKEK.Phase.mk, kineticCsPhaseMomentumIncl, c, s]
  rw [← WithLp.toLp_add]
  have hsum : c + s x.p = x := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    simp only [c, s, kineticCsPhaseMomentumIncl, GKEK.Phase.mk,
      WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_add,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    change (x.q, 0) + (0, x.p) = WithLp.ofLp x
    apply Prod.ext <;> simp [GKEK.Phase.q, GKEK.Phase.p]
  have hsplit (y : GKEK.Phase d) :
      GKEK.Phase.mk y.q 0 + GKEK.Phase.mk 0 y.p = y := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    simp only [GKEK.Phase.mk, WithLp.prodContinuousLinearEquiv_apply,
      WithLp.ofLp_add]
    change (y.q, 0) + (0, y.p) = WithLp.ofLp y
    apply Prod.ext <;> simp [GKEK.Phase.q, GKEK.Phase.p]
  rw [← hsum]
  exact hsplit _

private theorem kineticCsTraceEqLapP {d : ℕ} (u : GKEK.Phase d → ℝ)
    (hu : ContDiff ℝ 2 u) (x : GKEK.Phase d) :
    kineticCsMomentumTraceCLM (d := d) (fderiv ℝ (gradient u) x) =
      GKEK.lapP (fun z => u z.2) (0, x) := by
  classical
  have hgradC1 : ContDiff ℝ 1 (gradient u) :=
    hu.gradient_right (m := 1) (n := 2) (by norm_num)
  have hgradDiff : DifferentiableAt ℝ (gradient u) x :=
    hgradC1.differentiable (by norm_num) x
  calc
    kineticCsMomentumTraceCLM (d := d) (fderiv ℝ (gradient u) x) =
        ∑ i : Fin d, (fderiv ℝ (gradient u) x (kineticCsPhasePDirection i)).p i :=
      kineticCsMomentumTraceCLMAsSum _
    _ = ∑ i : Fin d, iteratedFDeriv ℝ 2 u x
          ![kineticCsPhasePDirection i, kineticCsPhasePDirection i] := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← kineticCsPhaseMomentumSecondDerivative u (hu.of_le (by norm_num)) i x hgradDiff]
      exact kineticCsPhaseMomentumSecondDerivativeIterated u hu i x
    _ = GKEK.lapP (fun z => u z.2) (0, x) :=
      (kineticCsLapPTrace u hu x).symm

private theorem kineticCsBilinearIntegrable {α E F G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {μ : Measure α} {B : E →L[ℝ] F →L[ℝ] G}
    {f : α → E} {g : α → F}
    (hf : MemLp f (1 : ℝ≥0∞) μ) (hg : MemLp g (∞ : ℝ≥0∞) μ) :
    Integrable (fun x => B (f x) (g x)) μ := by
  let fLp := hf.toLp f
  let gLp := hg.toLp g
  let outLp := B.holder (1 : ℝ≥0∞) fLp gLp
  have hout : MemLp (fun x => outLp x) (1 : ℝ≥0∞) μ := Lp.memLp outLp
  have houtAE := B.coeFn_holder (r := (1 : ℝ≥0∞)) fLp gLp
  have hpairAE : (fun x => outLp x) =ᵐ[μ] fun x => B (f x) (g x) := by
    filter_upwards [houtAE, hf.coeFn_toLp, hg.coeFn_toLp] with x hout hfx hgx
    rw [hout, hfx, hgx]
  exact (memLp_one_iff_integrable).mp ((memLp_congr_ae hpairAE).mp hout)

private theorem kineticCsContinuousNormBoundOnCompact {α F : Type*}
    [PseudoMetricSpace α] [NormedAddCommGroup F]
    {K : Set α} (hK : IsCompact K) (f : α → F) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : F)).mp
    (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ _, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : F) R := hR ⟨x, hx, rfl⟩
  have hnorm : ‖f x‖ ≤ R := by
    change dist (f x) 0 ≤ R at hxf
    simpa only [dist_zero_right] using hxf
  exact hnorm.trans (le_max_left R 0)

private theorem kineticCsGibbsDensityIntegral {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (ε : ℝ) (f : GKEK.Phase d → ℝ)
    (hf : Integrable (fun x => GKEK.gibbsDensity U ε x * f x) volume) :
    Integrable f (GKEK.gibbs U ε) ∧
      ∫ x, f x ∂GKEK.gibbs U ε =
        ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρmeas : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) volume := by
    exact (ENNReal.continuous_ofReal.comp
      (kineticCsGibbsDensityContinuous U hUlip ε)).measurable.aemeasurable
  have hρtop : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hsmul : Integrable
      (fun x => (ENNReal.ofReal (ρ x)).toReal • f x) volume := by
    have hpos (x : GKEK.Phase d) : 0 < ρ x := by
      simp [ρ, GKEK.gibbsDensity, Real.exp_pos]
    convert hf using 1
    funext x
    rw [ENNReal.toReal_ofReal (le_of_lt (hpos x))]
    simp [ρ, smul_eq_mul, mul_comm]
  have hInt : Integrable f (volume.withDensity fun x => ENNReal.ofReal (ρ x)) :=
    (integrable_withDensity_iff_integrable_smul₀' hρmeas hρtop).2 hsmul
  have hIntegral := integral_withDensity_eq_integral_toReal_smul₀
    hρmeas hρtop f
  refine ⟨?_, ?_⟩
  · simpa [GKEK.gibbs, ρ, GKEK.gibbsDensity] using hInt
  · calc
      ∫ x, f x ∂GKEK.gibbs U ε =
          ∫ x, (ENNReal.ofReal (ρ x)).toReal • f x ∂volume := by
            simpa [GKEK.gibbs, ρ, GKEK.gibbsDensity] using hIntegral
      _ = ∫ x, ρ x * f x ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hpos : 0 < ρ x := by simp [ρ, GKEK.gibbsDensity, Real.exp_pos]
        rw [ENNReal.toReal_ofReal (le_of_lt hpos)]
        simp [ρ, smul_eq_mul]

private theorem kineticCsPhaseMomentumPartialEqLineDeriv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (kineticCsPhasePDirection i) := by
  rw [kineticCsPhaseMomentumPartialEqFDeriv φ (hφ.of_le (by simp)) i x]
  exact (hφ.differentiable (by norm_num) x).lineDeriv_eq_fderiv.symm

set_option maxHeartbeats 400000 in
-- Expanding the momentum-coordinate weak derivative into the frozen phase carrier exceeds the
-- default elaboration budget in this pinned Lean/Mathlib combination.
private theorem kineticCsWeakMomentumGradient {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hfSupport : HasCompactSupport f)
    (hfLip : ∃ C, LipschitzOnWith C f Set.univ) :
    ∃ H : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ f H ∧ HasCompactSupport H ∧
        (∃ M, ∀ x, ‖H x‖ ≤ M) ∧
        ∀ x j, H x j = fderiv ℝ f x (kineticCsPhasePDirection j) := by
  classical
  obtain ⟨C, hC⟩ := hfLip
  let H := kineticCsMomentumGradientRep f
  have hGlobalLip : LipschitzWith C f := (lipschitzOnWith_univ).mp hC
  have hcont : Continuous f := hGlobalLip.continuous
  have hloc : LocallyLipschitzOn Set.univ f := by
    intro x hx
    exact ⟨C, Set.univ, by simp, hC⟩
  have hweak : TauCeti.HasWeakFDerivOn volume (⊤ : Opens (GKEK.Phase d)) f
      (fderiv ℝ f) :=
    hloc.hasWeakFDerivOn_fderiv
  have hboundF : ∀ x, ‖fderiv ℝ f x‖ ≤ C := by
    intro x
    exact norm_fderiv_le_of_lipschitzOn ℝ univ_mem hC
  have hcompactH : HasCompactSupport H := by
    have hdfcompact : HasCompactSupport (fderiv ℝ f) :=
      HasCompactSupport.fderiv ℝ hfSupport
    exact hdfcompact.comp_left (by
      simp [kineticCsMomentumGradientMap])
  have hmeasH : AEStronglyMeasurable H volume := by
    have hmeas : Measurable H := by
      exact kineticCsMomentumGradientMap.continuous.measurable.comp
        (measurable_fderiv ℝ f)
    exact hmeas.aestronglyMeasurable
  have hboundH : ∀ x, ‖H x‖ ≤ ‖kineticCsMomentumGradientMap (d := d)‖ * C := by
    intro x
    calc
      ‖H x‖ ≤ ‖kineticCsMomentumGradientMap (d := d)‖ * ‖fderiv ℝ f x‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖kineticCsMomentumGradientMap (d := d)‖ * C :=
        mul_le_mul_of_nonneg_left (hboundF x)
          (norm_nonneg (kineticCsMomentumGradientMap (d := d)))
  have hcoord : ∀ x j, H x j = fderiv ℝ f x (kineticCsPhasePDirection j) := by
    intro x j
    change kineticCsMomentumGradientMap (d := d) (fderiv ℝ f x) j = _
    rw [show kineticCsMomentumGradientMap (d := d) (fderiv ℝ f x) j =
        inner ℝ (kineticCsMomentumGradientMap (d := d) (fderiv ℝ f x))
          (EuclideanSpace.single j 1) by
        rw [EuclideanSpace.inner_single_right]
        simp]
    simp [kineticCsMomentumGradientMap, kineticCsRieszMap, kineticCsRieszEquiv,
      kineticCsPhaseMomentumIncl, InnerProductSpace.toDual_symm_apply,
      kineticCsPhasePDirection, GKEK.Phase.mk]
  have hmemH : MemLp H (2 : ℝ≥0∞) volume :=
    hcompactH.memLp_of_bound hmeasH (‖kineticCsMomentumGradientMap (d := d)‖ * C)
      (Filter.Eventually.of_forall hboundH)
  have hboundf : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M := by
    obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
      (hfSupport.image hcont).isBounded
    refine ⟨max R 0, ?_⟩
    intro x
    by_cases hx : x ∈ tsupport f
    · have hxf : f x ∈ Metric.closedBall (0 : ℝ) R := hR ⟨x, hx, rfl⟩
      have hnorm : ‖f x‖ ≤ R := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
      exact hnorm.trans (le_max_left R 0)
    · have hzero : f x = 0 := by
        have hx' : x ∉ Function.support f := fun h => hx (subset_tsupport f h)
        exact not_ne_iff.mp (by simpa [Function.mem_support] using hx')
      simp [hzero]
  obtain ⟨M, hM⟩ := hboundf
  have hfmeas : AEStronglyMeasurable f volume := hcont.measurable.aestronglyMeasurable
  have hmemf : MemLp f (2 : ℝ≥0∞) volume :=
    hfSupport.memLp_of_bound hfmeas M (Filter.Eventually.of_forall hM)
  have hweakH : ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ Set.univ → ∀ j,
      ∫ x, f x * GKEK.phaseMomentumPartial φ j x ∂volume =
        -∫ x, H x j * φ x ∂volume := by
    intro φ hφ hφsupp j
    have hline := hweak.hasWeakLineDerivOn (kineticCsPhasePDirection j)
    have hIBP := (TauCeti.hasWeakLineDerivOn_iff hline.locallyIntegrableOn
      hline.locallyIntegrableOn_deriv).mp hline φ hφ.1 hφ.2 (by simp)
    have hleft : (fun x => GKEK.phaseMomentumPartial φ j x) =
        fun x => lineDeriv ℝ φ x (kineticCsPhasePDirection j) := by
      funext x
      exact kineticCsPhaseMomentumPartialEqLineDeriv φ hφ.1 j x
    have hIBP' :
        ∫ x, lineDeriv ℝ φ x (kineticCsPhasePDirection j) * f x ∂volume =
          -∫ x, φ x * fderiv ℝ f x (kineticCsPhasePDirection j) ∂volume := by
      simpa [Measure.restrict_univ, smul_eq_mul] using hIBP
    calc
      ∫ x, f x * GKEK.phaseMomentumPartial φ j x ∂volume =
          ∫ x, lineDeriv ℝ φ x (kineticCsPhasePDirection j) * f x ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [congrFun hleft x]
        ring
      _ = -∫ x, φ x * fderiv ℝ f x (kineticCsPhasePDirection j) ∂volume := hIBP'
      _ = -∫ x, H x j * φ x ∂volume := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        rw [hcoord x]
        ring
  refine ⟨H, ?_, hcompactH,
    ⟨‖kineticCsMomentumGradientMap (d := d)‖ * C, hboundH⟩, hcoord⟩
  refine ⟨isOpen_univ, ?_, ?_, ?_, ?_⟩
  · simpa [Measure.restrict_univ] using hmeasH
  · intro K hK hKU
    exact hmemf.mono_measure (Measure.restrict_le_self)
  · intro K hK hKU
    exact hmemH.mono_measure (Measure.restrict_le_self)
  · simpa [Measure.restrict_univ] using hweakH

/-- **Equation (cp:eq:kinetic-cs-identities)**. For a compactly supported `C¹,¹` lifting, every
first momentum derivative has a fixed weak momentum-gradient representative. This is the Sobolev
derivative needed in the weak Laplacian term of the source's extended capacity identity. -/
theorem kineticCsC1LipLiftMomentumDerivatives {d : ℕ}
    (u : GKEK.Phase d → ℝ) (huSupport : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u)
    (hLip : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ) :
    ∃ H : Fin d → GKEK.Phase d → GKEK.Pos d,
      (∀ i, GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.phaseMomentumPartial u i) (H i)) ∧
      (∀ i, HasCompactSupport (H i)) ∧
      (∃ M : Fin d → ℝ, ∀ i x, ‖H i x‖ ≤ M i) ∧
      ∀ i x j, H i x j = fderiv ℝ (GKEK.phaseMomentumPartial u i) x
        (kineticCsPhasePDirection j) := by
  classical
    have hEach : ∀ i, ∃ H : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.phaseMomentumPartial u i) H ∧ HasCompactSupport H ∧
        (∃ M : ℝ, ∀ x, ‖H x‖ ≤ M) ∧
        ∀ x j, H x j = fderiv ℝ (GKEK.phaseMomentumPartial u i) x
          (kineticCsPhasePDirection j) := by
      intro i
      have hpartialSupport : HasCompactSupport (GKEK.phaseMomentumPartial u i) := by
        rw [show GKEK.phaseMomentumPartial u i =
            (fun x => fderiv ℝ u x (kineticCsPhasePDirection i)) by
          funext x
          exact kineticCsPhaseMomentumPartialEqFDeriv u hu i x]
        exact HasCompactSupport.fderiv_apply ℝ huSupport (kineticCsPhasePDirection i)
      have hpartialLip : ∃ C, LipschitzOnWith C
          (GKEK.phaseMomentumPartial u i) Set.univ := by
        obtain ⟨C, hC⟩ := hLip
        refine ⟨C, LipschitzOnWith.of_dist_le_mul ?_⟩
        intro x hx y hy
        rw [kineticCsPhaseMomentumPartialEqFDeriv u hu i x,
          kineticCsPhaseMomentumPartialEqFDeriv u hu i y,
          dist_eq_norm, dist_eq_norm]
        calc
          ‖fderiv ℝ u x (kineticCsPhasePDirection i) -
              fderiv ℝ u y (kineticCsPhasePDirection i)‖
              = ‖(fderiv ℝ u x - fderiv ℝ u y) (kineticCsPhasePDirection i)‖ := by simp
          _ ≤ ‖fderiv ℝ u x - fderiv ℝ u y‖ *
              ‖kineticCsPhasePDirection i‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (C : ℝ) * ‖x - y‖ * ‖kineticCsPhasePDirection i‖ := by
            exact mul_le_mul_of_nonneg_right (hC.norm_sub_le hx hy) (norm_nonneg _)
          _ = C * dist x y := by
            simp [kineticCsPhasePDirection, GKEK.Phase.mk, dist_eq_norm]
      obtain ⟨H, hH, hCompact, hBound, hCoord⟩ := kineticCsWeakMomentumGradient
        (GKEK.phaseMomentumPartial u i) hpartialSupport hpartialLip
      refine ⟨H, hH, hCompact, hBound, ?_⟩
      intro x j
      simpa [GKEK.phaseMomentumPartial] using hCoord x j
  choose H hH hCompact hBound hCoord using hEach
  choose M hBound using hBound
  refine Exists.intro H ?_
  refine And.intro hH ?_
  refine And.intro hCompact ?_
  exact And.intro ⟨M, hBound⟩ hCoord

set_option maxHeartbeats 400000 in
-- Needed for the six coefficientwise Bochner-integral identities and three Lp limits.
private theorem kineticCsC1LipLiftPairingLimit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (GKEK.Phase d)) (qA qB : GKEK.Pos d)
    (hAEll : ∃ θ r, 0 < θ ∧ 0 < r ∧ A = GKEK.tiltedEllipsoid qA θ r)
    (hBEll : ∃ θ r, 0 < θ ∧ 0 < r ∧ B = GKEK.tiltedEllipsoid qB θ r)
    (h : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hWeak : GKEK.HasWeakMomentumGradientOn Set.univ h G)
    (hRange : ∀ᵐ x ∂volume, h x ∈ Set.Icc (0 : ℝ) 1)
    (u : GKEK.Phase d → ℝ) (huSupport : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u)
    (hLip : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ)
    (OA OB : Set (GKEK.Phase d)) (hOA : IsOpen OA) (hOB : IsOpen OB)
    (hAOA : A ⊆ OA) (hBOB : B ⊆ OB) (hDisj : Disjoint OA OB)
    (hAu : ∀ x ∈ OA, u x = 1) (hBu : ∀ x ∈ OB, u x = 0)
    (mass : ℝ)
    (hPair : ∀ v, GKEK.Internal.Capacity.IsKineticBoundaryC2Lifting A B v →
      mass = GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h v) :
    ∃ H : Fin d → GKEK.Phase d → GKEK.Pos d,
      (∀ i, GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.phaseMomentumPartial u i) (H i)) ∧
      Integrable (fun x => h x *
        (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) +
          γ * ε * ∑ i : Fin d, H i x i))) (GKEK.gibbs U ε) ∧
      mass = ∫ x, h x *
        (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) +
          γ * ε * ∑ i : Fin d, H i x i)) ∂GKEK.gibbs U ε := by
  classical
  obtain ⟨H, hH, hHcompact, hHbound, hCoord⟩ :=
    kineticCsC1LipLiftMomentumDerivatives u huSupport hu hLip
  obtain ⟨w, hwValue, hwGradient, hwHessian, φ, hφlim, K', hK', huK,
      v, hvSmooth, hvSupport, hvC2, hvValue, hWkpTendsto⟩ :=
    kineticCsLiftApproximation qA qB A B hAEll hBEll u huSupport hu hLip
      OA OB hOA hOB hAOA hBOB hDisj hAu hBu
  let μ : Measure (GKEK.Phase d) := volume.restrict Set.univ
  let wseq : ℕ → TauCeti.Wkp volume ⊤ 1 2 := fun j =>
    TauCeti.Wkp.normedBumpL (p := (1 : ℝ≥0∞)) (by norm_num) (φ j) 2 w
  have hwseq : Tendsto wseq atTop (𝓝 w) := hWkpTendsto
  have hderivAgree := kineticCsMollificationDerivativeAgreement wseq v hvValue hvSmooth
  have hpositionTendsto := kineticCsWkpProjectedGradientTendsto hwseq
    (kineticCsPhasePositionProjection (d := d))
  have hmomentumTendsto := kineticCsWkpProjectedGradientTendsto hwseq
    (kineticCsPhaseMomentumProjection (d := d))
  have htraceTendsto := kineticCsWkpTraceProjectionTendsto hwseq
  let Qseq : ℕ → Lp (GKEK.Pos d) 1 μ := fun j =>
    (kineticCsPhasePositionProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (wseq j)))
  let Qlim : Lp (GKEK.Pos d) 1 μ :=
    (kineticCsPhasePositionProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))
  let Pseq : ℕ → Lp (GKEK.Pos d) 1 μ := fun j =>
    (kineticCsPhaseMomentumProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (wseq j)))
  let Plim : Lp (GKEK.Pos d) 1 μ :=
    (kineticCsPhaseMomentumProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))
  let Tseq : ℕ → Lp ℝ 1 μ := fun j =>
    (kineticCsMomentumTraceCLM (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 1 (wseq j))
  let Tlim : Lp ℝ 1 μ :=
    (kineticCsMomentumTraceCLM (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 1 w)
  have hQseq : Tendsto Qseq atTop (𝓝 Qlim) := by
    simpa [Qseq, Qlim, μ, Measure.restrict_univ] using hpositionTendsto
  have hPseq : Tendsto Pseq atTop (𝓝 Plim) := by
    simpa [Pseq, Plim, μ, Measure.restrict_univ] using hmomentumTendsto
  have hTseq : Tendsto Tseq atTop (𝓝 Tlim) := by
    simpa [Tseq, Tlim, μ, Measure.restrict_univ] using htraceTendsto
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρ : Continuous ρ := kineticCsGibbsDensityContinuous U hUlip ε
  obtain ⟨Cρ, hCρ, hρbound⟩ := kineticCsContinuousNormBoundOnCompact hK' ρ hρ
  have hpContinuous : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  obtain ⟨Cp, hCp, hpbound⟩ :=
    kineticCsContinuousNormBoundOnCompact hK' GKEK.Phase.p hpContinuous
  obtain ⟨CU, hCU, hUbound⟩ := kineticCsGradientBoundOnCompact U hUlip hK'
  have hhLocal : MemLp h 2 (volume.restrict K') :=
    hWeak.2.2.1 K' hK' (Set.subset_univ _)
  have hhMeas : AEStronglyMeasurable h (volume.restrict K') := hhLocal.aestronglyMeasurable
  have hρMeasLocal : AEStronglyMeasurable ρ (volume.restrict K') :=
    hρ.measurable.aestronglyMeasurable.restrict
  have hpMeasLocal : AEStronglyMeasurable GKEK.Phase.p (volume.restrict K') :=
    hpContinuous.measurable.aestronglyMeasurable.restrict
  have hgradUMeas : AEStronglyMeasurable
      (fun x : GKEK.Phase d => gradient U x.q) volume :=
    ((TauCeti.measurable_gradient U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable).aestronglyMeasurable
  have hforceMeasLocal : AEStronglyMeasurable
      (fun x => gradient U x.q - γ • x.p) (volume.restrict K') := by
    exact hgradUMeas.restrict.sub (hpMeasLocal.const_smul γ)
  let qCoefficient : GKEK.Phase d → GKEK.Pos d := K'.indicator
    (fun x => (h x * ρ x) • x.p)
  let pCoefficient : GKEK.Phase d → GKEK.Pos d := K'.indicator
    (fun x => (h x * ρ x) • (gradient U x.q - γ • x.p))
  let tCoefficient : GKEK.Phase d → ℝ := K'.indicator
    (fun x => h x * ρ x * (γ * ε))
  have hqCoefficientMeas : AEStronglyMeasurable qCoefficient volume := by
    rw [show qCoefficient = K'.indicator (fun x => (h x * ρ x) • x.p) from rfl,
      aestronglyMeasurable_indicator_iff hK'.measurableSet]
    exact (hhMeas.mul hρMeasLocal).smul hpMeasLocal
  have hpCoefficientMeas : AEStronglyMeasurable pCoefficient volume := by
    rw [show pCoefficient = K'.indicator
        (fun x => (h x * ρ x) • (gradient U x.q - γ • x.p)) from rfl,
      aestronglyMeasurable_indicator_iff hK'.measurableSet]
    exact (hhMeas.mul hρMeasLocal).smul hforceMeasLocal
  have htCoefficientMeas : AEStronglyMeasurable tCoefficient volume := by
    rw [show tCoefficient = K'.indicator
        (fun x => h x * ρ x * (γ * ε)) from rfl,
      aestronglyMeasurable_indicator_iff hK'.measurableSet]
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (hhMeas.mul hρMeasLocal).const_mul (γ * ε)
  have hqCoefficientSupport : tsupport qCoefficient ⊆ K' := by
    apply closure_minimal
    · intro x hx
      by_contra hxK
      exact hx (by simp [qCoefficient, hxK])
    · exact hK'.isClosed
  have hpCoefficientSupport : tsupport pCoefficient ⊆ K' := by
    apply closure_minimal
    · intro x hx
      by_contra hxK
      exact hx (by simp [pCoefficient, hxK])
    · exact hK'.isClosed
  have htCoefficientSupport : tsupport tCoefficient ⊆ K' := by
    apply closure_minimal
    · intro x hx
      by_contra hxK
      exact hx (by simp [tCoefficient, hxK])
    · exact hK'.isClosed
  have hqCoefficientCompact : HasCompactSupport qCoefficient :=
    hK'.of_isClosed_subset (isClosed_tsupport _) hqCoefficientSupport
  have hpCoefficientCompact : HasCompactSupport pCoefficient :=
    hK'.of_isClosed_subset (isClosed_tsupport _) hpCoefficientSupport
  have htCoefficientCompact : HasCompactSupport tCoefficient :=
    hK'.of_isClosed_subset (isClosed_tsupport _) htCoefficientSupport
  have hRangeBound : ∀ᵐ x ∂volume, ‖h x‖ ≤ 1 := by
    filter_upwards [hRange] with x hx
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hqCoefficientBound : ∀ᵐ x ∂volume,
      ‖qCoefficient x‖ ≤ Cρ * Cp := by
    filter_upwards [hRange] with x hx
    by_cases hxK : x ∈ K'
    · have hqEval : qCoefficient x = (h x * ρ x) • x.p := by
        simp [qCoefficient, hxK]
      rw [hqEval]
      calc
        ‖(h x * ρ x) • x.p‖ = ‖h x * ρ x‖ * ‖x.p‖ := norm_smul _ _
        _ ≤ (1 * Cρ) * Cp := by
          have hh : ‖h x‖ ≤ 1 := by
            rw [Real.norm_eq_abs]
            exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [norm_mul]
          exact mul_le_mul (mul_le_mul hh (hρbound x hxK) (norm_nonneg _) (by positivity))
            (hpbound x hxK) (by positivity) (by positivity)
        _ = Cρ * Cp := by ring
    · simpa only [qCoefficient, Set.indicator_of_notMem hxK, norm_zero] using
        (mul_nonneg hCρ hCp)
  have hpCoefficientBound : ∀ᵐ x ∂volume,
      ‖pCoefficient x‖ ≤ Cρ * (CU + γ * Cp) := by
    filter_upwards [hRange] with x hx
    by_cases hxK : x ∈ K'
    · have hpEval : pCoefficient x =
          (h x * ρ x) • (gradient U x.q - γ • x.p) := by
        simp [pCoefficient, hxK]
      rw [hpEval]
      calc
        ‖(h x * ρ x) • (gradient U x.q - γ • x.p)‖ =
            ‖h x * ρ x‖ * ‖gradient U x.q - γ • x.p‖ := norm_smul _ _
        _ ≤ (1 * Cρ) * (CU + γ * Cp) := by
          have hh : ‖h x‖ ≤ 1 := by
            rw [Real.norm_eq_abs]
            exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hforce : ‖gradient U x.q - γ • x.p‖ ≤ CU + γ * Cp := by
            calc
              ‖gradient U x.q - γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_sub_le _ _
              _ ≤ CU + γ * Cp := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
                exact add_le_add (hUbound x hxK)
                  (mul_le_mul_of_nonneg_left (hpbound x hxK) (le_of_lt hγ))
          rw [norm_mul]
          exact mul_le_mul (mul_le_mul hh (hρbound x hxK) (norm_nonneg _) (by positivity))
            hforce (by positivity) (by positivity)
        _ = Cρ * (CU + γ * Cp) := by ring
    · simpa only [pCoefficient, Set.indicator_of_notMem hxK, norm_zero] using
        (mul_nonneg hCρ (add_nonneg hCU (mul_nonneg (le_of_lt hγ) hCp)))
  have htCoefficientBound : ∀ᵐ x ∂volume,
      ‖tCoefficient x‖ ≤ Cρ * (γ * ε) := by
    filter_upwards [hRange] with x hx
    by_cases hxK : x ∈ K'
    · have htEval : tCoefficient x = h x * ρ x * (γ * ε) := by
        simp [tCoefficient, hxK]
      rw [htEval]
      rw [Real.norm_eq_abs]
      calc
        |h x * ρ x * (γ * ε)| ≤ 1 * Cρ * (γ * ε) := by
          rw [abs_mul, abs_mul, abs_of_pos (mul_pos hγ hε)]
          have hh : |h x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
          have hρabs : |ρ x| ≤ Cρ := by
            rw [← Real.norm_eq_abs]
            exact hρbound x hxK
          calc
            |h x| * |ρ x| * (γ * ε) ≤ 1 * Cρ * (γ * ε) := by
              gcongr
            _ = 1 * Cρ * (γ * ε) := rfl
        _ = Cρ * (γ * ε) := by ring
    · simpa only [tCoefficient, Set.indicator_of_notMem hxK, norm_zero] using
        (mul_nonneg hCρ (mul_nonneg (le_of_lt hγ) (le_of_lt hε)))
  have hqCoefficientMem : MemLp qCoefficient (∞ : ℝ≥0∞) volume :=
    hqCoefficientCompact.memLp_of_bound hqCoefficientMeas (Cρ * Cp) hqCoefficientBound
  have hpCoefficientMem : MemLp pCoefficient (∞ : ℝ≥0∞) volume :=
    hpCoefficientCompact.memLp_of_bound hpCoefficientMeas
      (Cρ * (CU + γ * Cp)) hpCoefficientBound
  have htCoefficientMem : MemLp tCoefficient (∞ : ℝ≥0∞) volume :=
    htCoefficientCompact.memLp_of_bound htCoefficientMeas (Cρ * (γ * ε)) htCoefficientBound
  have hqCoefficientMemμ : MemLp qCoefficient (∞ : ℝ≥0∞) μ :=
    hqCoefficientMem.mono_measure Measure.restrict_le_self
  have hpCoefficientMemμ : MemLp pCoefficient (∞ : ℝ≥0∞) μ :=
    hpCoefficientMem.mono_measure Measure.restrict_le_self
  have htCoefficientMemμ : MemLp tCoefficient (∞ : ℝ≥0∞) μ :=
    htCoefficientMem.mono_measure Measure.restrict_le_self
  let qCoefficientLp := hqCoefficientMemμ.toLp qCoefficient
  let pCoefficientLp := hpCoefficientMemμ.toLp pCoefficient
  let tCoefficientLp := htCoefficientMemμ.toLp tCoefficient
  let innerB : GKEK.Pos d →L[ℝ] GKEK.Pos d →L[ℝ] ℝ := innerSL ℝ
  let qPair : Lp (GKEK.Pos d) 1 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.lpPairing μ 1 ∞ innerB).flip qCoefficientLp
  let pPair : Lp (GKEK.Pos d) 1 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.lpPairing μ 1 ∞ innerB).flip pCoefficientLp
  let tPair : Lp ℝ 1 μ →L[ℝ] ℝ :=
    (ContinuousLinearMap.lpPairing μ 1 ∞ (ContinuousLinearMap.mul ℝ ℝ)).flip
      tCoefficientLp
  have hqPairTendsto : Tendsto (fun j => qPair (Qseq j)) atTop (𝓝 (qPair Qlim)) :=
    qPair.continuous.tendsto (Qlim) |>.comp hQseq
  have hpPairTendsto : Tendsto (fun j => pPair (Pseq j)) atTop (𝓝 (pPair Plim)) :=
    pPair.continuous.tendsto (Plim) |>.comp hPseq
  have htPairTendsto : Tendsto (fun j => tPair (Tseq j)) atTop (𝓝 (tPair Tlim)) :=
    tPair.continuous.tendsto (Tlim) |>.comp hTseq
  have hQseqAE : ∀ j, (Qseq j : GKEK.Phase d → GKEK.Pos d) =ᵐ[μ]
      fun x => (gradient (v j) x).q := by
    intro j
    have hcomp := ContinuousLinearMap.coeFn_compLpL
      (kineticCsPhasePositionProjection (d := d))
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (wseq j)))
    have hderiv : (fun x => gradient (v j) x) =ᵐ[μ]
        fun x => TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (wseq j)) x := by
      simpa [μ, Measure.restrict_univ] using (hderivAgree j).1
    filter_upwards [hcomp, hderiv] with x hxcomp hxderiv
    change (((kineticCsPhasePositionProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (wseq j)))) :
        GKEK.Phase d → GKEK.Pos d) x = _
    have hxcomp' : ((kineticCsPhasePositionProjection (d := d)).compLpL 1 μ
        (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (wseq j))) :
          Lp (GKEK.Pos d) 1 μ) x =
        kineticCsPhasePositionProjection
          (TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (wseq j)) x) := by
      simpa [μ, Set.top_eq_univ] using hxcomp
    rw [hxcomp', ← hxderiv]
    rfl
  have hPlseqAE : ∀ j, (Pseq j : GKEK.Phase d → GKEK.Pos d) =ᵐ[μ]
      fun x => (gradient (v j) x).p := by
    intro j
    have hcomp := ContinuousLinearMap.coeFn_compLpL
      (kineticCsPhaseMomentumProjection (d := d))
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (wseq j)))
    have hderiv : (fun x => gradient (v j) x) =ᵐ[μ]
        fun x => TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (wseq j)) x := by
      simpa [μ, Measure.restrict_univ] using (hderivAgree j).1
    filter_upwards [hcomp, hderiv] with x hxcomp hxderiv
    change (((kineticCsPhaseMomentumProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 (wseq j)))) :
        GKEK.Phase d → GKEK.Pos d) x = _
    have hxcomp' : ((kineticCsPhaseMomentumProjection (d := d)).compLpL 1 μ
        (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 (wseq j))) :
          Lp (GKEK.Pos d) 1 μ) x =
        kineticCsPhaseMomentumProjection
          (TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 (wseq j)) x) := by
      simpa [μ, Set.top_eq_univ] using hxcomp
    rw [hxcomp', ← hxderiv]
    rfl
  have hQlimAE : (Qlim : GKEK.Phase d → GKEK.Pos d) =ᵐ[μ]
      fun x => (gradient u x).q := by
    have hcomp := ContinuousLinearMap.coeFn_compLpL
      (kineticCsPhasePositionProjection (d := d))
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))
    have hderiv : (fun x => TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 w) x) =ᵐ[μ] fun x => gradient u x := by
      simpa [μ, Measure.restrict_univ] using hwGradient
    filter_upwards [hcomp, hderiv] with x hxcomp hxderiv
    change (((kineticCsPhasePositionProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))) :
        GKEK.Phase d → GKEK.Pos d) x = _
    have hxcomp' : ((kineticCsPhasePositionProjection (d := d)).compLpL 1 μ
        (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 w)) : Lp (GKEK.Pos d) 1 μ) x =
        kineticCsPhasePositionProjection
          (TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 w) x) := by
      simpa [μ, Set.top_eq_univ] using hxcomp
    rw [hxcomp', hxderiv]
    rfl
  have hPlimAE : (Plim : GKEK.Phase d → GKEK.Pos d) =ᵐ[μ]
      fun x => (gradient u x).p := by
    have hcomp := ContinuousLinearMap.coeFn_compLpL
      (kineticCsPhaseMomentumProjection (d := d))
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))
    have hderiv : (fun x => TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 w) x) =ᵐ[μ] fun x => gradient u x := by
      simpa [μ, Measure.restrict_univ] using hwGradient
    filter_upwards [hcomp, hderiv] with x hxcomp hxderiv
    change (((kineticCsPhaseMomentumProjection (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w))) :
        GKEK.Phase d → GKEK.Pos d) x = _
    have hxcomp' : ((kineticCsPhaseMomentumProjection (d := d)).compLpL 1 μ
        (TauCeti.Wkp.iteratedGradient 0
          (TauCeti.Wkp.lowerOrder 1 w)) : Lp (GKEK.Pos d) 1 μ) x =
        kineticCsPhaseMomentumProjection
          (TauCeti.Wkp.iteratedGradient 0
            (TauCeti.Wkp.lowerOrder 1 w) x) := by
      simpa [μ, Set.top_eq_univ] using hxcomp
    rw [hxcomp', hxderiv]
    rfl
  have hTseqAE : ∀ j, (Tseq j : GKEK.Phase d → ℝ) =ᵐ[μ]
      fun x => GKEK.lapP (fun z => (v j) z.2) (0, x) := by
    intro j
    have hcomp := ContinuousLinearMap.coeFn_compLpL
      (kineticCsMomentumTraceCLM (d := d))
      (TauCeti.Wkp.iteratedGradient 1 (wseq j))
    have hderiv : (fun x => fderiv ℝ (gradient (v j)) x) =ᵐ[μ]
        fun x => TauCeti.Wkp.iteratedGradient 1 (wseq j) x := by
      simpa [μ, Measure.restrict_univ] using (hderivAgree j).2
    have hu2 : ContDiff ℝ 2 (v j) :=
      (hvC2 j).1.1
    filter_upwards [hcomp, hderiv] with x hxcomp hxderiv
    change (((kineticCsMomentumTraceCLM (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 1 (wseq j))) :
        GKEK.Phase d → ℝ) x = _
    have hxcomp' : ((kineticCsMomentumTraceCLM (d := d)).compLpL 1 μ
        (TauCeti.Wkp.iteratedGradient 1 (wseq j)) : Lp ℝ 1 μ) x =
        kineticCsMomentumTraceCLM (TauCeti.Wkp.iteratedGradient 1 (wseq j) x) := by
      simpa [μ, Set.top_eq_univ] using hxcomp
    rw [hxcomp', ← hxderiv]
    exact kineticCsTraceEqLapP (v j) hu2 x
  obtain ⟨C, hC⟩ := hLip
  let R : StrongDual ℝ (GKEK.Phase d) →L[ℝ] GKEK.Phase d :=
    (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.toContinuousLinearMap
  have hgradFormula : gradient u = fun x => R (fderiv ℝ u x) := by
    simpa [R, Function.comp_def] using
      (TauCeti.gradient_eq_toDual_symm_comp_fderiv u)
  have hderivLip : LipschitzWith C (fderiv ℝ u) :=
    (lipschitzOnWith_univ).mp hC
  have hgradLip : LipschitzWith (‖R‖₊ * C) (gradient u) := by
    simpa only [hgradFormula, Function.comp_def] using
      (R.lipschitzWith.comp hderivLip)
  have hTlimAE : (Tlim : GKEK.Phase d → ℝ) =ᵐ[μ]
      fun x => ∑ i : Fin d, H i x i := by
    have hcomp := ContinuousLinearMap.coeFn_compLpL
      (kineticCsMomentumTraceCLM (d := d))
      (TauCeti.Wkp.iteratedGradient 1 w)
    have hderiv : (fun x => fderiv ℝ (gradient u) x) =ᵐ[μ]
        fun x => TauCeti.Wkp.iteratedGradient 1 w x := by
      simpa [μ, Measure.restrict_univ] using hwHessian.symm
    have hgradLipDiff : ∀ᵐ x ∂μ, DifferentiableAt ℝ (gradient u) x := by
      simpa [μ, Measure.restrict_univ] using hgradLip.ae_differentiableAt
    filter_upwards [hcomp, hderiv, hgradLipDiff] with x hxcomp hxderiv hdiff
    change ((kineticCsMomentumTraceCLM (d := d)).compLpL 1 μ
      (TauCeti.Wkp.iteratedGradient 1 w)) x = _
    have hxcomp' : ((kineticCsMomentumTraceCLM (d := d)).compLpL 1 μ
        (TauCeti.Wkp.iteratedGradient 1 w) : Lp ℝ 1 μ) x =
        kineticCsMomentumTraceCLM (TauCeti.Wkp.iteratedGradient 1 w x) := by
      simpa [μ, Set.top_eq_univ] using hxcomp
    rw [hxcomp', ← hxderiv, kineticCsMomentumTraceCLMAsSum]
    exact kineticCsMomentumTraceEqWeakGradientTrace u hu H x hdiff hCoord
  have hqCoefficientAE : (qCoefficientLp : GKEK.Phase d → GKEK.Pos d) =ᵐ[μ]
      qCoefficient := by
    simpa [qCoefficientLp] using hqCoefficientMemμ.coeFn_toLp
  have hpCoefficientAE : (pCoefficientLp : GKEK.Phase d → GKEK.Pos d) =ᵐ[μ]
      pCoefficient := by
    simpa [pCoefficientLp] using hpCoefficientMemμ.coeFn_toLp
  have htCoefficientAE : (tCoefficientLp : GKEK.Phase d → ℝ) =ᵐ[μ]
      tCoefficient := by
    simpa [tCoefficientLp] using htCoefficientMemμ.coeFn_toLp
  let qSmoothTerm : ℕ → GKEK.Phase d → ℝ := fun j x =>
    (h x * ρ x) * inner ℝ x.p
      (GKEK.gradQ (fun z => (v j) z.2) (0, x))
  let pSmoothTerm : ℕ → GKEK.Phase d → ℝ := fun j x =>
    (h x * ρ x) * inner ℝ (gradient U x.q - γ • x.p)
      (GKEK.gradP (fun z => (v j) z.2) (0, x))
  let tSmoothTerm : ℕ → GKEK.Phase d → ℝ := fun j x =>
    (h x * ρ x) * (γ * ε * GKEK.lapP (fun z => (v j) z.2) (0, x))
  let qLimitTerm : GKEK.Phase d → ℝ := fun x =>
    (h x * ρ x) * inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x))
  let pLimitTerm : GKEK.Phase d → ℝ := fun x =>
    (h x * ρ x) * inner ℝ (gradient U x.q - γ • x.p)
      (GKEK.gradP (fun z => u z.2) (0, x))
  let tLimitTerm : GKEK.Phase d → ℝ := fun x =>
    (h x * ρ x) * (γ * ε * ∑ i : Fin d, H i x i)
  have hqSmoothPairAE : ∀ j,
      (fun x => innerB (Qseq j x) (qCoefficientLp x)) =ᵐ[μ] qSmoothTerm j := by
    intro j
    filter_upwards [hQseqAE j, hqCoefficientAE] with x hxQ hxCoef
    by_cases hxK : x ∈ K'
    · have hxCoef' : (qCoefficientLp : GKEK.Phase d → GKEK.Pos d) x =
          (h x * ρ x) • x.p := by
        rw [hxCoef]
        simp [qCoefficient, hxK]
      rw [hxQ, hxCoef']
      change inner ℝ ((gradient (v j) x).q) ((h x * ρ x) • x.p) =
        (h x * ρ x) * inner ℝ x.p (GKEK.gradQ (fun z => (v j) z.2) (0, x))
      rw [kineticCsGradQEqPhaseGradientQ (v j)
        ((hvC2 j).1.1.of_le (by norm_num))]
      rw [inner_smul_right]
      congr 1
      exact real_inner_comm _ _
    · have hxSupport : x ∉ tsupport (v j) := fun hxs => hxK (hvSupport j hxs)
      have hgradZero := kineticCsGradientZeroOutsideSupport (v j) x hxSupport
      have hxCoef' : (qCoefficientLp : GKEK.Phase d → GKEK.Pos d) x = 0 := by
        rw [hxCoef]
        simp [qCoefficient, hxK]
      have hgradQZero : GKEK.gradQ (fun z => (v j) z.2) (0, x) = 0 := by
        rw [kineticCsGradQEqPhaseGradientQ (v j)
          ((hvC2 j).1.1.of_le (by norm_num)), hgradZero]
        simp [GKEK.Phase.q]
      rw [hxQ, hxCoef']
      simp [qSmoothTerm, innerB, hgradQZero]
  have hpSmoothPairAE : ∀ j,
      (fun x => innerB (Pseq j x) (pCoefficientLp x)) =ᵐ[μ] pSmoothTerm j := by
    intro j
    filter_upwards [hPlseqAE j, hpCoefficientAE] with x hxP hxCoef
    by_cases hxK : x ∈ K'
    · have hxCoef' : (pCoefficientLp : GKEK.Phase d → GKEK.Pos d) x =
          (h x * ρ x) • (gradient U x.q - γ • x.p) := by
        rw [hxCoef]
        simp [pCoefficient, hxK]
      rw [hxP, hxCoef']
      change inner ℝ ((gradient (v j) x).p)
          ((h x * ρ x) • (gradient U x.q - γ • x.p)) =
        (h x * ρ x) * inner ℝ (gradient U x.q - γ • x.p)
          (GKEK.gradP (fun z => (v j) z.2) (0, x))
      rw [kineticCsGradPEqPhaseGradientP (v j)
        ((hvC2 j).1.1.of_le (by norm_num))]
      rw [inner_smul_right]
      congr 1
      exact real_inner_comm _ _
    · have hxSupport : x ∉ tsupport (v j) := fun hxs => hxK (hvSupport j hxs)
      have hgradZero := kineticCsGradientZeroOutsideSupport (v j) x hxSupport
      have hxCoef' : (pCoefficientLp : GKEK.Phase d → GKEK.Pos d) x = 0 := by
        rw [hxCoef]
        simp [pCoefficient, hxK]
      have hgradPZero : GKEK.gradP (fun z => (v j) z.2) (0, x) = 0 := by
        rw [kineticCsGradPEqPhaseGradientP (v j)
          ((hvC2 j).1.1.of_le (by norm_num)), hgradZero]
        simp [GKEK.Phase.p]
      rw [hxP, hxCoef']
      simp [pSmoothTerm, innerB, hgradPZero]
  have htSmoothPairAE : ∀ j,
      (fun x => Tseq j x * tCoefficientLp x) =ᵐ[μ] tSmoothTerm j := by
    intro j
    filter_upwards [hTseqAE j, htCoefficientAE] with x hxT hxCoef
    by_cases hxK : x ∈ K'
    · have hxCoef' : (tCoefficientLp : GKEK.Phase d → ℝ) x =
          h x * ρ x * (γ * ε) := by
        rw [hxCoef]
        simp [tCoefficient, hxK, mul_assoc]
      rw [hxT, hxCoef']
      change GKEK.lapP (fun z => (v j) z.2) (0, x) *
          (h x * ρ x * (γ * ε)) =
        (h x * ρ x) * (γ * ε * GKEK.lapP (fun z => (v j) z.2) (0, x))
      ring
    · have hxSupport : x ∉ tsupport (v j) := fun hxs => hxK (hvSupport j hxs)
      have hxGrad : x ∉ tsupport (gradient (v j)) := fun hxs =>
        hxSupport (kineticCsGradientSupportSubset (v j) hxs)
      have hderivZero := fderiv_of_notMem_tsupport ℝ hxGrad
      have hu2 : ContDiff ℝ 2 (v j) := (hvC2 j).1.1
      have hLapZero : GKEK.lapP (fun z => (v j) z.2) (0, x) = 0 := by
        rw [← kineticCsTraceEqLapP (v j) hu2 x]
        simp [hderivZero, kineticCsMomentumTraceCLM]
      have hxCoef' : (tCoefficientLp : GKEK.Phase d → ℝ) x = 0 := by
        rw [hxCoef]
        simp [tCoefficient, hxK]
      rw [hxT, hxCoef']
      simp [tSmoothTerm, hLapZero]
  have hqLimitPairAE :
      (fun x => innerB (Qlim x) (qCoefficientLp x)) =ᵐ[μ] qLimitTerm := by
    filter_upwards [hQlimAE, hqCoefficientAE] with x hxQ hxCoef
    by_cases hxK : x ∈ K'
    · have hxCoef' : (qCoefficientLp : GKEK.Phase d → GKEK.Pos d) x =
          (h x * ρ x) • x.p := by
        rw [hxCoef]
        simp [qCoefficient, hxK]
      rw [hxQ, hxCoef']
      change inner ℝ ((gradient u x).q) ((h x * ρ x) • x.p) =
        (h x * ρ x) * inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x))
      rw [kineticCsGradQEqPhaseGradientQ u hu, inner_smul_right]
      congr 1
      exact real_inner_comm _ _
    · have hxSupport : x ∉ tsupport u := fun hxs => hxK (huK hxs)
      have hgradZero := kineticCsGradientZeroOutsideSupport u x hxSupport
      have hxCoef' : (qCoefficientLp : GKEK.Phase d → GKEK.Pos d) x = 0 := by
        rw [hxCoef]
        simp [qCoefficient, hxK]
      have hgradQZero : GKEK.gradQ (fun z => u z.2) (0, x) = 0 := by
        rw [kineticCsGradQEqPhaseGradientQ u hu, hgradZero]
        simp [GKEK.Phase.q]
      rw [hxQ, hxCoef']
      simp [qLimitTerm, innerB, hgradQZero]
  have hpLimitPairAE :
      (fun x => innerB (Plim x) (pCoefficientLp x)) =ᵐ[μ] pLimitTerm := by
    filter_upwards [hPlimAE, hpCoefficientAE] with x hxP hxCoef
    by_cases hxK : x ∈ K'
    · have hxCoef' : (pCoefficientLp : GKEK.Phase d → GKEK.Pos d) x =
          (h x * ρ x) • (gradient U x.q - γ • x.p) := by
        rw [hxCoef]
        simp [pCoefficient, hxK]
      rw [hxP, hxCoef']
      change inner ℝ ((gradient u x).p)
          ((h x * ρ x) • (gradient U x.q - γ • x.p)) =
        (h x * ρ x) * inner ℝ (gradient U x.q - γ • x.p)
          (GKEK.gradP (fun z => u z.2) (0, x))
      rw [kineticCsGradPEqPhaseGradientP u hu, inner_smul_right]
      congr 1
      exact real_inner_comm _ _
    · have hxSupport : x ∉ tsupport u := fun hxs => hxK (huK hxs)
      have hgradZero := kineticCsGradientZeroOutsideSupport u x hxSupport
      have hxCoef' : (pCoefficientLp : GKEK.Phase d → GKEK.Pos d) x = 0 := by
        rw [hxCoef]
        simp [pCoefficient, hxK]
      have hgradPZero : GKEK.gradP (fun z => u z.2) (0, x) = 0 := by
        rw [kineticCsGradPEqPhaseGradientP u hu, hgradZero]
        simp [GKEK.Phase.p]
      rw [hxP, hxCoef']
      simp [pLimitTerm, innerB, hgradPZero]
  have htLimitPairAE :
      (fun x => Tlim x * tCoefficientLp x) =ᵐ[μ] tLimitTerm := by
    filter_upwards [hTlimAE, htCoefficientAE] with x hxT hxCoef
    by_cases hxK : x ∈ K'
    · have hxCoef' : (tCoefficientLp : GKEK.Phase d → ℝ) x =
          h x * ρ x * (γ * ε) := by
        rw [hxCoef]
        simp [tCoefficient, hxK, mul_assoc]
      rw [hxT, hxCoef']
      change (∑ i : Fin d, H i x i) * (h x * ρ x * (γ * ε)) =
        (h x * ρ x) * (γ * ε * ∑ i : Fin d, H i x i)
      ring
    · have hxSupport : x ∉ tsupport u := fun hxs => hxK (huK hxs)
      have hxGrad : x ∉ tsupport (gradient u) := fun hxs =>
        hxSupport (kineticCsGradientSupportSubset u hxs)
      have hgradEventually : gradient u =ᶠ[𝓝 x] fun _ => (0 : GKEK.Phase d) := by
        rw [notMem_tsupport_iff_eventuallyEq] at hxGrad
        exact hxGrad
      have hgradDiff : DifferentiableAt ℝ (gradient u) x :=
        hgradEventually.differentiableAt_iff.mpr
          (differentiableAt_const (c := (0 : GKEK.Phase d)))
      have hderivZero := fderiv_of_notMem_tsupport ℝ hxGrad
      have htraceSum := kineticCsMomentumTraceEqWeakGradientTrace
        u hu H x hgradDiff hCoord
      have hsumZero : (∑ i : Fin d, H i x i) = 0 := by
        calc
          (∑ i : Fin d, H i x i) =
              kineticCsMomentumTraceCLM (d := d) (fderiv ℝ (gradient u) x) := by
            rw [kineticCsMomentumTraceCLMAsSum]
            exact htraceSum.symm
          _ = 0 := by simp [hderivZero, kineticCsMomentumTraceCLM]
      have hxCoef' : (tCoefficientLp : GKEK.Phase d → ℝ) x = 0 := by
        rw [hxCoef]
        simp [tCoefficient, hxK]
      rw [hxT, hxCoef']
      simp [tLimitTerm, hsumZero]
  have hqSmoothIntegrable : ∀ j, Integrable (qSmoothTerm j) μ := by
    intro j
    exact (kineticCsBilinearIntegrable (B := innerB)
      (Lp.memLp (Qseq j)) (Lp.memLp qCoefficientLp)).congr (hqSmoothPairAE j)
  have hpSmoothIntegrable : ∀ j, Integrable (pSmoothTerm j) μ := by
    intro j
    exact (kineticCsBilinearIntegrable (B := innerB)
      (Lp.memLp (Pseq j)) (Lp.memLp pCoefficientLp)).congr (hpSmoothPairAE j)
  have htSmoothIntegrable : ∀ j, Integrable (tSmoothTerm j) μ := by
    intro j
    exact (kineticCsBilinearIntegrable (B := ContinuousLinearMap.mul ℝ ℝ)
      (Lp.memLp (Tseq j)) (Lp.memLp tCoefficientLp)).congr (htSmoothPairAE j)
  have hqLimitIntegrable : Integrable qLimitTerm μ :=
    (kineticCsBilinearIntegrable (B := innerB)
      (Lp.memLp Qlim) (Lp.memLp qCoefficientLp)).congr hqLimitPairAE
  have hpLimitIntegrable : Integrable pLimitTerm μ :=
    (kineticCsBilinearIntegrable (B := innerB)
      (Lp.memLp Plim) (Lp.memLp pCoefficientLp)).congr hpLimitPairAE
  have htLimitIntegrable : Integrable tLimitTerm μ :=
    (kineticCsBilinearIntegrable (B := ContinuousLinearMap.mul ℝ ℝ)
      (Lp.memLp Tlim) (Lp.memLp tCoefficientLp)).congr htLimitPairAE
  have hqSmoothPairIntegral : ∀ j,
      qPair (Qseq j) = ∫ x, qSmoothTerm j x ∂volume := by
    intro j
    have hpair := ContinuousLinearMap.lpPairing_eq_integral innerB (Qseq j) qCoefficientLp
    calc
      qPair (Qseq j) =
          ∫ x, innerB (Qseq j x) (qCoefficientLp x) ∂μ := by
            simpa [qPair, ContinuousLinearMap.flip_apply] using hpair
      _ = ∫ x, qSmoothTerm j x ∂volume := by
        simpa [μ, Measure.restrict_univ] using
          (integral_congr_ae (hqSmoothPairAE j))
  have hpSmoothPairIntegral : ∀ j,
      pPair (Pseq j) = ∫ x, pSmoothTerm j x ∂volume := by
    intro j
    have hpair := ContinuousLinearMap.lpPairing_eq_integral innerB (Pseq j) pCoefficientLp
    calc
      pPair (Pseq j) =
          ∫ x, innerB (Pseq j x) (pCoefficientLp x) ∂μ := by
            simpa [pPair, ContinuousLinearMap.flip_apply] using hpair
      _ = ∫ x, pSmoothTerm j x ∂volume := by
        simpa [μ, Measure.restrict_univ] using
          (integral_congr_ae (hpSmoothPairAE j))
  have htSmoothPairIntegral : ∀ j,
      tPair (Tseq j) = ∫ x, tSmoothTerm j x ∂volume := by
    intro j
    have hpair := ContinuousLinearMap.lpPairing_eq_integral
      (ContinuousLinearMap.mul ℝ ℝ) (Tseq j) tCoefficientLp
    calc
      tPair (Tseq j) = ∫ x, Tseq j x * tCoefficientLp x ∂μ := by
        simpa [tPair, ContinuousLinearMap.flip_apply] using hpair
      _ = ∫ x, tSmoothTerm j x ∂volume := by
        simpa [μ, Measure.restrict_univ] using
          (integral_congr_ae (htSmoothPairAE j))
  have hqLimitPairIntegral :
      qPair Qlim = ∫ x, qLimitTerm x ∂volume := by
    have hpair := ContinuousLinearMap.lpPairing_eq_integral innerB Qlim qCoefficientLp
    calc
      qPair Qlim = ∫ x, innerB (Qlim x) (qCoefficientLp x) ∂μ := by
        simpa [qPair, ContinuousLinearMap.flip_apply] using hpair
      _ = ∫ x, qLimitTerm x ∂volume := by
        simpa [μ, Measure.restrict_univ] using integral_congr_ae hqLimitPairAE
  have hpLimitPairIntegral :
      pPair Plim = ∫ x, pLimitTerm x ∂volume := by
    have hpair := ContinuousLinearMap.lpPairing_eq_integral innerB Plim pCoefficientLp
    calc
      pPair Plim = ∫ x, innerB (Plim x) (pCoefficientLp x) ∂μ := by
        simpa [pPair, ContinuousLinearMap.flip_apply] using hpair
      _ = ∫ x, pLimitTerm x ∂volume := by
        simpa [μ, Measure.restrict_univ] using integral_congr_ae hpLimitPairAE
  have htLimitPairIntegral :
      tPair Tlim = ∫ x, tLimitTerm x ∂volume := by
    have hpair := ContinuousLinearMap.lpPairing_eq_integral
      (ContinuousLinearMap.mul ℝ ℝ) Tlim tCoefficientLp
    calc
      tPair Tlim = ∫ x, Tlim x * tCoefficientLp x ∂μ := by
        simpa [tPair, ContinuousLinearMap.flip_apply] using hpair
      _ = ∫ x, tLimitTerm x ∂volume := by
        simpa [μ, Measure.restrict_univ] using integral_congr_ae htLimitPairAE
  have hqSmoothIntVol : ∀ j, Integrable (qSmoothTerm j) volume := by
    intro j
    simpa [μ, Measure.restrict_univ] using hqSmoothIntegrable j
  have hpSmoothIntVol : ∀ j, Integrable (pSmoothTerm j) volume := by
    intro j
    simpa [μ, Measure.restrict_univ] using hpSmoothIntegrable j
  have htSmoothIntVol : ∀ j, Integrable (tSmoothTerm j) volume := by
    intro j
    simpa [μ, Measure.restrict_univ] using htSmoothIntegrable j
  have hqLimitIntVol : Integrable qLimitTerm volume := by
    simpa [μ, Measure.restrict_univ] using hqLimitIntegrable
  have hpLimitIntVol : Integrable pLimitTerm volume := by
    simpa [μ, Measure.restrict_univ] using hpLimitIntegrable
  have htLimitIntVol : Integrable tLimitTerm volume := by
    simpa [μ, Measure.restrict_univ] using htLimitIntegrable
  let smoothExpression : ℕ → GKEK.Phase d → ℝ := fun j x =>
    -GKEK.adjOp U γ ε (fun z => (v j) z.2) (0, x)
  let weakExpression : GKEK.Phase d → ℝ := fun x =>
    -( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
      inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => u z.2) (0, x)) +
      γ * ε * ∑ i : Fin d, H i x i)
  have hsmoothDensityInt : ∀ j,
      Integrable (fun x => ρ x * (h x * smoothExpression j x)) volume := by
    intro j
    have hsum : Integrable
        (fun x => qSmoothTerm j x - pSmoothTerm j x - tSmoothTerm j x) volume :=
      (hqSmoothIntVol j).sub (hpSmoothIntVol j) |>.sub (htSmoothIntVol j)
    have hAE : (fun x => ρ x * (h x * smoothExpression j x)) =ᵐ[volume]
        fun x => qSmoothTerm j x - pSmoothTerm j x - tSmoothTerm j x := by
      filter_upwards [] with x
      simp [smoothExpression, qSmoothTerm, pSmoothTerm, tSmoothTerm,
        GKEK.adjOp]
      ring
    exact hsum.congr hAE.symm
  have hlimitDensityInt :
      Integrable (fun x => ρ x * (h x * weakExpression x)) volume := by
    have hsum : Integrable
        (fun x => qLimitTerm x - pLimitTerm x - tLimitTerm x) volume :=
      (hqLimitIntVol.sub hpLimitIntVol).sub htLimitIntVol
    have hAE : (fun x => ρ x * (h x * weakExpression x)) =ᵐ[volume]
        fun x => qLimitTerm x - pLimitTerm x - tLimitTerm x := by
      filter_upwards [] with x
      simp [weakExpression, qLimitTerm, pLimitTerm, tLimitTerm]
      ring
    exact hsum.congr hAE.symm
  have hsmoothGibbs : ∀ j,
      Integrable (h * smoothExpression j) (GKEK.gibbs U ε) ∧
        ∫ x, h x * smoothExpression j x ∂GKEK.gibbs U ε =
          ∫ x, ρ x * (h x * smoothExpression j x) ∂volume := by
    intro j
    exact kineticCsGibbsDensityIntegral U hUlip ε
      (fun x => h x * smoothExpression j x) (hsmoothDensityInt j)
  have hlimitGibbs :
      Integrable (h * weakExpression) (GKEK.gibbs U ε) ∧
        ∫ x, h x * weakExpression x ∂GKEK.gibbs U ε =
          ∫ x, ρ x * (h x * weakExpression x) ∂volume := by
    exact kineticCsGibbsDensityIntegral U hUlip ε
      (fun x => h x * weakExpression x) hlimitDensityInt
  have hMassSmooth : ∀ j, mass =
      qPair (Qseq j) - pPair (Pseq j) - tPair (Tseq j) := by
    intro j
    have hpair := hPair (v j) (hvC2 j)
    have hpair' : mass =
        ∫ x, h x * smoothExpression j x ∂GKEK.gibbs U ε := by
      rw [hpair]
      simp [GKEK.GibbsWeightedPhaseTestPairing, GKEK.gibbsAdjointTestOperator,
        smoothExpression, Measure.restrict_univ]
    calc
      mass = ∫ x, h x * smoothExpression j x ∂GKEK.gibbs U ε := hpair'
      _ = ∫ x, ρ x * (h x * smoothExpression j x) ∂volume := (hsmoothGibbs j).2
      _ = ∫ x, qSmoothTerm j x - pSmoothTerm j x - tSmoothTerm j x ∂volume :=
        integral_congr_ae (by
          filter_upwards [] with x
          simp [smoothExpression, qSmoothTerm, pSmoothTerm, tSmoothTerm,
            GKEK.adjOp]
          ring)
      _ = qPair (Qseq j) - pPair (Pseq j) - tPair (Tseq j) := by
        have hIntDecomp :
            (∫ x, qSmoothTerm j x - pSmoothTerm j x - tSmoothTerm j x ∂volume) =
              (∫ x, qSmoothTerm j x ∂volume) -
                (∫ x, pSmoothTerm j x ∂volume) - (∫ x, tSmoothTerm j x ∂volume) := by
          change (∫ x, (qSmoothTerm j - pSmoothTerm j) x - tSmoothTerm j x ∂volume) = _
          calc
            (∫ x, (qSmoothTerm j - pSmoothTerm j) x - tSmoothTerm j x ∂volume) =
                (∫ x, (qSmoothTerm j - pSmoothTerm j) x ∂volume) -
                  (∫ x, tSmoothTerm j x ∂volume) :=
              integral_sub ((hqSmoothIntVol j).sub (hpSmoothIntVol j)) (htSmoothIntVol j)
            _ = (∫ x, qSmoothTerm j x ∂volume) -
                  (∫ x, pSmoothTerm j x ∂volume) - (∫ x, tSmoothTerm j x ∂volume) := by
              change (∫ x, qSmoothTerm j x - pSmoothTerm j x ∂volume) - _ = _
              rw [integral_sub (hqSmoothIntVol j) (hpSmoothIntVol j)]
        calc
          (∫ x, qSmoothTerm j x - pSmoothTerm j x - tSmoothTerm j x ∂volume) =
              (∫ x, qSmoothTerm j x ∂volume) -
                (∫ x, pSmoothTerm j x ∂volume) - (∫ x, tSmoothTerm j x ∂volume) :=
            hIntDecomp
          _ = qPair (Qseq j) - pPair (Pseq j) - tPair (Tseq j) := by
            rw [← hqSmoothPairIntegral j, ← hpSmoothPairIntegral j,
              ← htSmoothPairIntegral j]
  have hpairSequence : Tendsto
      (fun j => qPair (Qseq j) - pPair (Pseq j) - tPair (Tseq j)) atTop
      (𝓝 (qPair Qlim - pPair Plim - tPair Tlim)) :=
    (hqPairTendsto.sub hpPairTendsto).sub htPairTendsto
  have hmassSequence : Tendsto (fun _ : ℕ => mass) atTop
      (𝓝 (qPair Qlim - pPair Plim - tPair Tlim)) :=
    hpairSequence.congr' (Filter.Eventually.of_forall fun j => (hMassSmooth j).symm)
  have hmassLimit : mass = qPair Qlim - pPair Plim - tPair Tlim :=
    tendsto_nhds_unique tendsto_const_nhds hmassSequence
  have hlimitDensityAE :
      (fun x => qLimitTerm x - pLimitTerm x - tLimitTerm x) =ᵐ[volume]
        fun x => ρ x * (h x * weakExpression x) := by
    filter_upwards [] with x
    simp [weakExpression, qLimitTerm, pLimitTerm, tLimitTerm]
    ring
  have hlimitPairIntegral :
      qPair Qlim - pPair Plim - tPair Tlim =
        ∫ x, h x * weakExpression x ∂GKEK.gibbs U ε := by
    calc
      qPair Qlim - pPair Plim - tPair Tlim =
        ∫ x, qLimitTerm x - pLimitTerm x - tLimitTerm x ∂volume := by
        have hIntDecomp :
            (∫ x, qLimitTerm x - pLimitTerm x - tLimitTerm x ∂volume) =
              (∫ x, qLimitTerm x ∂volume) -
                (∫ x, pLimitTerm x ∂volume) - (∫ x, tLimitTerm x ∂volume) := by
          change (∫ x, (qLimitTerm - pLimitTerm) x - tLimitTerm x ∂volume) = _
          calc
            (∫ x, (qLimitTerm - pLimitTerm) x - tLimitTerm x ∂volume) =
                (∫ x, (qLimitTerm - pLimitTerm) x ∂volume) -
                  (∫ x, tLimitTerm x ∂volume) :=
              integral_sub (hqLimitIntVol.sub hpLimitIntVol) htLimitIntVol
            _ = (∫ x, qLimitTerm x ∂volume) -
                  (∫ x, pLimitTerm x ∂volume) - (∫ x, tLimitTerm x ∂volume) := by
              change (∫ x, qLimitTerm x - pLimitTerm x ∂volume) - _ = _
              rw [integral_sub hqLimitIntVol hpLimitIntVol]
        calc
          qPair Qlim - pPair Plim - tPair Tlim =
              (∫ x, qLimitTerm x ∂volume) -
                (∫ x, pLimitTerm x ∂volume) - (∫ x, tLimitTerm x ∂volume) := by
            rw [← hqLimitPairIntegral, ← hpLimitPairIntegral, ← htLimitPairIntegral]
          _ = ∫ x, qLimitTerm x - pLimitTerm x - tLimitTerm x ∂volume :=
            hIntDecomp.symm
      _ = ∫ x, ρ x * (h x * weakExpression x) ∂volume :=
        integral_congr_ae hlimitDensityAE
      _ = ∫ x, h x * weakExpression x ∂GKEK.gibbs U ε :=
        (hlimitGibbs.2).symm
  have hweakExpanded : weakExpression = fun x =>
      -( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
        inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => u z.2) (0, x)) +
        γ * ε * ∑ i : Fin d, H i x i) := by
    funext x
    simp [weakExpression]
  have hweakExpandedAE : (fun x => h x * weakExpression x) =ᵐ[GKEK.gibbs U ε]
      fun x => h x * (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
        inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => u z.2) (0, x)) +
        γ * ε * ∑ i : Fin d, H i x i)) := by
    filter_upwards [] with x
    rw [hweakExpanded]
  have hweakGibbsInt := hlimitGibbs.1.congr hweakExpandedAE
  refine ⟨H, hH, hweakGibbsInt, ?_⟩
  calc
    mass = qPair Qlim - pPair Plim - tPair Tlim := hmassLimit
    _ = ∫ x, h x * weakExpression x ∂GKEK.gibbs U ε := hlimitPairIntegral
    _ = ∫ x, h x * (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) +
          γ * ε * ∑ i : Fin d, H i x i)) ∂GKEK.gibbs U ε :=
      integral_congr_ae hweakExpandedAE

/-- **Equation (cp:eq:kinetic-cs-identities)**. The selected forward potential has one Gibbs
momentum-gradient witness with the energy identity; every compactly supported `C¹,¹` boundary
lifting has the same source-mass pairing with its weak momentum Laplacian. -/
theorem kineticCsIdentities {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) (etaA etaB : Measure (GKEK.Phase d))
    (hSource : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) etaA etaB) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    ContinuousOn h ((A ∪ B)ᶜ) ∧
      (∀ᵐ x ∂volume, h x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∃ G : GKEK.Phase d → GKEK.Pos d,
        GKEK.HasWeakMomentumGradientOn Set.univ h G ∧
          MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
          GKEK.kineticEnergy U γ ε G =
            ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) ∧
          ∀ u, HasCompactSupport u → ContDiff ℝ 1 u →
            (∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ) →
            (∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
              A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
              (∀ x ∈ OA, u x = 1) ∧ (∀ x ∈ OB, u x = 0)) →
            ∃ H : Fin d → GKEK.Phase d → GKEK.Pos d,
              (∀ i, GKEK.HasWeakMomentumGradientOn Set.univ
                (fun x => GKEK.phaseMomentumPartial u i x) (H i)) ∧
              Integrable (fun x => h x *
                (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
                  inner ℝ (gradient U x.q - γ • x.p)
                    (GKEK.gradP (fun z => u z.2) (0, x)) +
                  γ * ε * ∑ i : Fin d, H i x i))) (GKEK.gibbs U ε) ∧
              ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) =
                ∫ x, h x *
                  (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
                    inner ℝ (gradient U x.q - γ • x.p)
                      (GKEK.gradP (fun z => u z.2) (0, x)) +
                    γ * ε * ∑ i : Fin d, H i x i)) ∂GKEK.gibbs U ε := by
  dsimp only
  obtain ⟨G, hG, hMem, hEnergy, hContinuous, hRange, hPair⟩ :=
    GKEK.Internal.Diffusive.kineticCsSmoothIdentities U γ ε hγ hε qa qb hStanding
      lam hLevel A B hA hB hAB etaA etaB hSource
  refine ⟨hContinuous, hRange, G, hG, hMem, hEnergy, ?_⟩
  intro u huSupport hu hLip hBoundary
  obtain ⟨H, hH, -, -, hCoord⟩ :=
    kineticCsC1LipLiftMomentumDerivatives u huSupport hu hLip
  rcases hA with ⟨⟨θA, rA, hθA, hrA, hAEq⟩, _⟩
  rcases hB with ⟨⟨θB, rB, hθB, hrB, hBEq⟩, _⟩
  obtain ⟨OA, OB, hOA, hOB, hAOA, hBOB, hDisj, hAu, hBu⟩ := hBoundary
  obtain ⟨H', hWeakH, hIntegrable, hMass⟩ :=
    kineticCsC1LipLiftPairingLimit U hStanding.lip γ ε hγ hε A B qa qb
      ⟨θA, rA, hθA, hrA, hAEq⟩ ⟨θB, rB, hθB, hrB, hBEq⟩
      (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G hG hRange
      u huSupport hu hLip OA OB hOA hOB hAOA hBOB hDisj hAu hBu
      (ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA)) hPair
  exact ⟨H', hWeakH, hIntegrable, hMass⟩


end GKEK.Internal.Diffusive

end
