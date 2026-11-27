/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Convolution
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.Wkp.ApproximateIdentity
public import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
public import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Compactly supported Sobolev mollification

The mollification of compactly supported Sobolev functions packages compactly supported
mollification with preservation of finitely many local constants, and the `W^{2,1}` lifting of
compactly supported `C¹` functions with locally Lipschitz derivative. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set
open TopologicalSpace
open scoped Convolution Gradient InnerProductSpace ENNReal Topology

namespace GKEK.Internal.Std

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
      ∃ K' : Set E, IsCompact K' ∧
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
  refine ⟨φ, hφlim, hφmono, K', hK', V, ?_, ψ, ?_, ?_⟩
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

/-- The mollification of compactly supported Sobolev functions (a standard result): compactly
supported Sobolev functions possess a common compactly supported, constant-preserving mollification
sequence converging in the full Sobolev norm, and compactly supported `C¹,¹` data have a `W^{2,1}`
representative with the prescribed classical weak derivatives. -/
theorem sobolevMollification
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] :
    (∀ (K : Set E), IsCompact K → ∀ {ι : Type*} [Fintype ι]
      (Ki : ι → Set E) (hKi : ∀ i, IsCompact (Ki i))
      (Oi : ι → Set E) (hOi : ∀ i, IsOpen (Oi i))
      (hKiOi : ∀ i, Ki i ⊆ Oi i) (ci : ι → ℝ) (k : ℕ)
      (u : TauCeti.Wkp volume ⊤ 1 k),
      (∀ᵐ x ∂volume, x ∉ K → TauCeti.Wkp.value k u x = 0) →
      (∀ i, ∀ᵐ x ∂(volume.restrict (Oi i)), TauCeti.Wkp.value k u x = ci i) →
      ∃ φ : ℕ → ContDiffBump (0 : E),
        Tendsto (fun j ↦ (φ j).rOut) atTop (𝓝 0) ∧
        (∀ j, (φ (j + 1)).rOut ≤ (φ j).rOut) ∧
        ∃ K' : Set E, IsCompact K' ∧
          ∃ V : ι → Set E,
            (∀ i, IsOpen (V i) ∧ Ki i ⊆ V i ∧ V i ⊆ Oi i) ∧
            ∃ v : ℕ → E → ℝ,
              (∀ j, ContDiff ℝ (⊤ : ℕ∞) (v j) ∧ tsupport (v j) ⊆ K' ∧
                (∀ i x, x ∈ V i → v j x = ci i) ∧
                (fun x ↦ TauCeti.Wkp.value k
                  ((TauCeti.Wkp.normedBumpL (p := (1 : ℝ≥0∞)) (by norm_num) (φ j) k) u) x)
                  =ᵐ[volume] v j) ∧
              Tendsto (fun j ↦ TauCeti.Wkp.normedBumpL
                (p := (1 : ℝ≥0∞)) (by norm_num) (φ j) k u) atTop (𝓝 u)) ∧
    (∀ f : E → ℝ, HasCompactSupport f → ContDiff ℝ 1 f →
      LocallyLipschitzOn Set.univ (fderiv ℝ f) →
      ∃ w : TauCeti.Wkp volume ⊤ 1 2,
        (fun x ↦ TauCeti.Wkp.value 2 w x) =ᵐ[volume] f ∧
        (fun x ↦ TauCeti.Wkp.iteratedGradient 0 (TauCeti.Wkp.lowerOrder 1 w) x)
          =ᵐ[volume] gradient f ∧
        (fun x ↦ TauCeti.Wkp.iteratedGradient 1 w x)
          =ᵐ[volume] (fun x ↦ fderiv ℝ (gradient f) x)) := by
    exact ⟨fun K hK => stdSobolevMollificationApproximation K hK,
      stdSobolevMollificationLift⟩

end GKEK.Internal.Std

end
