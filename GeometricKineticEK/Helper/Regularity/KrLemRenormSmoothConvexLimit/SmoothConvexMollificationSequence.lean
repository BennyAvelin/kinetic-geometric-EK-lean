/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemSmooth
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.SmallKineticMollifierSupport
public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit.KineticCoefficientTermsLocallyMemLp
public import TauCeti.Analysis.Sobolev.Local.Basic

/-! # Local smooth approximations for convex renormalization -/

@[expose] public section

open Filter MeasureTheory Topology
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Regularity

private instance instRenormMollificationPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instRenormMollificationPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem smoothConvexMollificationMemLpOfContinuousOn {d : ℕ}
    {K W : Set (ℝ × GKEK.Phase d)} (hK : IsCompact K) (hKW : K ⊆ W)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × GKEK.Phase d → E) (hf : ContinuousOn f W) :
    MemLp f 2 (volume.restrict K) := by
  exact (hf.mono hKW).memLp_restrict_of_subset_isCompact hK
    hK.measurableSet subset_rfl 2

private def smoothConvexMollificationMomentumPhasePInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
      ((0 : GKEK.Pos d →L[ℝ] GKEK.Pos d).prod 1)

private theorem smoothConvexMollificationMomentumPhasePInjectionAdd {d : ℕ}
    (q p : GKEK.Pos d) :
    smoothConvexMollificationMomentumPhasePInjection p + GKEK.Phase.mk q 0 =
      GKEK.Phase.mk q p := by
  apply WithLp.ofLp_injective 2
  simp [smoothConvexMollificationMomentumPhasePInjection, GKEK.Phase.mk,
    WithLp.ofLp_add]

private def smoothConvexMollificationMomentumInsert {d : ℕ} :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod smoothConvexMollificationMomentumPhasePInjection

private theorem smoothConvexMollificationMomentumSliceFDeriv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hf : DifferentiableAt ℝ f z) :
    fderiv ℝ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      (fderiv ℝ f z).comp smoothConvexMollificationMomentumInsert := by
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) :
      smoothConvexMollificationMomentumInsert p + a =
        (z.1, GKEK.Phase.mk z.2.q p) := by
    apply Prod.ext
    · simp [a, smoothConvexMollificationMomentumInsert]
    · simpa [a, smoothConvexMollificationMomentumInsert] using
        smoothConvexMollificationMomentumPhasePInjectionAdd z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    apply WithLp.ofLp_injective 2
    rfl
  have hpoint : smoothConvexMollificationMomentumInsert z.2.p + a = z := by
    rw [hmap, hphase]
  have hA : HasFDerivAt
      (fun p : GKEK.Pos d => smoothConvexMollificationMomentumInsert p + a)
      smoothConvexMollificationMomentumInsert z.2.p :=
    (smoothConvexMollificationMomentumInsert.hasFDerivAt (x := z.2.p)).add_const a
  apply ContinuousLinearMap.ext
  intro v
  have hcomp := fderiv_comp z.2.p (by simpa [hpoint] using hf) hA.differentiableAt
  have hfun : (fun p : GKEK.Pos d => f
      (smoothConvexMollificationMomentumInsert p + a)) =
      (fun p => f (z.1, GKEK.Phase.mk z.2.q p)) := by
    funext p
    rw [hmap]
  rw [← hfun]
  calc
    (fderiv ℝ (fun p : GKEK.Pos d => f
        (smoothConvexMollificationMomentumInsert p + a)) z.2.p) v =
        (fderiv ℝ (f ∘ fun p : GKEK.Pos d =>
          smoothConvexMollificationMomentumInsert p + a) z.2.p) v := rfl
    _ = (fderiv ℝ f (smoothConvexMollificationMomentumInsert z.2.p + a) ∘L
        fderiv ℝ (fun p : GKEK.Pos d =>
          smoothConvexMollificationMomentumInsert p + a) z.2.p) v := by rw [hcomp]
    _ = ((fderiv ℝ f z).comp smoothConvexMollificationMomentumInsert) v := by
      rw [hpoint, hA.fderiv]

private theorem smoothConvexMollificationGradPContinuousOn {d : ℕ}
    (W : Set (ℝ × GKEK.Phase d)) (hW : IsOpen W)
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiffOn ℝ 1 f W) :
    ContinuousOn (fun z => GKEK.gradP f z) W := by
  have hfderiv : ContDiffOn ℝ 0 (fderiv ℝ f) W :=
    hf.fderiv_of_isOpen hW (by norm_num)
  have hcomp : ContDiffOn ℝ 0
      (fun z => (fderiv ℝ f z).comp smoothConvexMollificationMomentumInsert) W := by
    exact hfderiv.clm_comp contDiffOn_const
  have hRiesz : ContDiff ℝ ∞
      (fun L : GKEK.Pos d →L[ℝ] ℝ =>
        (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm L) :=
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.contDiff
  have hgrad : ContDiffOn ℝ 0
      (fun z => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
        ((fderiv ℝ f z).comp smoothConvexMollificationMomentumInsert)) W :=
    (hRiesz.of_le (by norm_num : (0 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffOn.comp
      hcomp (by intro z hz; exact Set.mem_univ _)
  apply hgrad.continuousOn.congr
  intro z hz
  change (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ (fun p : GKEK.Pos d => f (z.1, GKEK.Phase.mk z.2.q p)) z.2.p) =
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      ((fderiv ℝ f z).comp smoothConvexMollificationMomentumInsert)
  rw [smoothConvexMollificationMomentumSliceFDeriv f z
    (((hf z hz).differentiableWithinAt (by norm_num : (1 : ℕ∞ω) ≠ 0)).differentiableAt
      (hW.mem_nhds hz))]

/-- A fixed weak gradient admits smooth local approximations with convergent fluxes (the smooth
convex limit step in the proof of the renormalization lemma). -/
theorem smooth_convex_mollification_sequence {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U) {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S f : ℝ × GKEK.Phase d → ℝ}
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hf : GKEK.IsWeakSubsolution U A B S f) {ρ : ℝ × GKEK.Phase d → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ)
    (hρpos : ∀ z, 0 ≤ ρ z) (hρmass : ∫ z, ρ z ∂volume = 1) :
    ∃ g : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U A B S f g ∧
      ∀ (V : Set (ℝ × GKEK.Phase d)), IsOpen V → IsCompact (closure V) →
        closure V ⊆ U →
        let μ := volume.restrict V
        let F₀ := fun z => A z (g z)
        let R₀ := fun z => inner ℝ (B z) (g z) + S z
        MemLp f 2 μ ∧ MemLp F₀ 2 μ ∧ MemLp g 2 μ ∧ MemLp R₀ 2 μ ∧
          ∃ (u : ℕ → ℝ × GKEK.Phase d → ℝ)
            (F : ℕ → ℝ × GKEK.Phase d → GKEK.Pos d)
            (R : ℕ → ℝ × GKEK.Phase d → ℝ),
            (∀ n, ContDiffOn ℝ 1 (u n) V ∧ ContDiffOn ℝ 1 (F n) V ∧
              ContinuousOn (R n) V ∧ ∀ z ∈ V,
                GKEK.kineticTransport (u n) z ≤
                  (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => F n w i) i z) + R n z) ∧
            (∀ n, MemLp (u n) 2 μ ∧ MemLp (F n) 2 μ ∧
              MemLp (GKEK.gradP (u n)) 2 μ ∧ MemLp (R n) 2 μ) ∧
            Tendsto (fun n => eLpNorm (u n - f) 2 μ) atTop (𝓝 0) ∧
            Tendsto (fun n => eLpNorm (F n - F₀) 2 μ) atTop (𝓝 0) ∧
            Tendsto (fun n => eLpNorm (GKEK.gradP (u n) - g) 2 μ) atTop (𝓝 0) ∧
            Tendsto (fun n => eLpNorm (R n - R₀) 2 μ) atTop (𝓝 0) := by
  classical
  have hfCopy := hf
  obtain ⟨g₀, hg₀⟩ := hfCopy
  have hfH : f ∈ GKEK.HSpace U := ⟨g₀, hg₀.1⟩
  obtain ⟨g, m, hweak, _hmregular, _hmfinite, _hequation, hsubdomains⟩ :=
    GKEK.Internal.Regularity.groupSmoothingLemma U hU lam Λ A B S f hcoef hfH hf
      ρ hρ hρc hρpos hρmass
  refine ⟨g, hweak, ?_⟩
  intro V hV hVcompact hVU
  dsimp only
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict V
  let F₀ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => A z (g z)
  let R₀ : ℝ × GKEK.Phase d → ℝ := fun z => inner ℝ (B z) (g z) + S z
  have hfLoc : GKEK.LocallyMemLpOn volume U f := hweak.1.2.2.1
  have hgLoc : GKEK.LocallyMemLpOn volume U g := hweak.1.2.2.2.1
  have hterms := kinetic_coefficient_terms_locally_memLp hcoef hgLoc
  have hfV : MemLp f 2 μ := by
    have h := hfLoc (closure V) hVcompact hVU
    exact h.mono_measure (Measure.restrict_mono_set volume subset_closure)
  have hgV : MemLp g 2 μ := by
    have h := hgLoc (closure V) hVcompact hVU
    exact h.mono_measure (Measure.restrict_mono_set volume subset_closure)
  have hFV : MemLp F₀ 2 μ := by
    have h := hterms.1 (closure V) hVcompact hVU
    simpa [F₀] using h.mono_measure (Measure.restrict_mono_set volume subset_closure)
  have hRV : MemLp R₀ 2 μ := by
    have h := hterms.2 (closure V) hVcompact hVU
    simpa [R₀] using h.mono_measure (Measure.restrict_mono_set volume subset_closure)
  obtain ⟨W, hW, hVW', hWU, hWcompact⟩ :=
    exists_open_between_and_isCompact_closure hVcompact hU hVU
  obtain ⟨r₀, hr₀, hkernel⟩ :=
    small_kinetic_mollifier_support hU hVcompact hVU hρc
  obtain ⟨δ₀, hδ₀, hsmall⟩ := hsubdomains W hW hWcompact hWU
  let c : ℝ := min δ₀ r₀
  have hc : 0 < c := lt_min hδ₀ hr₀
  let δ : ℕ → ℝ := fun n => c / ((n : ℝ) + 2)
  have hδpos (n : ℕ) : 0 < δ n := div_pos hc (by positivity)
  have hδsmall (n : ℕ) : δ n < δ₀ := by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hlt : c / ((n : ℝ) + 2) < c := div_lt_self hc hn
    exact hlt.trans_le (min_le_left δ₀ r₀)
  have hδkernel (n : ℕ) : δ n < r₀ := by
    have hn : (1 : ℝ) < (n : ℝ) + 2 := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    have hlt : c / ((n : ℝ) + 2) < c := div_lt_self hc hn
    exact hlt.trans_le (min_le_right δ₀ r₀)
  have hδzero : Tendsto δ atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    have hmul : Tendsto (fun n : ℕ => c * ((n : ℝ) + 2)⁻¹) atTop (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul hinv
    simpa [δ, c, div_eq_mul_inv] using hmul
  have hδtendsto : Tendsto δ atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hδzero, ?_⟩
    filter_upwards [] with n
    exact Set.mem_Ioi.mpr (hδpos n)
  let f₀ : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then f z else 0
  let Fext : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if z ∈ U then A z (g z) else 0
  let Rext : ℝ × GKEK.Phase d → ℝ := fun z => if z ∈ U then R₀ z else 0
  let κ : (r : ℝ) → (hr : 0 < r) → (ℝ × GKEK.Phase d → ℝ) := fun r hr z =>
    Real.rpow r (-(4 * (d : ℝ) + 2)) *
      ρ (GKEK.kineticDilation r⁻¹ (inv_pos.mpr hr) z)
  let uδ : (r : ℝ) → (hr : 0 < r) → (ℝ × GKEK.Phase d → ℝ) := fun r hr z =>
    ∫ a, f₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * κ r hr a ∂volume
  let gδ : (r : ℝ) → (hr : 0 < r) → (ℝ × GKEK.Phase d → GKEK.Pos d) := fun r hr z =>
    ∫ a, κ r hr a • g (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume
  let Fδ : (r : ℝ) → (hr : 0 < r) → (ℝ × GKEK.Phase d → GKEK.Pos d) := fun r hr z =>
    ∫ a, κ r hr a • Fext (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume
  let Ffull : (r : ℝ) → (hr : 0 < r) → (ℝ × GKEK.Phase d → GKEK.Pos d) := fun r hr z =>
    ∫ a, κ r hr a • A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
      (g (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) ∂volume
  let Rδ : (r : ℝ) → (hr : 0 < r) → (ℝ × GKEK.Phase d → ℝ) := fun r hr z =>
    ∫ a, Rext (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) * κ r hr a ∂volume
  let u : ℕ → (ℝ × GKEK.Phase d → ℝ) := fun n => uδ (δ n) (hδpos n)
  let F : ℕ → (ℝ × GKEK.Phase d → GKEK.Pos d) := fun n => Fδ (δ n) (hδpos n)
  let R : ℕ → (ℝ × GKEK.Phase d → ℝ) := fun n => Rδ (δ n) (hδpos n)
  let divF : ℕ → (ℝ × GKEK.Phase d → ℝ) := fun n z =>
    ∑ i : Fin d, fderiv ℝ (fun p : GKEK.Pos d =>
      F n (z.1, GKEK.Phase.mk z.2.q p) i) z.2.p (EuclideanSpace.single i 1)
  have hdata (n : ℕ) := hsmall (δ n) (hδpos n) (hδsmall n)
  have hdata₀ := hdata 0
  rcases hdata₀ with
    ⟨_hint, _huInf, _hFInf, _hRcont, _hmInf, _hmnonneg, _hgrad, _heq,
      hlimu, hlimg, hlimF, hlimR, _hpos⟩
  have hlimuW : Tendsto (fun n => eLpNorm (u n - f) 2 (volume.restrict W))
      atTop (𝓝 0) := by
    have h := hlimu.comp hδtendsto
    apply h.congr'
    filter_upwards [] with n
    simp only [Function.comp_apply, dite_eq_left (hδpos n)]
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp [u, uδ, κ, f₀]
  have hlimgW : Tendsto (fun n => eLpNorm (gδ (δ n) (hδpos n) - g) 2 (volume.restrict W))
      atTop (𝓝 0) := by
    have h := hlimg.comp hδtendsto
    apply h.congr'
    filter_upwards [] with n
    simp only [Function.comp_apply, dite_eq_left (hδpos n)]
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp [gδ, κ]
  have hlimFW : Tendsto (fun n => eLpNorm (Ffull (δ n) (hδpos n) - Fext) 2
      (volume.restrict W)) atTop (𝓝 0) := by
    have h := hlimF.comp hδtendsto
    apply h.congr'
    filter_upwards [] with n
    simp only [Function.comp_apply, dite_eq_left (hδpos n)]
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp [Ffull, κ, Fext]
  have hlimRW : Tendsto (fun n => eLpNorm (R n - Rext) 2 (volume.restrict W))
      atTop (𝓝 0) := by
    have h := hlimR.comp hδtendsto
    apply h.congr'
    filter_upwards [] with n
    simp only [Function.comp_apply, dite_eq_left (hδpos n)]
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    simp [R, Rδ, κ, Rext, R₀]
  have hμW : μ ≤ volume.restrict W :=
    Measure.restrict_mono_set volume (subset_closure.trans hVW')
  have hlimuV : Tendsto (fun n => eLpNorm (u n - f) 2 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimuW
      (fun _ => zero_le) fun n => ?_
    exact eLpNorm_mono_measure _ hμW
  have hlimgV : Tendsto (fun n => eLpNorm (GKEK.gradP (u n) - g) 2 μ)
      atTop (𝓝 0) := by
    have hlimgW' : Tendsto
        (fun n => eLpNorm (GKEK.gradP (u n) - g) 2 (volume.restrict W))
        atTop (𝓝 0) := by
      apply hlimgW.congr'
      filter_upwards [] with n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
      have h := hdata n
      rcases h with ⟨_, _, _, _, _, _, hgrad, _, _, _, _, _, _⟩
      have hgradEq : gδ (δ n) (hδpos n) z = GKEK.gradP (u n) z := by
        simpa [gδ, u, uδ, κ, f₀, hδpos] using (hgrad z hz).symm
      simp [hgradEq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimgW'
      (fun _ => zero_le) fun n => eLpNorm_mono_measure _ hμW
  have hlimRV : Tendsto (fun n => eLpNorm (R n - R₀) 2 μ) atTop (𝓝 0) := by
    have hlimRW' : Tendsto (fun n => eLpNorm (R n - R₀) 2
        (volume.restrict W)) atTop (𝓝 0) := by
      apply hlimRW.congr'
      filter_upwards [] with n
      apply eLpNorm_congr_ae
      filter_upwards [ae_restrict_mem hW.measurableSet] with z hz
      simp [R₀, Rext, hWU (subset_closure hz)]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimRW'
      (fun _ => zero_le) fun n => eLpNorm_mono_measure _ hμW
  have hFconv (n : ℕ) (z : ℝ × GKEK.Phase d) (hz : z ∈ V) :
      F n z = Ffull (δ n) (hδpos n) z := by
    change (∫ a, κ (δ n) (hδpos n) a •
      Fext (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z) ∂volume) =
      (∫ a, κ (δ n) (hδpos n) a •
        A (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)
          (g (GKEK.kolmogorovMul (GKEK.kolmogorovInv a) z)) ∂volume)
    apply integral_congr_ae
    filter_upwards [] with a
    by_cases ha : a ∈ tsupport (κ (δ n) (hδpos n))
    · have hinside := hkernel (δ n) (hδpos n) (hδkernel n) a ha z
        (subset_closure hz)
      simp [Fext, hinside]
    · have hκzero : κ (δ n) (hδpos n) a = 0 := by
        by_contra hne
        exact ha (subset_closure (Function.mem_support.mpr hne))
      have hkernelzero :
          Real.rpow (δ n) (-(4 * (d : ℝ) + 2)) *
            ρ (GKEK.kineticDilation (δ n)⁻¹ (inv_pos.mpr (hδpos n)) a) = 0 := by
        simpa [κ] using hκzero
      simp only [κ]
      rw [hkernelzero]
      simp
  have hlimFV : Tendsto (fun n => eLpNorm (F n - F₀) 2 μ) atTop (𝓝 0) := by
    have hlimFcongr : Tendsto
        (fun n => eLpNorm (fun z => F n z - F₀ z) 2 μ) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlimFW
        (fun _ => zero_le) fun n => ?_
      rw [eLpNorm_congr_ae]
      · exact eLpNorm_mono_measure _ hμW
      · filter_upwards [ae_restrict_mem hV.measurableSet] with z hz
        simp [hFconv n z hz, F₀, Fext, hVU (subset_closure hz)]
    exact hlimFcongr
  have huSmooth (n : ℕ) : ContDiffOn ℝ ∞ (u n) W := by
    rcases hdata n with ⟨_, huInf, _, _, _, _, _, _, _, _, _, _, _⟩
    simpa [u, uδ, κ, f₀, hδpos] using huInf
  have hFSmooth (n : ℕ) : ContDiffOn ℝ ∞ (F n) W := by
    rcases hdata n with ⟨_, _, hFInf, _, _, _, _, _, _, _, _, _, _⟩
    simpa [F, Fδ, κ, Fext, hδpos] using hFInf
  have hRcontW (n : ℕ) : ContinuousOn (R n) W := by
    rcases hdata n with ⟨_, _, _, hRcont, _, _, _, _, _, _, _, _, _⟩
    simpa [R, Rδ, κ, Rext, hδpos] using hRcont.continuousOn
  have hsmooth (n : ℕ) :
      ContDiffOn ℝ 1 (u n) V ∧ ContDiffOn ℝ 1 (F n) V ∧
        ContinuousOn (R n) V := by
    refine ⟨(huSmooth n).of_le (by norm_num) |>.mono
        (subset_closure.trans hVW'),
      (hFSmooth n).of_le (by norm_num) |>.mono
        (subset_closure.trans hVW'), ?_⟩
    exact (hRcontW n).mono (subset_closure.trans hVW')
  have hmemSeq (n : ℕ) :
      MemLp (u n) 2 μ ∧ MemLp (F n) 2 μ ∧
        MemLp (GKEK.gradP (u n)) 2 μ ∧ MemLp (R n) 2 μ := by
    have huW : ContinuousOn (u n) W := (huSmooth n).continuousOn
    have hFW : ContinuousOn (F n) W := (hFSmooth n).continuousOn
    have hgW : ContinuousOn (GKEK.gradP (u n)) W :=
      smoothConvexMollificationGradPContinuousOn W hW (u n) (by
        exact (huSmooth n).of_le (by norm_num))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (smoothConvexMollificationMemLpOfContinuousOn hVcompact
        hVW' (u n) huW).mono_measure
          (Measure.restrict_mono_set volume subset_closure)
    · exact (smoothConvexMollificationMemLpOfContinuousOn hVcompact
        hVW' (F n) hFW).mono_measure
          (Measure.restrict_mono_set volume subset_closure)
    · exact (smoothConvexMollificationMemLpOfContinuousOn hVcompact
        hVW' (GKEK.gradP (u n)) hgW).mono_measure
          (Measure.restrict_mono_set volume subset_closure)
    · exact (smoothConvexMollificationMemLpOfContinuousOn hVcompact
        hVW' (R n) (hRcontW n)).mono_measure
          (Measure.restrict_mono_set volume subset_closure)
  have hineq (n : ℕ) : ∀ z ∈ V,
      GKEK.kineticTransport (u n) z ≤ divF n z + R n z := by
    rcases hdata n with ⟨_, _, _, _, _, hmpos, _, heq, _, _, _, _, _⟩
    intro z hz
    have heq' : GKEK.kineticTransport (u n) z = divF n z + R n z -
        (∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
          κ (δ n) (hδpos n) (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m) := by
      simpa [u, F, R, uδ, Fδ, Rδ, κ, f₀, Fext, Rext, divF, δ, hδpos,
        GKEK.spacetimeMomentumPartial] using
          heq z (hVW' (subset_closure hz))
    have hnonneg : 0 ≤ ∫ w : {w : ℝ × GKEK.Phase d // w ∈ U},
        κ (δ n) (hδpos n) (GKEK.kolmogorovMul z (GKEK.kolmogorovInv w.1)) ∂m := by
      simpa [κ, δ, hδpos] using hmpos z (hVW' (subset_closure hz))
    nlinarith
  refine ⟨hfV, hFV, hgV, hRV, ?_⟩
  refine ⟨u, F, R, ?_, hmemSeq, hlimuV, hlimFV, hlimgV, hlimRV⟩
  refine fun n => ⟨(hsmooth n).1, (hsmooth n).2.1, (hsmooth n).2.2, ?_⟩
  intro z hz
  have hdiv :
      (∑ i : Fin d, GKEK.spacetimeMomentumPartial (fun w => F n w i) i z) = divF n z := by
    rfl
  rw [hdiv]
  exact hineq n z hz

end GKEK.Internal.Regularity

end
