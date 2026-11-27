/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ItemCauchyStationary
public import GeometricKineticEK.Helper.Wells.ItemCauchyComparison
public import GeometricKineticEK.Helper.Wells.EqCauchyDuality
public import GeometricKineticEK.Helper.Wells.EqLocalizationTime
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Adjoint comparison and forward duality for the localization estimate -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

section Side

/-- The finite-penalty adjoint potential is continuous: in the `some` case of the finite
selector this is the continuity field of the full specification, in the `none` and `k ≤ 0` cases
the function is the constant `0`. -/
private theorem dualDom_penalized_continuous {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
    (A B : Set (GKEK.Phase d)) :
    Continuous (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B) := by
  by_cases hk : 0 < k
  · rcases hch : chosenPotentialSelectionData U γ ε A B with _ | data
    · have : GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B = fun _ => 0 := by
        funext x
        simp [GKEK.Internal.Wells.penalizedAdjointPotential, hk, hch]
      rw [this]
      exact continuous_const
    · have : GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B =
          data.hstar ⟨k, hk⟩ := by
        funext x
        simp [GKEK.Internal.Wells.penalizedAdjointPotential, hk, hch]
      rw [this]
      obtain ⟨_, _, _, _, h5, _⟩ := data.fullSpecification
      exact (h5 ⟨k, hk⟩ 0).1
  · have : GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B = fun _ => 0 := by
      funext x
      simp [GKEK.Internal.Wells.penalizedAdjointPotential, hk]
    rw [this]
    exact continuous_const

/-- The Gibbs measure is dominated by Lebesgue measure. Copied from the private helper
`cauchyDualityWellsGibbsLeVolume` of `GeometricKineticEK/Helper/Wells/EqCauchyDuality.lean`
(same repository, Apache 2.0). -/
private theorem dualDom_gibbs_le_volume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity 1 := by
      apply withDensity_mono
      filter_upwards with x
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      calc
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal hexp
        _ = 1 := by norm_num
    _ = volume := withDensity_one

private theorem dualDom_phase_gaussian_integrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : GKEK.Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem dualDom_ham_continuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  unfold GKEK.ham
  exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)

/-- Finite Gibbs mass from quadratic confinement and the Gaussian integral. Copied from the
private helpers `cauchyDualityWellsGibbsDensityIntegrable` and
`cauchyDualityWellsGibbsMassFinite` of `EqCauchyDuality.lean` (same repository, Apache 2.0). -/
private theorem dualDom_gibbs_density_integrable {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) :
    Integrable (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : GKEK.Phase d) :
      a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using
        (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : GKEK.Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    dualDom_phase_gaussian_integrable (div_pos ha hε)
  have hmajor : Integrable (fun x : GKEK.Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable
      (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
    have hcont : Continuous
        (fun x : GKEK.Phase d => GKEK.gibbsDensity U ε x) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp
        ((dualDom_ham_continuous U hLip).neg.div_const ε)
    exact hcont.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) (le_of_lt hε)
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

private theorem dualDom_gibbs_finite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hConf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) :
    IsFiniteMeasure (GKEK.gibbs U ε) := by
  refine ⟨?_⟩
  have hmassEq : GKEK.gibbs U ε Set.univ =
      ∫⁻ x : GKEK.Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
    simp [GKEK.gibbs, GKEK.gibbsDensity]
  rw [hmassEq]
  exact (dualDom_gibbs_density_integrable U ε hε hLip hConf).lintegral_lt_top

/-- Lebesgue-a.e. statements transfer to Gibbs-a.e. statements. -/
private theorem dualDom_ae_gibbs_of_ae_volume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q)
    {P : GKEK.Phase d → Prop} (h : ∀ᵐ x ∂volume, P x) : ∀ᵐ x ∂GKEK.gibbs U ε, P x :=
  (Measure.absolutelyContinuous_of_le (dualDom_gibbs_le_volume U ε hε hU0)).ae_le h

/-- Gibbs-a.e. statements transfer to Lebesgue-a.e. statements (the Gibbs density is
positive). -/
private theorem dualDom_ae_volume_of_ae_gibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    {P : GKEK.Phase d → Prop} (h : ∀ᵐ x ∂GKEK.gibbs U ε, P x) : ∀ᵐ x ∂volume, P x := by
  have hac : (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
    rw [GKEK.gibbs]
    refine withDensity_absolutelyContinuous' ?_ ?_
    · exact (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.comp
          ((dualDom_ham_continuous U hLip).neg.div_const ε)).measurable).aemeasurable
    · exact Filter.Eventually.of_forall fun x => by
        simp [ENNReal.ofReal_eq_zero, Real.exp_pos]
  exact hac.ae_le h

/-- An a.e. statement for the positive-time strip depending only on the phase variable gives a
Lebesgue-a.e. statement on phase space. -/
private theorem dualDom_ae_slice {d : ℕ} {P : GKEK.Phase d → Prop}
    (h : ∀ᵐ z ∂(volume : Measure (ℝ × GKEK.Phase d)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))), P z.2) :
    ∀ᵐ x ∂volume, P x := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ)] at h
  have himg : {z : ℝ × GKEK.Phase d | ¬P z.2} ∩
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      Set.Ioi (0 : ℝ) ×ˢ {x : GKEK.Phase d | ¬P x} := by
    ext z
    simp [and_comm]
  rw [himg, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi] at h
  simpa using h

/-- Gibbs-a.e. statements lift to the strip `(0,∞) × phase space` for the product measure. -/
private theorem dualDom_ae_strip {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    [SFinite (GKEK.gibbs U ε)] {P : GKEK.Phase d → Prop} (h : ∀ᵐ x ∂GKEK.gibbs U ε, P x) :
    ∀ᵐ z ∂((volume : Measure ℝ).prod (GKEK.gibbs U ε)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))), P z.2 := by
  rw [ae_iff] at h ⊢
  rw [Measure.restrict_apply' (measurableSet_Ioi.prod MeasurableSet.univ)]
  have himg : {z : ℝ × GKEK.Phase d | ¬P z.2} ∩
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d))) =
      Set.Ioi (0 : ℝ) ×ˢ {x : GKEK.Phase d | ¬P x} := by
    ext z
    simp [and_comm]
  rw [himg, Measure.prod_prod, h, mul_zero]

/-- Negation of a whole-space weak momentum gradient. -/
private theorem dualDom_weakGradient_neg {d : ℕ} {u : GKEK.Phase d → ℝ}
    {G : GKEK.Phase d → GKEK.Pos d}
    (hu : GKEK.HasWeakMomentumGradientOn Set.univ u G) :
    GKEK.HasWeakMomentumGradientOn Set.univ (fun x => -u x) (fun x => -G x) := by
  obtain ⟨_, hGm, huL, hGL, hu'⟩ := hu
  refine ⟨isOpen_univ, hGm.neg, fun K hK hKU => (huL K hK hKU).neg,
    fun K hK hKU => (hGL K hK hKU).neg, ?_⟩
  intro φ hφ hφD i
  have h1 := hu' φ hφ hφD i
  simp only [neg_mul, PiLp.neg_apply, integral_neg]
  rw [h1]

/-- Negation of a whole-space weak adjoint equation. -/
private theorem dualDom_weakEq_neg {d : ℕ} {U : GKEK.Pos d → ℝ} {γ ε : ℝ}
    {u h : GKEK.Phase d → ℝ}
    (hE : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u h) :
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε
      (fun x => -u x) (fun x => -h x) := by
  obtain ⟨hD, hu, hh, heq⟩ := hE
  refine ⟨hD, hu.neg, hh.neg, fun φ hφ hsub => ?_⟩
  have h1 := heq φ hφ hsub
  simp only [neg_mul, integral_neg]
  rw [h1]

/-- Changing the source on a Lebesgue-null set does not change a whole-space weak adjoint
equation. -/
private theorem dualDom_weakEq_congr {d : ℕ} {U : GKEK.Pos d → ℝ} {γ ε : ℝ}
    {u h h' : GKEK.Phase d → ℝ}
    (hE : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u h)
    (hh : h =ᵐ[volume] h') :
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u h' := by
  obtain ⟨hD, hu, hhl, heq⟩ := hE
  refine ⟨hD, hu, hhl.congr (by rw [Measure.restrict_univ]; exact hh), fun φ hφ hsub => ?_⟩
  rw [heq φ hφ hsub]
  refine integral_congr_ae ?_
  rw [Measure.restrict_univ]
  filter_upwards [hh] with x hx
  rw [hx]

/-- Global measurability from measurability on the whole domain. -/
private theorem dualDom_measurable_of_domain {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {f : α → β} (h : GKEK.MeasurableOnDomain Set.univ f) :
    Measurable f := by
  exact h.comp (MeasurableEquiv.Set.univ α).symm.measurable

/-- An essentially bounded function has an almost-everywhere bound. -/
private theorem dualDom_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (h : MemLp g (⊤ : ℝ≥0∞) μ) : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
  refine ⟨(eLpNormEssSup g μ).toReal, ?_⟩
  have hne : eLpNormEssSup g μ ≠ ⊤ := by
    have h1 := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top h.aestronglyMeasurable] at h1
    exact h1.ne
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  exact (ENNReal.toReal_mono hne hx).trans_eq' (by simp [toReal_eNorm])

/-- The stationary absorbed adjoint solutions for `±e` lie below the adjoint solution with
datum `|e|` and source `φR`: the comparison step of the dual domination. -/
private theorem dualDom_comparison {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (e F κ φR : GKEK.Phase d → ℝ) (Ge : GKEK.Phase d → GKEK.Pos d)
    (he_cont : Continuous e) (he_bound : ∀ x, |e x| ≤ 1)
    (hGe : GKEK.HasWeakMomentumGradientOn Set.univ e Ge)
    (hGeL2 : MemLp Ge (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε e
      (fun x => F x - κ x * e x))
    (hFφ : ∀ᵐ x ∂GKEK.gibbs U ε, |F x| ≤ φR x) (z : ℝ → GKEK.Phase d → ℝ)
    (hz : GKEK.Internal.Wells.kineticCauchySolution .adjoint U hU_lip hU_nonneg hU_confined
      γ hγ ε hε (fun x => |e x|) (fun w => φR w.2) κ z) :
    ∀ T : ℝ, 0 ≤ T → ∀ᵐ x ∂GKEK.gibbs U ε, |e x| ≤ z T x := by
  have hfin : IsFiniteMeasure (GKEK.gibbs U ε) :=
    dualDom_gibbs_finite U ε hε hU_lip hU_confined
  obtain ⟨_, hz_κ, _, _, hz_κb, hz_gb, hz_κnn, _⟩ := id hz
  have hκ_meas : Measurable κ := dualDom_measurable_of_domain hz_κ
  -- measurable bounded representative of the source `F`
  have hFaesm : AEStronglyMeasurable F volume := by
    have h1 : AEStronglyMeasurable (fun x => F x - κ x * e x) volume :=
      (locallyIntegrableOn_univ.1 hEq.2.2.1).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x => κ x * e x) volume :=
      (hκ_meas.mul he_cont.measurable).aestronglyMeasurable
    exact (h1.add h2).congr (Filter.Eventually.of_forall fun x => by simp)
  set Fm : GKEK.Phase d → ℝ := hFaesm.mk F with hFm
  have hFm_meas : Measurable Fm := hFaesm.stronglyMeasurable_mk.measurable
  have hFFm : F =ᵐ[volume] Fm := hFaesm.ae_eq_mk
  obtain ⟨C, hC⟩ := dualDom_ae_bound hz_gb
  have hCslice : ∀ᵐ x ∂volume, ‖φR x‖ ≤ C := dualDom_ae_slice hC
  have hFvol : ∀ᵐ x ∂volume, |F x| ≤ φR x := dualDom_ae_volume_of_ae_gibbs U ε hU_lip hFφ
  have hFmC : ∀ᵐ x ∂volume, ‖Fm x‖ ≤ C := by
    filter_upwards [hCslice, hFvol, hFFm] with x h1 h2 h3
    rw [← h3, Real.norm_eq_abs]
    exact h2.trans ((le_abs_self _).trans h1)
  have hFmφ : ∀ᵐ x ∂GKEK.gibbs U ε, Fm x ≤ φR x := by
    refine dualDom_ae_gibbs_of_ae_volume U ε hε hU_nonneg ?_
    filter_upwards [hFvol, hFFm] with x h2 h3
    rw [← h3]
    exact (le_abs_self _).trans h2
  have hFmφ' : ∀ᵐ x ∂GKEK.gibbs U ε, -Fm x ≤ φR x := by
    refine dualDom_ae_gibbs_of_ae_volume U ε hε hU_nonneg ?_
    filter_upwards [hFvol, hFFm] with x h2 h3
    rw [← h3]
    exact (neg_le_abs _).trans h2
  have hFeq : (fun x => F x - κ x * e x) =ᵐ[volume] (fun x => Fm x - κ x * e x) := by
    filter_upwards [hFFm] with x hx
    rw [hx]
  have hEq' := dualDom_weakEq_congr hEq hFeq
  have hdom : ∀ {g : GKEK.Phase d → ℝ}, Measurable g →
      GKEK.MeasurableOnDomain Set.univ g := fun hg => hg.comp measurable_subtype_coe
  have hbdd : ∀ {g : GKEK.Phase d → ℝ} (c : ℝ), Measurable g → (∀ᵐ x ∂volume, ‖g x‖ ≤ c) →
      GKEK.EssentiallyBoundedOn volume Set.univ g := fun c hg hb =>
    memLp_top_of_bound (μ := volume.restrict Set.univ) hg.aestronglyMeasurable c
      (by rw [Measure.restrict_univ]; exact hb)
  have hFm_bdd : ∀ g : GKEK.Phase d → ℝ, Measurable g → (∀ᵐ x ∂volume, ‖g x‖ ≤ C) →
      GKEK.EssentiallyBoundedOn volume Set.univ g := fun g hg hb => hbdd C hg hb
  have hu₁ := GKEK.Internal.Wells.cauchy_stationary_solution hd .adjoint U hU_lip hU_nonneg
    hU_confined γ ε hγ hε e Fm κ (hdom he_cont.measurable) (hdom hFm_meas) (hdom hκ_meas)
    (hbdd 1 he_cont.measurable (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using he_bound x))
    (hFm_bdd Fm hFm_meas hFmC) hz_κb hz_κnn ⟨Ge, hGe, hGeL2⟩ hEq'
  have hu₂ := GKEK.Internal.Wells.cauchy_stationary_solution hd .adjoint U hU_lip hU_nonneg
    hU_confined γ ε hγ hε (fun x => -e x) (fun x => -Fm x) κ (hdom he_cont.neg.measurable)
    (hdom hFm_meas.neg) (hdom hκ_meas)
    (hbdd 1 he_cont.neg.measurable (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using he_bound x))
    (hFm_bdd _ hFm_meas.neg (by filter_upwards [hFmC] with x hx; simpa using hx)) hz_κb hz_κnn
    ⟨fun x => -Ge x, dualDom_weakGradient_neg hGe, hGeL2.neg⟩
    (by
      have := dualDom_weakEq_neg hEq'
      refine (dualDom_weakEq_congr this ?_)
      exact Filter.Eventually.of_forall fun x => by ring)
  obtain ⟨hcmp, _, _⟩ := GKEK.Internal.Wells.cauchy_comparison hd .adjoint U hU_lip hU_nonneg
    hU_confined γ ε hγ hε
  intro T hT
  have h1 := hcmp e (fun x => |e x|) (fun w => Fm w.2) (fun w => φR w.2) κ (fun _ => e) z
    (Filter.Eventually.of_forall fun x => le_abs_self _) (dualDom_ae_strip U ε hFmφ)
    hu₁ hz T hT
  have h2 := hcmp (fun x => -e x) (fun x => |e x|) (fun w => -Fm w.2) (fun w => φR w.2) κ
    (fun _ x => -e x) z (Filter.Eventually.of_forall fun x => neg_le_abs _)
    (dualDom_ae_strip U ε hFmφ') hu₂ hz T hT
  filter_upwards [h1, h2] with x hx1 hx2
  exact abs_le'.2 ⟨hx1, hx2⟩

/-- Cauchy--Schwarz in the form `‖∫ g dμ‖ ≤ ‖g‖₂ √(μ univ)` for a finite measure. -/
private theorem dualDom_norm_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {g : α → ℝ} (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ‖∫ x, g x ∂μ‖ ≤ (eLpNorm g 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
  have h1 : ‖∫ x, g x ∂μ‖ ≤ ∫ x, ‖g x‖ ∂μ := norm_integral_le_integral_norm g
  rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable] at h1
  have h2 : eLpNorm g 1 μ ≤
      eLpNorm g 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hg.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable] at h2
  have hne : eLpNorm g 2 μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
  refine h1.trans ((ENNReal.toReal_mono hne h2).trans_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num

/-- Forward--adjoint duality for the solutions `varpi` (datum `1`, no source) and `z`
(datum `|e|`, source `φR`), at a positive time `T`. -/
private theorem dualDom_duality {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (e κ φR : GKEK.Phase d → ℝ)
    (varpi z : ℝ → GKEK.Phase d → ℝ)
    (hvarpi : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip hU_nonneg hU_confined
      γ hγ ε hε (fun _ => 1) (fun _ => 0) κ varpi)
    (hz : GKEK.Internal.Wells.kineticCauchySolution .adjoint U hU_lip hU_nonneg hU_confined
      γ hγ ε hε (fun x => |e x|) (fun w => φR w.2) κ z) (T : ℝ) (hT : 0 < T) :
    ∫ x, z T x ∂GKEK.gibbs U ε =
      ∫ x, |e x| * varpi T x ∂GKEK.gibbs U ε +
        ∫ t in Set.Ioc 0 T, ∫ x, φR x * varpi t x ∂GKEK.gibbs U ε ∂volume := by
  have h := GKEK.Internal.Wells.cauchy_duality hd U hU_lip hU_nonneg hU_confined γ ε hγ hε κ
    (fun _ => 1) (fun _ => 0) (fun x => |e x|) (fun w => φR w.2) varpi z hvarpi hz T hT
  simp only [one_mul, zero_mul, integral_zero, add_zero] at h
  rw [integral_Ioc_eq_integral_Ioo]
  rw [← h]
  simp only [mul_comm]

private theorem dualDom_standing_pos {d : ℕ} {U : GKEK.Pos d → ℝ} {q_a q_b : GKEK.Pos d}
    (hStanding : GKEK.Standing U q_a q_b) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    exact absurd (Subsingleton.elim q_a q_b) hStanding.ne
  · exact h

end Side

/-- The dual domination step in the proof of Proposition (prop:mass-localization). For the
compensated error `e = h* - f` (`hstar` the finite-penalty adjoint potential), whose stationary
adjoint weak equation with source `F` and absorption `κ` carries the source envelope `|F| ≤ φR`, the
forward solution `varpi` (datum `1`, absorption `κ`) and the adjoint solution `z` (datum `|e|`,
source `φR`, absorption `κ`) satisfy the dual domination
`∫|e| dμ ≤ ∫|e| varpi(T) dμ + ∫₀ᵀ ∫ φR varpi(t) dμ dt` for every `T > 0`, and the first term on the
right tends to `0` as `T → ∞`. -/
theorem mass_localization_dual_domination {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (γ ε k lam R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hεle : ε ≤ 1) (hk : 1 ≤ k)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hlamR : lam < R)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f) (hf_compact : HasCompactSupport f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfA : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_a 0), f x = 1)
    (hfB : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_b 0), f x = 0)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf) :
    let hstar : GKEK.Phase d → ℝ :=
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1
    let e : GKEK.Phase d → ℝ := fun x => hstar x - f x
    let κ : GKEK.Phase d → ℝ := fun x =>
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
    let F : GKEK.Phase d → ℝ := fun x =>
      GKEK.adjOp U γ ε (fun z => f z.2) (0, x) +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x * e x
    let φR : GKEK.Phase d → ℝ := fun x =>
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
    ∀ Ge : GKEK.Phase d → GKEK.Pos d, GKEK.HasWeakMomentumGradientOn Set.univ e Ge →
      MemLp Ge (2 : ℝ≥0∞) (GKEK.gibbs U ε) →
      GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε e
        (fun x => F x - κ x * e x) →
      (∀ x, |e x| ≤ 1) → (∀ᵐ x ∂GKEK.gibbs U ε, |F x| ≤ φR x) →
      ∀ (varpi z : ℝ → GKEK.Phase d → ℝ),
        GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip hU_nonneg hU_confined γ hγ
          ε hε (fun _ => 1) (fun _ => 0) κ varpi →
        GKEK.Internal.Wells.kineticCauchySolution .adjoint U hU_lip hU_nonneg hU_confined γ hγ
          ε hε (fun x => |e x|) (fun z => φR z.2) κ z →
        (∀ T : ℝ, 0 < T → ∫ x, |e x| ∂GKEK.gibbs U ε ≤
          ∫ x, |e x| * varpi T x ∂GKEK.gibbs U ε +
            ∫ t in Set.Ioc 0 T, ∫ x, φR x * varpi t x ∂GKEK.gibbs U ε ∂volume) ∧
        Filter.Tendsto (fun T : ℝ => ∫ x, |e x| * varpi T x ∂GKEK.gibbs U ε)
          Filter.atTop (𝓝 0) := by
  -- The lifting hypotheses are carried by the statement (they enter through the weak
  -- equation `hEq` and the bound `hbound`) but are not needed by this argument.
  have _ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ :=
    ⟨hf_compact, hf_range, hfA, hfB, hKf_compact, hKf_high, hKf_deriv⟩
  intro hstar e κ F φR Ge hGe hGeL2 hEq hbound hFφ varpi z hvarpi hz
  have hd : 1 ≤ d := Nat.succ_le_of_lt (dualDom_standing_pos hStanding)
  have hfin : IsFiniteMeasure (GKEK.gibbs U ε) := dualDom_gibbs_finite U ε hε hU_lip hU_confined
  have he_cont : Continuous e :=
    (dualDom_penalized_continuous U γ ε k A.1 B.1).sub hf_smooth.continuous
  have hcmp := dualDom_comparison hd U hU_lip hU_nonneg hU_confined γ ε hγ hε e F κ φR Ge he_cont
    hbound hGe hGeL2 hEq hFφ z hz
  have hsol : ∀ T : ℝ, 0 < T → MemLp (z T) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    obtain ⟨_, _, _, _, _, _, _, hsol⟩ := id hz
    exact fun T hT => (hsol T hT).slice_L2 T ⟨hT.le, le_rfl⟩
  have hvsol : ∀ T : ℝ, 0 < T → MemLp (varpi T) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    obtain ⟨_, _, _, _, _, _, _, hsol⟩ := id hvarpi
    exact fun T hT => (hsol T hT).slice_L2 T ⟨hT.le, le_rfl⟩
  refine ⟨fun T hT => ?_, ?_⟩
  · have h := dualDom_duality hd U hU_lip hU_nonneg hU_confined γ ε hγ hε e κ φR varpi z hvarpi
      hz T hT
    have hint : Integrable (fun x => |e x|) (GKEK.gibbs U ε) :=
      Integrable.of_bound he_cont.abs.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x)
    rw [← h]
    exact integral_mono_ae hint ((hsol T hT).integrable (by norm_num)) (hcmp T hT.le)
  · obtain ⟨Cη, hCη, hdecay⟩ := GKEK.Internal.Wells.localization_time U hU_lip hU_nonneg
      hU_confined q_a q_b hStanding γ lam R 1 hγ one_pos hlam hlamR A B hAB r_a r_b hra hrb
      hA_ball hB_ball hAwell hBwell
    have hdec := hdecay ε hε hεle k hk (fun _ => varpi) hvarpi
    set M : ℝ := Cη * ε⁻¹ * Real.exp (1 / ε) with hM
    have hM_pos : 0 < M := by positivity
    set Z : ℝ := (GKEK.gibbsTotalMass U ε).toReal with hZ
    have hZ0 : 0 ≤ Z := ENNReal.toReal_nonneg
    refine squeeze_zero_norm' (a := fun T : ℝ => 2 * Z * Real.exp (-T / M)) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
      have hmeas : AEStronglyMeasurable (fun x => |e x| * varpi T x) (GKEK.gibbs U ε) :=
        he_cont.abs.aestronglyMeasurable.mul (hvsol T hT).aestronglyMeasurable
      have hle : ∀ᵐ x ∂GKEK.gibbs U ε, ‖|e x| * varpi T x‖ ≤ ‖varpi T x‖ :=
        Filter.Eventually.of_forall fun x => by
          rw [norm_mul, Real.norm_eq_abs, abs_abs]
          calc |e x| * ‖varpi T x‖ ≤ 1 * ‖varpi T x‖ :=
                mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
            _ = ‖varpi T x‖ := one_mul _
      have hg : MemLp (fun x => |e x| * varpi T x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
        (hvsol T hT).mono hmeas hle
      have h1 := dualDom_norm_integral_le (GKEK.gibbs U ε) hg
      have h2 : eLpNorm (fun x => |e x| * varpi T x) 2 (GKEK.gibbs U ε) ≤
          eLpNorm (varpi T) 2 (GKEK.gibbs U ε) := eLpNorm_mono_ae hmeas hle
      have h3 := ENNReal.toReal_mono (hvsol T hT).eLpNorm_ne_top h2
      have h4 := hdec T hT.le
      have hsq : Real.sqrt Z * Real.sqrt Z = Z := Real.mul_self_sqrt hZ0
      calc ‖∫ x, |e x| * varpi T x ∂GKEK.gibbs U ε‖
          ≤ (eLpNorm (fun x => |e x| * varpi T x) 2 (GKEK.gibbs U ε)).toReal * Real.sqrt Z := h1
        _ ≤ (2 * Real.exp (-T / M) * Real.sqrt Z) * Real.sqrt Z := by
          gcongr
          exact h3.trans h4
        _ = 2 * Z * Real.exp (-T / M) := by
          rw [mul_assoc, hsq]
          ring
    · have h1 : Filter.Tendsto (fun T : ℝ => -T / M) Filter.atTop Filter.atBot := by
        have h0 : Filter.Tendsto (fun T : ℝ => T / M) Filter.atTop Filter.atTop :=
          Filter.tendsto_id.atTop_div_const hM_pos
        exact (Filter.tendsto_neg_atTop_atBot.comp h0).congr fun T => by simp [neg_div]
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (2 * Z)

end GKEK.Internal.Wells
