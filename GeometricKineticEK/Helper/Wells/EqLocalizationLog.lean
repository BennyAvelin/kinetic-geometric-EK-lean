/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.PropMassLocalizationDualDomination
public import GeometricKineticEK.Helper.Wells.EqCompensatedSource
public import GeometricKineticEK.Helper.Wells.PropAbsorbedDecay
public import GeometricKineticEK.Helper.Wells.ItemCauchyExistence
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.SmoothStationary
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # Integrated minimum of two dual estimates

Equation (eq:localization-log): for the compensated error `e = h*_{k,ε} - f` of the finite-penalty
adjoint potential, with dominating source `φ_ε = |𝓛*_ε f| + 1_{ℋ ≥ R}` and `α_ε = ∫ φ_ε dμ_ε`,
`∫ |e| dμ_ε ≤ M_η(ε) α_ε (1 + log (2 ‖φ_ε‖₂ √Z_ε / α_ε))`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

section Scalar

/-- The integral of the minimum of the constant `α` and the exponential `c e^{-t/M}`
over `(0, T]` is at most `M α (1 + log (c / α))`, for `0 < α < c`. -/
private theorem locLog_scalar {α c M T : ℝ} (hα : 0 < α) (hαc : α < c) (hM : 0 < M) :
    ∫ t in Ioc 0 T, min α (c * Real.exp (-t / M)) ≤ M * α * (1 + Real.log (c / α)) := by
  have hc : 0 < c := hα.trans hαc
  have hlog : 0 < Real.log (c / α) := Real.log_pos ((one_lt_div hα).2 hαc)
  set ts : ℝ := M * Real.log (c / α) with hts
  have hts_pos : 0 < ts := mul_pos hM hlog
  set G : ℝ → ℝ := fun t => min α (c * Real.exp (-t / M)) with hG
  have hexp : ∀ t : ℝ, Real.exp (-t / M) = Real.exp ((-1 / M) * t) := fun t => by
    congr 1; ring
  have hneg : -1 / M < 0 := div_neg_of_neg_of_pos (by norm_num) hM
  have hGc : Continuous G :=
    continuous_const.min (continuous_const.mul (Real.continuous_exp.comp
      (continuous_neg.div_const M)))
  have hG0 : ∀ t, 0 ≤ G t := fun t => le_min hα.le (by positivity)
  have hGle : ∀ t, G t ≤ c * Real.exp ((-1 / M) * t) := fun t => by
    rw [← hexp]; exact min_le_right _ _
  have hmaj : ∀ s : ℝ, IntegrableOn (fun t : ℝ => c * Real.exp ((-1 / M) * t)) (Ioi s) :=
    fun s => (integrableOn_exp_mul_Ioi hneg s).const_mul c
  have hGint : ∀ s : ℝ, IntegrableOn G (Ioi s) := fun s =>
    (hmaj s).mono' hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 t)]; exact hGle t)
  have h1 : ∫ t in Ioc 0 T, G t ≤ ∫ t in Ioi 0, G t :=
    setIntegral_mono_set (hGint 0) (Filter.Eventually.of_forall hG0)
      (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  have hsplit : ∫ t in Ioi 0, G t = (∫ t in Ioc 0 ts, G t) + ∫ t in Ioi ts, G t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi _ (hGint ts),
      Ioc_union_Ioi_eq_Ioi hts_pos.le]
    exact (hGc.integrableOn_Icc (a := 0) (b := ts)).mono_set Ioc_subset_Icc_self
  have h2 : ∫ t in Ioc 0 ts, G t ≤ α * ts := by
    calc ∫ t in Ioc 0 ts, G t ≤ ∫ t in Ioc 0 ts, α :=
          setIntegral_mono_on (hGc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (by simp)) measurableSet_Ioc (fun t _ => min_le_left _ _)
      _ = α * ts := by
          rw [setIntegral_const]; simp [Real.volume_real_Ioc, hts_pos.le, mul_comm]
  have h3 : ∫ t in Ioi ts, G t ≤ M * α := by
    calc ∫ t in Ioi ts, G t ≤ ∫ t in Ioi ts, c * Real.exp ((-1 / M) * t) :=
          setIntegral_mono_on (hGint ts) (hmaj ts) measurableSet_Ioi (fun t _ => hGle t)
      _ = c * (-Real.exp ((-1 / M) * ts) / (-1 / M)) := by
          rw [integral_const_mul, integral_exp_mul_Ioi hneg]
      _ = M * α := by
          have : Real.exp ((-1 / M) * ts) = α / c := by
            rw [hts, show (-1 / M) * (M * Real.log (c / α)) = -Real.log (c / α) by
              field_simp, Real.exp_neg, Real.exp_log (div_pos hc hα), inv_div]
          rw [this]
          field_simp
  calc ∫ t in Ioc 0 T, G t ≤ ∫ t in Ioi 0, G t := h1
    _ ≤ α * ts + M * α := by rw [hsplit]; exact add_le_add h2 h3
    _ = M * α * (1 + Real.log (c / α)) := by rw [hts]; ring

end Scalar

section Lifting

variable {d : ℕ}

private theorem locLog_ham_continuous (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  unfold GKEK.ham
  exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)

/-- An essentially bounded function has an almost-everywhere bound. -/
private theorem locLog_ae_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℝ} (h : MemLp g (⊤ : ℝ≥0∞) μ) : ∃ C : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ C := by
  refine ⟨(eLpNormEssSup g μ).toReal, ?_⟩
  have hne : eLpNormEssSup g μ ≠ ⊤ := by
    have h1 := h.eLpNorm_lt_top
    rw [eLpNorm_exponent_top h.aestronglyMeasurable] at h1
    exact h1.ne
  filter_upwards [ae_le_eLpNormEssSup (f := g) (μ := μ)] with x hx
  exact (ENNReal.toReal_mono hne hx).trans_eq' (by simp [toReal_eNorm])

/-- `f` is locally constant at each point of the sublevel `{ham U ≤ lam}`, since its first
derivative vanishes off `Kf ⊆ {lam < ham U}`. -/
private theorem locLog_locally_const (U : GKEK.Pos d → ℝ) (lam : ℝ) (f : GKEK.Phase d → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f) (Kf : Set (GKEK.Phase d))
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf)
    {x : GKEK.Phase d} (hx : GKEK.ham U x ≤ lam) : ∀ᶠ y in 𝓝 x, f y = f x := by
  have hxn : x ∉ tsupport (fun y => iteratedFDeriv ℝ 1 f y) := fun h =>
    absurd (hKf_high (hKf_deriv 1 one_pos h)) (not_lt.2 hx)
  have h0 : ∀ᶠ y in 𝓝 x, iteratedFDeriv ℝ 1 f y = 0 := by
    have := notMem_tsupport_iff_eventuallyEq.1 hxn
    exact this.mono fun y hy => by simpa using hy
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 h0
  have hd : DifferentiableOn ℝ f (Metric.ball x r) :=
    (hf_smooth.differentiable (by simp)).differentiableOn
  have hder : ∀ y ∈ Metric.ball x r, fderiv ℝ f y = 0 := fun y hy => by
    have := hball y hy
    ext v
    have h1 := congrArg (fun L => L (fun _ => v)) this
    simpa [iteratedFDeriv_one_apply] using h1
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  exact (convex_ball x r).is_const_of_fderivWithin_eq_zero hd
    (fun z hz => by rw [fderivWithin_of_isOpen Metric.isOpen_ball hz]; exact hder z hz) hy
      (Metric.mem_ball_self hr)

/-- The compactly supported smooth `f` is a boundary lifting for `A` and `B` when it equals one
on `A`, zero on `B`, and both terminals lie in the sublevel `{ham U ≤ lam}`. -/
private theorem locLog_boundary_lifting (U : GKEK.Pos d → ℝ) (lam : ℝ)
    (A B : Set (GKEK.Phase d)) (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f) (Kf : Set (GKEK.Phase d))
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf)
    (hA : ∀ x ∈ A, GKEK.ham U x ≤ lam ∧ f x = 1)
    (hB : ∀ x ∈ B, GKEK.ham U x ≤ lam ∧ f x = 0) :
    GKEK.Internal.Capacity.IsKineticBoundaryLifting A B f := by
  refine ⟨⟨hf_smooth, hf_compact⟩, interior {y | f y = 1}, interior {y | f y = 0},
    isOpen_interior, isOpen_interior, ?_, ?_, ?_, fun x hx => interior_subset hx,
    fun x hx => interior_subset hx⟩
  · intro x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [locLog_locally_const U lam f hf_smooth Kf hKf_high hKf_deriv (hA x hx).1]
      with y hy
    rw [hy, (hA x hx).2]
  · intro x hx
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [locLog_locally_const U lam f hf_smooth Kf hKf_high hKf_deriv (hB x hx).1]
      with y hy
    rw [hy, (hB x hx).2]
  · refine Set.disjoint_left.2 fun x h1 h2 => ?_
    have h1' : f x = 1 := interior_subset h1
    have h2' : f x = 0 := interior_subset h2
    rw [h1'] at h2'
    exact one_ne_zero h2'

/-- The dominating source `φ = |𝓛*_ε f| + 1_{ℋ ≥ R}` is measurable and essentially bounded for
Lebesgue measure. -/
private theorem locLog_phi_data (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε R : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (f : GKEK.Phase d → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_compact : HasCompactSupport f) :
    Measurable (fun x : GKEK.Phase d =>
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x) ∧
    ∃ C : ℝ, ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)),
      ‖|GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x‖ ≤ C := by
  have hf : GKEK.IsPhaseTest f := ⟨hf_smooth, hf_compact⟩
  have hUloc : LocallyLipschitzOn (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hU_lip.locallyLipschitzOn
  obtain ⟨hGmeas, -⟩ := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ hUloc .forward f hf (Set.subset_univ _)
  obtain ⟨-, hL, -⟩ := GKEK.Internal.Capacity.pde_lifting_smooth_stationary .adjoint U γ ε hγ hε
    hU_lip f hf
  have hLmeas : Measurable (fun x : GKEK.Phase d =>
      GKEK.adjOp U γ ε (fun z => f z.2) (0, x)) := by
    convert hGmeas.neg using 1
    funext x
    simp [GKEK.gibbsAdjointTestOperator]
  have hHmeas : MeasurableSet {x : GKEK.Phase d | R ≤ GKEK.ham U x} :=
    (isClosed_Ici.preimage (locLog_ham_continuous U hU_lip)).measurableSet
  refine ⟨hLmeas.abs.add (measurable_const.indicator hHmeas), ?_⟩
  have hL' : MemLp (fun x : GKEK.Phase d => GKEK.adjOp U γ ε (fun z => f z.2) (0, x)) ⊤
      (volume : Measure (GKEK.Phase d)) := by
    have := hL
    unfold GKEK.EssentiallyBoundedOn at this
    rw [Measure.restrict_univ] at this
    simpa using this
  obtain ⟨C, hC⟩ := locLog_ae_bound hL'
  refine ⟨C + 1, ?_⟩
  filter_upwards [hC] with x hx
  have h1 : ‖{x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x‖ ≤ 1 := by
    by_cases h : x ∈ {x | R ≤ GKEK.ham U x} <;> simp [Set.indicator, h]
  have h2 : 0 ≤ |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
      {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x := by
    refine add_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  rw [Real.norm_eq_abs, abs_of_nonneg h2]
  have h3 : {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x ≤ 1 :=
    (le_abs_self _).trans (by simpa using h1)
  have h4 : |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| ≤ C := by
    simpa [Real.norm_eq_abs] using hx
  linarith

end Lifting

section Gibbs

variable {d : ℕ}

/-- The finite-penalty adjoint potential is continuous: in the `some` case of the finite
selector this is the continuity field of the full specification, in the `none` and `k ≤ 0` cases
the function is the constant `0`. Copied from the private helper `dualDom_penalized_continuous`
of `PropMassLocalizationDualDomination.lean` (same repository, Apache 2.0). -/
private theorem locLog_penalized_continuous (U : GKEK.Pos d → ℝ) (γ ε k : ℝ)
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
`dualDom_gibbs_le_volume` of `PropMassLocalizationDualDomination.lean` (same repository,
Apache 2.0). -/
private theorem locLog_gibbs_le_volume (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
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

/-- Lebesgue measure is absolutely continuous with respect to the Gibbs measure (positive
density). -/
private theorem locLog_volume_ac_gibbs (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hLip : LocallyLipschitz U) : (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
  rw [GKEK.gibbs]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp
      (Real.continuous_exp.comp
        ((locLog_ham_continuous U hLip).neg.div_const ε)).measurable).aemeasurable
  · exact Filter.Eventually.of_forall fun x => by
      simp [ENNReal.ofReal_eq_zero, Real.exp_pos]

/-- Cauchy--Schwarz in the form `‖∫ g dμ‖ ≤ ‖g‖₂ √(μ univ)` for a finite measure. Copied from
the private helper `dualDom_norm_integral_le` of `PropMassLocalizationDualDomination.lean`
(same repository, Apache 2.0). -/
private theorem locLog_norm_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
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

/-- Hölder (Cauchy--Schwarz) for the pairing of two `L²` functions. -/
private theorem locLog_holder {α : Type*} [MeasurableSpace α] (μ : Measure α) {g v : α → ℝ}
    (hg : MemLp g (2 : ℝ≥0∞) μ) (hv : MemLp v (2 : ℝ≥0∞) μ) :
    ∫ x, g x * v x ∂μ ≤ (eLpNorm g 2 μ).toReal * (eLpNorm v 2 μ).toReal := by
  have h1 : ∫ x, g x * v x ∂μ ≤ ∫ x, ‖g x * v x‖ ∂μ :=
    (le_abs_self _).trans (by simpa using norm_integral_le_integral_norm (fun x => g x * v x))
  have hmeas : AEStronglyMeasurable (fun x => g x * v x) μ :=
    hg.aestronglyMeasurable.mul hv.aestronglyMeasurable
  rw [integral_norm_eq_lintegral_eNorm hmeas] at h1
  have h2 : eLpNorm (fun x => g x * v x) 1 μ ≤ eLpNorm g 2 μ * eLpNorm v 2 μ := by
    have := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (p := 2) (q := 2) (r := 1) (μ := μ)
      (fun a b : ℝ => a * b) 1 (by fun_prop) hg.aestronglyMeasurable hv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simp [norm_mul])
    simpa using this
  rw [eLpNorm_one_eq_lintegral_eNorm hmeas] at h2
  have hne : eLpNorm g 2 μ * eLpNorm v 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top hv.eLpNorm_ne_top
  refine h1.trans ((ENNReal.toReal_mono hne h2).trans_eq ?_)
  rw [ENNReal.toReal_mul]

end Gibbs

section Main

variable {d : ℕ}

private theorem locLog_standing_pos {U : GKEK.Pos d → ℝ} {q_a q_b : GKEK.Pos d}
    (hStanding : GKEK.Standing U q_a q_b) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    exact absurd (Subsingleton.elim q_a q_b) hStanding.ne
  · exact h

private theorem locLog_domain {α : Type*} [MeasurableSpace α] (S : Set α) {g : α → ℝ}
    (hg : Measurable g) : GKEK.MeasurableOnDomain S g :=
  hg.comp measurable_subtype_coe

private theorem locLog_essBdd {α : Type*} [MeasurableSpace α] (μ : Measure α) (S : Set α)
    {g : α → ℝ} (hg : Measurable g) (C : ℝ) (hC : ∀ᵐ x ∂μ.restrict S, ‖g x‖ ≤ C) :
    GKEK.EssentiallyBoundedOn μ S g :=
  memLp_top_of_bound hg.aestronglyMeasurable C hC

/-- The absorption `κ = k 1_S + 1_{ℋ ≥ R}` is measurable, bounded by `k + 1` and nonnegative. -/
private theorem locLog_kappa (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (S : Set (GKEK.Phase d)) (hS : MeasurableSet S) (R k : ℝ) (hk : 1 ≤ k) :
    Measurable (fun x : GKEK.Phase d => k * S.indicator (fun _ => (1 : ℝ)) x +
      {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x) ∧
    (∀ x : GKEK.Phase d, ‖k * S.indicator (fun _ => (1 : ℝ)) x +
      {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x‖ ≤ k + 1) ∧
    (∀ x : GKEK.Phase d, 0 ≤ k * S.indicator (fun _ => (1 : ℝ)) x +
      {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x) := by
  have hH : MeasurableSet {x : GKEK.Phase d | R ≤ GKEK.ham U x} :=
    (isClosed_Ici.preimage (locLog_ham_continuous U hU_lip)).measurableSet
  have hk0 : 0 ≤ k := by linarith
  refine ⟨(measurable_const.mul (measurable_const.indicator hS)).add
    (measurable_const.indicator hH), fun x => ?_, fun x => ?_⟩
  · by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ {x : GKEK.Phase d | R ≤ GKEK.ham U x} <;>
      simp [Set.indicator, h1, h2, abs_of_nonneg hk0,
        abs_of_nonneg (show 0 ≤ k + 1 by linarith)] <;> linarith
  · exact add_nonneg (mul_nonneg hk0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _))
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Positivity of the total dominating: `φ ≥ 1_{ℋ ≥ R}` and the open set `{ℋ > R}` is nonempty
(large momentum), so it has positive Gibbs mass. -/
private theorem locLog_alpha_pos (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q) (hd : 0 < d) (ε R : ℝ) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (φ : GKEK.Phase d → ℝ) (hφ_int : Integrable φ (GKEK.gibbs U ε))
    (hφ_ge : ∀ x, {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x ≤ φ x) :
    0 < ∫ x, φ x ∂GKEK.gibbs U ε := by
  set S : Set (GKEK.Phase d) := {x | R < GKEK.ham U x} with hS
  have hS_open : IsOpen S := isOpen_lt continuous_const (locLog_ham_continuous U hU_lip)
  have hne : S.Nonempty := by
    refine ⟨GKEK.Phase.mk 0 (EuclideanSpace.single (⟨0, hd⟩ : Fin d) (2 * |R| + 2)), ?_⟩
    change R < GKEK.ham U _
    have h1 : ‖EuclideanSpace.single (⟨0, hd⟩ : Fin d) (2 * |R| + 2)‖ = 2 * |R| + 2 := by
      rw [EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h2 : GKEK.ham U (GKEK.Phase.mk 0 (EuclideanSpace.single (⟨0, hd⟩ : Fin d)
        (2 * |R| + 2))) = U 0 + (2 * |R| + 2) ^ 2 / 2 := by
      simp [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.p, GKEK.Phase.q, h1]
    rw [h2]
    nlinarith [hU_nonneg 0, abs_nonneg R, le_abs_self R, sq_nonneg (|R| + 1)]
  have hvol : 0 < (volume : Measure (GKEK.Phase d)) S := hS_open.measure_pos volume hne
  have hg : 0 < GKEK.gibbs U ε S := by
    rw [pos_iff_ne_zero]
    intro h0
    exact hvol.ne' (locLog_volume_ac_gibbs U ε hU_lip h0)
  have hreal : 0 < (GKEK.gibbs U ε).real S := ENNReal.toReal_pos hg.ne' (measure_ne_top _ _)
  have hind : Integrable (S.indicator (fun _ => (1 : ℝ))) (GKEK.gibbs U ε) :=
    (integrable_const (1 : ℝ)).indicator hS_open.measurableSet
  calc 0 < (GKEK.gibbs U ε).real S := hreal
    _ = ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂GKEK.gibbs U ε := by
        rw [integral_indicator_const _ hS_open.measurableSet]; simp
    _ ≤ ∫ x, φ x ∂GKEK.gibbs U ε := by
        refine integral_mono hind hφ_int fun x => ?_
        by_cases hx : x ∈ S
        · have : x ∈ {x | R ≤ GKEK.ham U x} := (show R < GKEK.ham U x from hx).le
          have h1 : S.indicator (fun _ => (1 : ℝ)) x = 1 := by simp [Set.indicator, hx]
          have h2 : {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x = 1 := by
            simp [Set.indicator, this]
          rw [h1]; exact h2 ▸ hφ_ge x
        · have h1 : S.indicator (fun _ => (1 : ℝ)) x = 0 := by simp [Set.indicator, hx]
          rw [h1]
          exact (Set.indicator_nonneg (fun _ _ => zero_le_one) x).trans (hφ_ge x)

/-- The pairing of the nonnegative source `φ ∈ L²` with a function `v ∈ L²` valued in `[0,1]`
is nonnegative, at most `∫ φ`, and at most `‖φ‖₂ N` when `‖v‖₂ ≤ N`. -/
private theorem locLog_pairing_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (φ v : α → ℝ) (hφ : MemLp φ (2 : ℝ≥0∞) μ) (hv : MemLp v (2 : ℝ≥0∞) μ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hv01 : ∀ᵐ x ∂μ, 0 ≤ v x ∧ v x ≤ 1) (N : ℝ)
    (hN : (eLpNorm v 2 μ).toReal ≤ N) :
    0 ≤ ∫ x, φ x * v x ∂μ ∧ ∫ x, φ x * v x ∂μ ≤ ∫ x, φ x ∂μ ∧
      ∫ x, φ x * v x ∂μ ≤ (eLpNorm φ 2 μ).toReal * N := by
  refine ⟨integral_nonneg_of_ae ?_, ?_, ?_⟩
  · filter_upwards [hv01] with x hx
    exact mul_nonneg (hφ_nn x) hx.1
  · have hint : Integrable (fun x => φ x * v x) μ := hφ.integrable_mul hv
    refine integral_mono_ae hint (hφ.integrable (by norm_num)) ?_
    filter_upwards [hv01] with x hx
    exact mul_le_of_le_one_right (hφ_nn x) hx.2
  · exact (locLog_holder μ hφ hv).trans
      (mul_le_mul_of_nonneg_left hN ENNReal.toReal_nonneg)

end Main

/-- **Integrated minimum of two dual estimates** (equation (eq:localization-log)). For every `η > 0`
there is `Cη > 0`, depending only on the fixed well data, such that for all `0 < ε ≤ 1` and all
`k ≥ 1`, the compensated error `e = h*_{k,ε} - f` and the dominating source
`φ = |𝓛*_ε f| + 1_{ℋ ≥ R}` satisfy `0 < Z_ε < ∞`, `φ ∈ L²(μ_ε)`, `e ∈ L¹(μ_ε)`, `α = ∫ φ dμ_ε > 0`
and `∫ |e| dμ_ε ≤ M α (1 + log (2 ‖φ‖₂ √Z / α))` with `M = Cη ε⁻¹ e^{η/ε}`. -/
theorem localization_log {d : ℕ} (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (γ lam R η : ℝ)
    (hγ : 0 < γ) (hη : 0 < η)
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
    ∃ Cη : ℝ, 0 < Cη ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℝ, 1 ≤ k →
      let e : GKEK.Phase d → ℝ := fun x =>
        GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x - f x
      let φ : GKEK.Phase d → ℝ := fun x =>
        |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
          {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
      let α := ∫ x, φ x ∂GKEK.gibbs U ε
      let Z := (GKEK.gibbsTotalMass U ε).toReal
      let M := Cη * ε⁻¹ * Real.exp (η / ε)
      (0 < GKEK.gibbsTotalMass U ε ∧ GKEK.gibbsTotalMass U ε < ⊤) ∧
        MemLp φ 2 (GKEK.gibbs U ε) ∧ Integrable (fun x => |e x|) (GKEK.gibbs U ε) ∧ 0 < α ∧
        (∫ x, |e x| ∂GKEK.gibbs U ε ≤
          M * α * (1 + Real.log
            (2 * (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal * Real.sqrt Z / α))) := by
  classical
  have hd : 0 < d := locLog_standing_pos hStanding
  have hR : max (U q_a) (U q_b) < R := lt_trans hlam.1 hlamR
  obtain ⟨Cη, hCη, hdecay⟩ :=
    GKEK.Internal.Wells.absorbed_decay_unit U hU_lip hU_nonneg hU_confined q_a q_b hStanding γ
      lam R η hγ hη hlam hR A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  refine ⟨Cη, hCη, fun ε hε hεle k hk => ?_⟩
  intro e φ α Z M
  -- the Gibbs measure is finite and positive
  have hfinM : GKEK.gibbsTotalMass U ε < ⊤ :=
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hU_lip hU_nonneg
      hU_confined).1
  have hfin : IsFiniteMeasure (GKEK.gibbs U ε) := ⟨hfinM⟩
  have hposM : 0 < GKEK.gibbsTotalMass U ε := by
    rw [GKEK.gibbsTotalMass, pos_iff_ne_zero]
    intro h0
    have h1 : (0 : ℝ≥0∞) < volume (Set.univ : Set (GKEK.Phase d)) :=
      isOpen_univ.measure_pos volume ⟨0, Set.mem_univ _⟩
    exact h1.ne' (locLog_volume_ac_gibbs U ε hU_lip h0)
  -- the source `φ`
  obtain ⟨hφmeas, C, hC⟩ := locLog_phi_data U hU_lip γ ε R hγ hε f hf_smooth hf_compact
  have hφ_ae : ∀ᵐ x ∂GKEK.gibbs U ε, ‖φ x‖ ≤ C :=
    (Measure.absolutelyContinuous_of_le (locLog_gibbs_le_volume U ε hε hU_nonneg)).ae_le hC
  have hφ_mem : MemLp φ 2 (GKEK.gibbs U ε) :=
    MemLp.of_bound hφmeas.aestronglyMeasurable C hφ_ae
  have hφ_int : Integrable φ (GKEK.gibbs U ε) := hφ_mem.integrable (by norm_num)
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x =>
    add_nonneg (abs_nonneg _) (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hφ_ge : ∀ x, {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x ≤ φ x := fun x =>
    le_add_of_nonneg_left (abs_nonneg _)
  have hαpos : 0 < α := locLog_alpha_pos U hU_lip hU_nonneg hd ε R φ hφ_int hφ_ge
  -- the compensated error
  have he_cont : Continuous e :=
    (locLog_penalized_continuous U γ ε k A.1 B.1).sub hf_smooth.continuous
  have hlift := locLog_boundary_lifting U lam A.1 B.1 f hf_smooth hf_compact Kf hKf_high
    hKf_deriv
    (fun x hx => ⟨connectedComponentIn_subset _ _ (hAwell hx), hfA x (hAwell hx)⟩)
    (fun x hx => ⟨connectedComponentIn_subset _ _ (hBwell hx), hfB x (hBwell hx)⟩)
  obtain ⟨hbound, Ge, hGe, hGeL2, hEq, hFφ⟩ :=
    GKEK.Internal.Wells.compensated_source_equation U hU_lip hU_nonneg hU_confined q_a q_b
      hStanding γ ε lam r_a r_b R hγ hε hεle hra hrb hlam hlamR A B hAB hA_ball hB_ball hAwell
      hBwell f hlift hf_range ⟨k, hk⟩
  have hint_e : Integrable (fun x => |e x|) (GKEK.gibbs U ε) :=
    Integrable.of_bound he_cont.abs.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x)
  -- the evolutions
  let κ : GKEK.Phase d → ℝ := fun x =>
    k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x +
      {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
  obtain ⟨κm, κb, κn⟩ := locLog_kappa U hU_lip (interior A.1 ∪ interior B.1)
    (isOpen_interior.union isOpen_interior).measurableSet R k hk
  have hκ_bdd : GKEK.EssentiallyBoundedOn volume Set.univ κ :=
    locLog_essBdd _ _ κm (k + 1) (Filter.Eventually.of_forall κb)
  have hκ_nn : ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)), 0 ≤ κ x :=
    Filter.Eventually.of_forall κn
  obtain ⟨varpi, hvarpi, -, -⟩ := GKEK.Internal.Wells.cauchy_existence hd .forward U hU_lip
    hU_nonneg hU_confined γ ε hγ hε (fun _ => 1) (fun _ => 0) κ
    (locLog_domain _ measurable_const) (locLog_domain _ measurable_const)
    (locLog_domain _ κm)
    (locLog_essBdd _ _ measurable_const 1 (Filter.Eventually.of_forall fun x => by simp))
    (locLog_essBdd _ _ measurable_const 0 (Filter.Eventually.of_forall fun x => by simp))
    hκ_bdd hκ_nn
  have hφ_slice : ∀ᵐ w ∂(volume : Measure (ℝ × GKEK.Phase d)), ‖φ w.2‖ ≤ C :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (GKEK.Phase d)))).ae hC
  obtain ⟨z, hz, -, -⟩ := GKEK.Internal.Wells.cauchy_existence hd .adjoint U hU_lip
    hU_nonneg hU_confined γ ε hγ hε (fun x => |e x|) (fun w => φ w.2) κ
    (locLog_domain _ he_cont.abs.measurable) (locLog_domain _ (hφmeas.comp measurable_snd))
    (locLog_domain _ κm)
    (locLog_essBdd _ _ he_cont.abs.measurable 1
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hbound x))
    (locLog_essBdd _ _ (hφmeas.comp measurable_snd) C (ae_restrict_of_ae hφ_slice))
    hκ_bdd hκ_nn
  -- dual domination
  obtain ⟨hdual, hlim⟩ := GKEK.Internal.Wells.mass_localization_dual_domination U hU_lip
    hU_nonneg hU_confined q_a q_b hStanding γ ε k lam R hγ hε hεle hk hlam hlamR A B hAB r_a r_b
    hra hrb hA_ball hB_ball hAwell hBwell f hf_smooth hf_compact hf_range hfA hfB Kf
    hKf_compact hKf_high hKf_deriv Ge hGe hGeL2 hEq hbound hFφ varpi z hvarpi hz
  -- the pairing estimates
  have hvmem : ∀ t : ℝ, 0 < t → MemLp (varpi t) 2 (GKEK.gibbs U ε) := by
    obtain ⟨_, _, _, _, _, _, _, hsol⟩ := id hvarpi
    exact fun T hT => (hsol T hT).slice_L2 T ⟨hT.le, le_rfl⟩
  have hM : 0 < M := by positivity
  have hαZ : α ≤ (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal * Real.sqrt Z :=
    (le_abs_self α).trans (by
      have h := locLog_norm_integral_le (GKEK.gibbs U ε) hφ_mem
      rw [Real.norm_eq_abs] at h
      exact h)
  have hαc : α < 2 * (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal * Real.sqrt Z := by
    nlinarith
  have hP : ∀ t : ℝ, 0 < t → 0 ≤ ∫ x, φ x * varpi t x ∂GKEK.gibbs U ε ∧
      ∫ x, φ x * varpi t x ∂GKEK.gibbs U ε ≤
        min α (2 * (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal * Real.sqrt Z *
          Real.exp (-t / M)) := by
    intro t ht
    obtain ⟨hv01, hvL2⟩ := hdecay ε hε hεle k hk varpi hvarpi t ht.le
    obtain ⟨h0, h1, h2⟩ := locLog_pairing_bound (GKEK.gibbs U ε) φ (varpi t) hφ_mem (hvmem t ht)
      hφ_nn hv01 (2 * Real.exp (-t / M) * Real.sqrt Z) hvL2
    refine ⟨h0, le_min h1 (h2.trans_eq ?_)⟩
    ring
  have hK : ∀ T : ℝ, 0 < T →
      ∫ t in Ioc 0 T, ∫ x, φ x * varpi t x ∂GKEK.gibbs U ε ∂volume ≤
        M * α * (1 + Real.log (2 * (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal * Real.sqrt Z / α)) := by
    intro T hT
    refine le_trans (integral_mono_of_nonneg ?_ ?_ ?_) (locLog_scalar hαpos hαc hM)
    · exact (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun t ht => (hP t ht.1).1)
    · exact (continuous_const.min (continuous_const.mul (Real.continuous_exp.comp
        (continuous_neg.div_const M)))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · exact (ae_restrict_iff' measurableSet_Ioc).2
        (Filter.Eventually.of_forall fun t ht => (hP t ht.1).2)
  refine ⟨⟨hposM, hfinM⟩, hφ_mem, hint_e, hαpos, ?_⟩
  have hlim' := hlim.add_const
    (M * α * (1 + Real.log (2 * (eLpNorm φ 2 (GKEK.gibbs U ε)).toReal * Real.sqrt Z / α)))
  rw [zero_add] at hlim'
  refine ge_of_tendsto hlim' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact (hdual T hT).trans (add_le_add_right (hK T hT) _)

end GKEK.Internal.Wells
