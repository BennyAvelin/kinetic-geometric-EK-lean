/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqFinitePenaltyEquation
public import GeometricKineticEK.Helper.Wells.EqPotentialSelection
public import GeometricKineticEK.Helper.Wells.EqCompensatedSourceTerminalIndicator
public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.SmoothStationary
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

/-! # Compensated adjoint stationary equation -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

private theorem compSrc_closed {d : ℕ}
    (A : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) : IsClosed A.1 := by
  rcases A.2 with ⟨Ω, _, hAeq⟩
  rw [hAeq]
  exact isClosed_closure

private theorem compSrc_indicator_bound {α : Type*} (S : Set α) (c : ℝ) (hc : 0 ≤ c)
    (x : α) : ‖c * S.indicator (fun _ => (1 : ℝ)) x‖ ≤ c := by
  by_cases hx : x ∈ S <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, hx, abs_of_nonneg hc, hc]

/-- Existence of the zero-datum whole-space Cauchy solution with source `k 1_A` and absorption
`k 1_{A° ∪ B°}` in either direction (item (item:cauchy-existence)); the same construction as the
private helper of equation (eq:finite-penalty-equation). -/
private theorem compSrc_cauchy_exists {d : ℕ} (hd : 0 < d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (k : {r : ℝ // 0 < r}) :
    ∃ u : ℝ → GKEK.Phase d → ℝ,
      GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip hU_nonneg
        hU_confined γ hγ ε hε (fun _ => 0)
        (fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1)
          (fun _ => (1 : ℝ)) x) u := by
  let κ : GKEK.Phase d → ℝ :=
    fun x => k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x
  let g : ℝ × GKEK.Phase d → ℝ :=
    fun z => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) z.2
  have hκ_meas_global : Measurable κ :=
    measurable_const.mul <| Measurable.indicator measurable_const
      (measurableSet_interior.union measurableSet_interior)
  have hg_meas_global : Measurable g :=
    measurable_const.mul <|
      (Measurable.indicator measurable_const (compSrc_closed A).measurableSet).comp
        measurable_snd
  have hf_meas : GKEK.MeasurableOnDomain Set.univ (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    change Measurable (fun _ : {x : GKEK.Phase d // x ∈ Set.univ} => (0 : ℝ))
    exact measurable_const
  have hκ_meas : GKEK.MeasurableOnDomain Set.univ κ := by
    unfold GKEK.MeasurableOnDomain
    exact hκ_meas_global.comp measurable_subtype_coe
  have hg_meas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.MeasurableOnDomain
    exact hg_meas_global.comp measurable_subtype_coe
  have hf_bound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const (μ := volume.restrict Set.univ) (0 : ℝ)
  have hκ_bound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_of_bound (μ := volume.restrict Set.univ)
      hκ_meas_global.aestronglyMeasurable k.1
      (Filter.Eventually.of_forall fun x => compSrc_indicator_bound _ k.1 k.2.le x)
  have hg_bound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_of_bound
      (μ := volume.restrict (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
      hg_meas_global.aestronglyMeasurable k.1
      (Filter.Eventually.of_forall fun z => compSrc_indicator_bound A.1 k.1 k.2.le z.2)
  have hκ_nonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    refine Filter.Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · simp [κ, hx, k.2.le]
    · simp [κ, hx]
  obtain ⟨u, hu, _, _⟩ :=
    GKEK.Internal.Wells.cauchy_existence hd direction U hU_lip hU_nonneg
      hU_confined γ ε hγ hε (fun _ => 0) g κ hf_meas hg_meas hκ_meas
      hf_bound hg_bound hκ_bound hκ_nonneg
  exact ⟨u, hu⟩

private theorem compSrc_standing_pos {d : ℕ} {U : GKEK.Pos d → ℝ} {q_a q_b : GKEK.Pos d}
    (hStanding : GKEK.Standing U q_a q_b) : 0 < d := by
  rcases Nat.eq_zero_or_pos d with h | h
  · subst h
    exact absurd (Subsingleton.elim q_a q_b) hStanding.ne
  · exact h

/-- The facts about the finite-penalty adjoint potential used by the compensated: range `[0,1]`, a
Gibbs-`L²` weak momentum gradient and the weak penalized equation. They follow from equation
(eq:finite-penalty-equation), whose inputs (the matched Cauchy evolutions and their continuous
representatives) come from item (item:cauchy-existence) and equation (eq:potential-selection). -/
private theorem compSrc_penalized {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hqa_min : IsLocalMin U q_a) (hqb_min : IsLocalMin U q_b)
    (hqab : q_a ≠ q_b) (hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b)
    (γ ε lam r_a r_b : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hra : 0 < r_a) (hrb : 0 < r_b)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (k : {k : ℝ // 0 < k}) :
    (∀ x, 0 ≤ GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x ∧
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x ≤ 1) ∧
    (∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1) G ∧
      MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε)) ∧
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε
      (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1)
      (fun x => k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) x -
        (k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x) *
          GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x) := by
  classical
  choose uA huA using fun k' : {r : ℝ // 0 < r} =>
    compSrc_cauchy_exists hd .adjoint U hU_lip hU_nonneg hU_confined γ ε hγ hε A B k'
  choose uF huF using fun k' : {r : ℝ // 0 < r} =>
    compSrc_cauchy_exists hd .forward U hU_lip hU_nonneg hU_confined γ ε hγ hε A B k'
  obtain ⟨ustarRep, _, _, _, _, _, hStarRep, _, hTimeStar, _, _, _, _, _, _, _, _, _, _, _,
      _, _, hSelP⟩ :=
    potential_selection hd U hU_lip hU_nonneg hU_confined q_a q_b hqa_min hqb_min hqab
      hminima γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball hA_well hB_well
      uA uF huA huF
  have hlim : ∀ x, Tendsto (fun t => ustarRep k t x) atTop
      (𝓝 (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1 x)) := by
    intro x
    rw [hSelP k x]
    exact (hTimeStar k x).2
  exact finite_penalty_equation hd U hU_lip hU_nonneg hU_confined q_a q_b hqa_min hqb_min
    hqab hminima γ ε lam r_a r_b hγ hε hra hrb A B hAB hA_ball hB_ball hA_well hB_well k
    (uA k) (ustarRep k) (huA k) (hStarRep k).1 (hStarRep k).2.1
    (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1) hlim

/-- The Gibbs measure is finite on compact sets (the density is continuous). Copied from the
private helper `kineticLocalChainRuleAbsorbGibbsFiniteOnCompacts` in
`GeometricKineticEK/Helper/Cauchy/CaEqKineticLocalChainRule/AbsorbSource.lean`
(same repository, Apache 2.0). -/
private theorem compSrc_gibbs_finiteOnCompacts {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) := by
  have hUcont : Continuous U := hLip.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
    WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp ((hham.neg).div_const ε)
  refine ⟨?_⟩
  intro K hK
  change (volume.withDensity
    (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x))) K < ⊤
  rw [withDensity_apply _ hK.measurableSet]
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  let C : ℝ := max C₀ 0
  let c : ℝ≥0∞ := ENNReal.ofReal C
  have hc : c ≠ ⊤ := ENNReal.ofReal_ne_top
  calc
    ∫⁻ x in K, ENNReal.ofReal (GKEK.gibbsDensity U ε x) ∂volume ≤
        ∫⁻ x in K, c ∂volume := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      apply ENNReal.ofReal_le_ofReal
      have habs : |GKEK.gibbsDensity U ε x| ≤ C₀ := by
        simpa [Real.norm_eq_abs] using hC₀ x hx
      have hval : GKEK.gibbsDensity U ε x ≤ C₀ := (abs_le.mp habs).2
      exact hval.trans (le_max_left _ _)
    _ = c * volume K := by simp [c]
    _ < ⊤ := ENNReal.mul_lt_top hc.lt_top hK.measure_lt_top

/-- The `i`th momentum partial of a `C¹` phase function is the full derivative in the `i`th
momentum direction. Copied from the private helper
`stationaryLocalGradient_phasePartial_eq_fullFDeriv` in
`GeometricKineticEK/Helper/Cauchy/CaLemPdeKineticEvolutionStationaryLocalGradient.lean`
(same repository, Apache 2.0). -/
private theorem compSrc_phasePartial_eq {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial f i x =
      fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hcoord : GKEK.phaseMomentumPartial f i x =
      (GKEK.gradP (fun z => f z.2) (0, x)) i := by
    change fderiv ℝ (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) =
      (gradient (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) x.p) i
    have hinner : inner ℝ (EuclideanSpace.single i 1)
        (gradient (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) x.p) =
        fderiv ℝ (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := by
      rw [real_inner_comm]
      exact inner_gradient_left
    calc
      fderiv ℝ (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) =
          inner ℝ (EuclideanSpace.single i 1)
            (gradient (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) x.p) := hinner.symm
      _ = (gradient (fun p : GKEK.Pos d => f (GKEK.Phase.mk x.q p)) x.p) i := by
        rw [EuclideanSpace.inner_single_left]
        simp
  calc
    GKEK.phaseMomentumPartial f i x =
        (GKEK.gradP (fun z => f z.2) (0, x)) i := hcoord
    _ = inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => f z.2) (0, x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
          have hsplit' := hsplit
          simp only [inner_zero_left, zero_add] at hsplit'
          exact hsplit'.symm

/-- The `i`th component of the momentum block of the gradient is the derivative in the `i`th
momentum direction. -/
private theorem compSrc_pgrad_coord {d : ℕ} (f : GKEK.Phase d → ℝ) (i : Fin d)
    (x : GKEK.Phase d) :
    (GKEK.Phase.p (gradient f x)) i =
      fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  calc
    (GKEK.Phase.p (gradient f x)) i =
        inner ℝ (EuclideanSpace.single i 1) (GKEK.Phase.p (gradient f x)) := by
          rw [EuclideanSpace.inner_single_left]
          simp
    _ = inner ℝ (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) (gradient f x) := by
          change _ = inner ℝ (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
            (gradient f x)
          rw [WithLp.prod_inner_apply]
          simp [GKEK.Phase.p]
    _ = fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
          rw [real_inner_comm]
          exact inner_gradient_left

/-- A continuous function is locally `L²` on the whole space. Copied from the private helper
`stationaryLocalGradient_continuousLocallyMemLp` in
`GeometricKineticEK/Helper/Cauchy/CaLemPdeKineticEvolutionStationaryLocalGradient.lean`
(same repository, Apache 2.0). -/
private theorem compSrc_locMemLp_of_continuous {d : ℕ}
    {β : Type*} [NormedAddCommGroup β] [NormedSpace ℝ β]
    (f : GKEK.Phase d → β) (hf : Continuous f) :
    GKEK.LocallyMemLpOn volume Set.univ f := by
  intro K hK hKsub
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hbound : ∀ᵐ x ∂(volume.restrict K), ‖f x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hC ⟨x, hx, rfl⟩
  exact MemLp.of_bound (hf.aestronglyMeasurable.restrict) C hbound

private theorem compSrc_continuous_pgrad {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) :
    Continuous (fun x => GKEK.Phase.p (gradient f x)) := by
  have hgradient : Continuous (gradient f) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ f)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hf.continuous_fderiv (by simp))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  exact hp.comp hgradient

private theorem compSrc_compactSupport_pgrad {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => GKEK.Phase.p (gradient f x)) := by
  have h1 : HasCompactSupport (fderiv ℝ f) := hf.fderiv ℝ
  have h2 := h1.comp_left (g := fun L : GKEK.Phase d →L[ℝ] ℝ =>
    GKEK.Phase.p ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm L)) (by
      simp [GKEK.Phase.p])
  exact h2

/-- A smooth compactly supported phase test has its momentum block of the gradient as weak
momentum gradient on the whole space (the argument of the private helper
`stationaryLocalGradient_smoothWeakGradient` in
`GeometricKineticEK/Helper/Cauchy/CaLemPdeKineticEvolutionStationaryLocalGradient.lean`,
same repository, Apache 2.0). -/
private theorem compSrc_smooth_weakGradient {d : ℕ} (f : GKEK.Phase d → ℝ)
    (hf : GKEK.IsPhaseTest f) :
    GKEK.HasWeakMomentumGradientOn Set.univ f (fun x => GKEK.Phase.p (gradient f x)) := by
  have hGc := compSrc_continuous_pgrad f hf.1
  refine ⟨isOpen_univ, hGc.aestronglyMeasurable, compSrc_locMemLp_of_continuous f
    hf.1.continuous, compSrc_locMemLp_of_continuous _ hGc, ?_⟩
  intro φ hφ _ i
  have hv : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hderivf : Continuous (fun x => fderiv ℝ f x v) :=
    (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hderivφ : Continuous (fun x => fderiv ℝ φ x v) :=
    (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfφ : Integrable (fun x => f x * φ x) volume :=
    (hf.1.continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  have hf'φ' : Integrable (fun x => fderiv ℝ f x v * φ x) volume :=
    (hderivf.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  have hfφ' : Integrable (fun x => f x * fderiv ℝ φ x v) volume :=
    (hf.1.continuous.mul hderivφ).integrable_of_hasCompactSupport
      ((hφ.2.fderiv_apply (𝕜 := ℝ) v).mul_left)
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := φ) (v := v) hf'φ' hfφ' hfφ
    (fun x _ => hf.1.differentiable (by simp) x)
    (fun x _ => hφ.1.differentiable (by norm_num) x)
  simp only [setIntegral_univ]
  have hLhs : (∫ x, f x * GKEK.phaseMomentumPartial φ i x ∂volume) =
      ∫ x, f x * fderiv ℝ φ x v ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [compSrc_phasePartial_eq φ hv i x]
  have hRhs : (∫ x, (GKEK.Phase.p (gradient f x)) i * φ x ∂volume) =
      ∫ x, fderiv ℝ f x v * φ x ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [compSrc_pgrad_coord f i x]
  rw [hLhs, hRhs]
  exact hparts

private theorem compSrc_pgrad_memLp {d : ℕ} (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (f : GKEK.Phase d → ℝ) (hf : GKEK.IsPhaseTest f) :
    MemLp (fun x => GKEK.Phase.p (gradient f x)) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  have : IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) :=
    compSrc_gibbs_finiteOnCompacts U ε hU_lip
  exact (compSrc_continuous_pgrad f hf.1).memLp_of_hasCompactSupport
    (compSrc_compactSupport_pgrad f hf.2)

private theorem compSrc_integrable_mul_locMemLp {d : ℕ} {w : GKEK.Phase d → ℝ}
    (hw : GKEK.LocallyMemLpOn volume Set.univ w) {g : GKEK.Phase d → ℝ}
    (hg : Continuous g) (hgc : HasCompactSupport g) :
    Integrable (fun x => w x * g x) volume := by
  have hK : IsCompact (tsupport g) := hgc
  have hfin : IsFiniteMeasure (volume.restrict (tsupport g)) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hwK : Integrable w (volume.restrict (tsupport g)) :=
    (hw _ hK (Set.subset_univ _)).integrable (by norm_num)
  obtain ⟨C, hC⟩ := hgc.exists_bound_of_continuous hg
  have hmul : Integrable (fun x => w x * g x) (volume.restrict (tsupport g)) :=
    hwK.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 hmul
  intro x hx
  exact subset_tsupport g (fun h => hx (by simp [h]))

private theorem compSrc_locMemLp_coord {d : ℕ} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.LocallyMemLpOn volume Set.univ G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume Set.univ (fun x => G x i) := by
  intro K hK hKU
  change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (G x)) 2 (volume.restrict K)
  exact (hG K hK hKU).continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)

/-- Differences of weak momentum gradients on the whole space (the whole-space case of the
linearity of the weak momentum gradient). -/
private theorem compSrc_weakGradient_sub {d : ℕ} {u v : GKEK.Phase d → ℝ}
    {G H : GKEK.Phase d → GKEK.Pos d}
    (hu : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hv : GKEK.HasWeakMomentumGradientOn Set.univ v H) :
    GKEK.HasWeakMomentumGradientOn Set.univ (fun x => u x - v x) (fun x => G x - H x) := by
  obtain ⟨_, hGm, huL, hGL, hu'⟩ := hu
  obtain ⟨_, hHm, hvL, hHL, hv'⟩ := hv
  refine ⟨isOpen_univ, hGm.sub hHm, ?_, ?_, ?_⟩
  · intro K hK hKU
    exact (huL K hK hKU).sub (hvL K hK hKU)
  · intro K hK hKU
    exact (hGL K hK hKU).sub (hHL K hK hKU)
  · intro φ hφ hφD i
    have hv1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
    let w : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
    have hpart : GKEK.phaseMomentumPartial φ i = fun x => fderiv ℝ φ x w := by
      funext x
      exact compSrc_phasePartial_eq φ hv1 i x
    have hpc : Continuous (GKEK.phaseMomentumPartial φ i) := by
      rw [hpart]
      exact (hv1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hpk : HasCompactSupport (GKEK.phaseMomentumPartial φ i) := by
      rw [hpart]
      exact hφ.2.fderiv_apply (𝕜 := ℝ) w
    have hI1 := compSrc_integrable_mul_locMemLp huL hpc hpk
    have hI2 := compSrc_integrable_mul_locMemLp hvL hpc hpk
    have hI3 := compSrc_integrable_mul_locMemLp (compSrc_locMemLp_coord hGL i)
      hφ.1.continuous hφ.2
    have hI4 := compSrc_integrable_mul_locMemLp (compSrc_locMemLp_coord hHL i)
      hφ.1.continuous hφ.2
    have e1 := hu' φ hφ hφD i
    have e2 := hv' φ hφ hφD i
    simp only [setIntegral_univ] at e1 e2 ⊢
    have h1 : (∫ x, (u x - v x) * GKEK.phaseMomentumPartial φ i x ∂volume) =
        (∫ x, u x * GKEK.phaseMomentumPartial φ i x ∂volume) -
          ∫ x, v x * GKEK.phaseMomentumPartial φ i x ∂volume := by
      rw [← integral_sub hI1 hI2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
    have h2 : (∫ x, (G x - H x) i * φ x ∂volume) =
        (∫ x, G x i * φ x ∂volume) - ∫ x, H x i * φ x ∂volume := by
      rw [← integral_sub hI3 hI4]
      exact integral_congr_ae
        (Filter.Eventually.of_forall fun x => by simp only [PiLp.sub_apply]; ring)
    rw [h1, h2, e1, e2]
    ring

/-- A locally integrable function times a measurable function supported in a compact set and
a.e. bounded there is integrable. The argument of the private helper
`kineticSoftStationary_integrableMul` in
`GeometricKineticEK/Helper/Capacity/CaLemKineticSoftStationaryUniqueness.lean` (same
repository, Apache 2.0). -/
private theorem compSrc_integrable_mul_bdd {d : ℕ} {w g : GKEK.Phase d → ℝ}
    (hw : LocallyIntegrableOn w (Set.univ : Set (GKEK.Phase d)) volume)
    (hg : Measurable g) {K : Set (GKEK.Phase d)} (hK : IsCompact K)
    (hsupp : Function.support g ⊆ K) {C : ℝ}
    (hC : ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ C) :
    Integrable (fun x => w x * g x) volume := by
  have hwK : Integrable w (volume.restrict K) :=
    hw.integrableOn_compact_subset (Set.subset_univ K) hK
  have hmul : Integrable (fun x => w x * g x) (volume.restrict K) :=
    hwK.mul_bdd hg.aestronglyMeasurable hC
  exact (integrableOn_iff_integrable_of_support_subset
    (fun x hx => hsupp (fun h => hx (by simp [h])))).1 hmul

/-- Differences of weak adjoint equations on the whole space (the argument of the private helper
`kineticSoftStationary_subtractEquation` in
`GeometricKineticEK/Helper/Capacity/CaLemKineticSoftStationaryUniqueness.lean`, same
repository, Apache 2.0, with the operator bounds of
`weightedTestsEquivalencePhaseOperatorData`). -/
private theorem compSrc_subtractEquation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (h₁ h₂ r₁ r₂ : GKEK.Phase d → ℝ)
    (heq₁ : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε h₁ r₁)
    (heq₂ : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε h₂ r₂) :
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε
      (fun x => h₁ x - h₂ x) (fun x => r₁ x - r₂ x) := by
  rcases heq₁ with ⟨hopen, h₁loc, r₁loc, heq₁⟩
  rcases heq₂ with ⟨_, h₂loc, r₂loc, heq₂⟩
  refine ⟨hopen, h₁loc.sub h₂loc, r₁loc.sub r₂loc, ?_⟩
  intro φ hφ hφsupp
  have hK : IsCompact (tsupport φ) := hφ.2
  obtain ⟨_, hOm, _, hOsupp, C, _, hOC⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε Set.univ
      isOpen_univ (hUlip.locallyLipschitzOn (s := GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))))
      .adjoint φ hφ hφsupp
  have hOC' : ∀ᵐ x ∂(volume.restrict (tsupport φ)),
      ‖-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x‖ ≤ C := by
    filter_upwards [hOC] with x hx using hx.2
  have hOsupp' : Function.support
      (fun x => -GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ⊆ tsupport φ :=
    (subset_tsupport _).trans hOsupp
  have h₁op := compSrc_integrable_mul_bdd h₁loc hOm hK hOsupp' hOC'
  have h₂op := compSrc_integrable_mul_bdd h₂loc hOm hK hOsupp' hOC'
  obtain ⟨Cφ, hCφ⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hφm : Measurable φ := hφ.1.continuous.measurable
  have hφsupp' : Function.support φ ⊆ tsupport φ := subset_tsupport φ
  have hφC : ∀ᵐ x ∂(volume.restrict (tsupport φ)), ‖φ x‖ ≤ Cφ :=
    Filter.Eventually.of_forall hCφ
  have h₁src := compSrc_integrable_mul_bdd r₁loc hφm hK hφsupp' hφC
  have h₂src := compSrc_integrable_mul_bdd r₂loc hφm hK hφsupp' hφC
  have e₁ : (∫ x, h₁ x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume) =
      ∫ x, r₁ x * φ x ∂volume := by
    simpa only [setIntegral_univ] using heq₁ φ hφ hφsupp
  have e₂ : (∫ x, h₂ x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume) =
      ∫ x, r₂ x * φ x ∂volume := by
    simpa only [setIntegral_univ] using heq₂ φ hφ hφsupp
  simp only [setIntegral_univ]
  calc
    ∫ x, (h₁ x - h₂ x) * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume =
        ∫ x, (h₁ x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) -
          h₂ x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x)) ∂volume :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)
    _ = (∫ x, h₁ x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume) -
          ∫ x, h₂ x * (-GKEK.phaseLebesgueAdjointFor .adjoint U γ ε φ x) ∂volume :=
      integral_sub h₁op h₂op
    _ = (∫ x, r₁ x * φ x ∂volume) - ∫ x, r₂ x * φ x ∂volume := by rw [e₁, e₂]
    _ = ∫ x, (r₁ x - r₂ x) * φ x ∂volume := by
      rw [← integral_sub h₁src h₂src]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by dsimp only; ring)

private theorem compSrc_weakEq_congr {d : ℕ} {U : GKEK.Pos d → ℝ} {γ ε : ℝ}
    {u r r' : GKEK.Phase d → ℝ}
    (h : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u r)
    (hrr : r =ᵐ[volume] r') :
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u r' := by
  obtain ⟨ho, hu, hr, h⟩ := h
  have hrr' : r =ᵐ[volume.restrict (Set.univ : Set (GKEK.Phase d))] r' := by
    rw [Measure.restrict_univ]
    exact hrr
  refine ⟨ho, hu, hr.congr hrr', fun φ hφ hsub => ?_⟩
  rw [h φ hφ hsub]
  exact integral_congr_ae (by filter_upwards [hrr'] with x hx using by rw [hx])

-- The target keeps the full source geometry (radii, balls, wells, `ε ≤ 1`) as hypotheses.
set_option linter.unusedVariables false in
/-- Equation (eq:compensated-source). With `e = h*_{k,ε} - f`, `κ = k 1_{A° ∪ B°} + 1_{ℋ ≥ R}`,
`F = ℒ*_ε f + 1_{ℋ ≥ R} e` and `φ_R = |ℒ*_ε f| + 1_{ℋ ≥ R}`, the error satisfies `|e| ≤ 1`, has a
Gibbs-`L²` weak momentum gradient, solves the compensated weak adjoint equation `(-ℒ*_ε + κ) e = F`,
and `|F| ≤ φ_R` Gibbs-almost everywhere.

Proof: the finite-penalty equation (equation (eq:finite-penalty-equation)) gives the weak equation,
`[0,1]` range and Gibbs-`L²` gradient of `h*`; the smooth lifting `f` solves `-ℒ*_ε f = -adjOp f`
weakly with a bounded compactly supported gradient. Subtract, and replace `k 1_{A° ∪ B°} f` by
`k 1_A` almost everywhere (the terminal indicator step in the proof of equation
(eq:compensated-source)). The envelope `|F| ≤ φ_R` holds everywhere since `|e| ≤ 1`. -/
theorem compensated_source_equation {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ ε lam r_a r_b R : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hεle : ε ≤ 1) (hra : 0 < r_a)
    (hrb : 0 < r_b)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hlamR : lam < R)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (hAball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hBball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (f : GKEK.Phase d → ℝ)
    (hf_lifting : GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 f)
    (hf_bounds : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (k : {k : ℝ // 1 ≤ k}) :
    let hstar : GKEK.Phase d → ℝ :=
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1
    let e : GKEK.Phase d → ℝ := fun x => hstar x - f x
    let κ : GKEK.Phase d → ℝ := fun x =>
      k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
    let F : GKEK.Phase d → ℝ := fun x =>
      GKEK.adjOp U γ ε (fun z => f z.2) (0, x) +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x * e x
    let φR : GKEK.Phase d → ℝ := fun x =>
      |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| +
        {x | R ≤ GKEK.ham U x}.indicator (fun _ => (1 : ℝ)) x
    (∀ x, |e x| ≤ 1) ∧
      ∃ Ge : GKEK.Phase d → GKEK.Pos d, GKEK.HasWeakMomentumGradientOn Set.univ e Ge ∧
        MemLp Ge (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
        GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε e
          (fun x => F x - κ x * e x) ∧
        (∀ᵐ x ∂GKEK.gibbs U ε, |F x| ≤ φR x) := by
  intro hstar e κ F φR
  have hd : 0 < d := compSrc_standing_pos hStanding
  have hmin : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b := fun q hq => by
    have := Set.ext_iff.1 hStanding.minima q
    simpa using this.1 hq
  have hqa_min : IsLocalMin U q_a := by
    have := Set.ext_iff.1 hStanding.minima q_a
    simpa using this.2 (Or.inl rfl)
  have hqb_min : IsLocalMin U q_b := by
    have := Set.ext_iff.1 hStanding.minima q_b
    simpa using this.2 (Or.inr rfl)
  let kpos : {k : ℝ // 0 < k} := ⟨k.1, lt_of_lt_of_le one_pos k.2⟩
  obtain ⟨hstar01, ⟨G, hG, hGL2⟩, hstarEq⟩ := compSrc_penalized hd U hU_lip hU_nonneg
    hU_confined q_a q_b hqa_min hqb_min hStanding.ne hmin γ ε lam r_a r_b hγ hε hra hrb A B
    hAB hAball hBball hA_well hB_well kpos
  have hfTest : GKEK.IsPhaseTest f := hf_lifting.1
  obtain ⟨_, _, hfEq⟩ := GKEK.Internal.Capacity.pde_lifting_smooth_stationary .adjoint U γ ε
    hγ hε hU_lip f hfTest
  have hsub := compSrc_subtractEquation U hU_lip γ ε hγ hε _ _ _ _ hstarEq hfEq
  have hind := (GKEK.Internal.Wells.compensated_source_terminal_indicator U hU_lip ε hε A B
    hAB f hf_lifting).1
  have hae : (fun x => F x - κ x * e x) =ᵐ[volume] (fun x =>
      (k.1 * Set.indicator A.1 (fun _ => (1 : ℝ)) x -
        (k.1 * Set.indicator (interior A.1 ∪ interior B.1) (fun _ => (1 : ℝ)) x) * hstar x) -
        -(if (GKEK.KineticOperatorDirection.adjoint = .forward) then
            GKEK.generator U γ ε (fun z => f z.2) (0, x)
          else GKEK.adjOp U γ ε (fun z => f z.2) (0, x))) := by
    filter_upwards [hind] with x hx
    simp only [F, κ, e]
    simp only [reduceCtorEq, ite_false]
    linear_combination k.1 * hx
  have hweak := compSrc_weakEq_congr hsub (by filter_upwards [hae] with x hx using hx.symm)
  have hstar01' : ∀ x, 0 ≤ hstar x ∧ hstar x ≤ 1 := hstar01
  have hbound : ∀ x, |e x| ≤ 1 := fun x => by
    have h1 := hstar01' x
    have h2 := hf_bounds x
    exact abs_le.2 ⟨by change -1 ≤ hstar x - f x; linarith,
      by change hstar x - f x ≤ 1; linarith⟩
  refine ⟨hbound, fun x => G x - GKEK.Phase.p (gradient f x),
    compSrc_weakGradient_sub hG (compSrc_smooth_weakGradient f hfTest),
    hGL2.sub (compSrc_pgrad_memLp U hU_lip ε f hfTest), hweak, ?_⟩
  refine Filter.Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ {x | R ≤ GKEK.ham U x}
  · simp only [F, φR, Set.indicator_of_mem hx, one_mul]
    calc |GKEK.adjOp U γ ε (fun z => f z.2) (0, x) + e x|
        ≤ |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| + |e x| := abs_add_le _ _
      _ ≤ |GKEK.adjOp U γ ε (fun z => f z.2) (0, x)| + 1 := by linarith [hbound x]
  · simp [F, φR, Set.indicator_of_notMem hx]

end GKEK.Internal.Wells
