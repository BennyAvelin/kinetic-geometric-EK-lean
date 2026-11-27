/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import GeometricKineticEK.Helper.Cauchy.LcEqIbp
import GeometricKineticEK.Helper.Wells.ItemCauchyComparisonOrderedAbsorption
import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceGlobalEvolution
import GeometricKineticEK.Helper.Wells.ItemCauchyExistenceTimeTranslation
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-! # Monotonicity and limits for the kinetic soft penalty -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Distributions

namespace GKEK.Internal.Capacity

private theorem kineticSoftTimeMonotonicity_testAtInitialZero
    {d : ℕ} {T : ℝ} {ψ : ℝ × GKEK.Phase d → ℝ}
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
    (x : GKEK.Phase d) : ψ (0, x) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hz
  have hz0 : (0 : ℝ) ∈ Ioo 0 T := by
    simpa using (hψD hz).1
  exact (lt_irrefl 0) (Set.mem_Ioo.mp hz0).1

private theorem kineticSoftTimeMonotonicity_solutionSubsolution
    {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (v : ℝ → GKEK.Phase d → ℝ)
    (hv : GKEK.IsKineticCauchySolution direction U γ ε T f g κ v) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T f g κ v := by
  refine ⟨?_, ?_⟩
  · exact ⟨hv.data.1, hv.data.2, hv.bounded, hv.graph,
      ⟨hv.slice_L2, hv.cont_L2⟩, hv.initial⟩
  · intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hv.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [kineticSoftTimeMonotonicity_testAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact le_of_eq hweak

private theorem kineticSoftTimeMonotonicity_solutionSupersolution
    {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (v : ℝ → GKEK.Phase d → ℝ)
    (hv : GKEK.IsKineticCauchySolution direction U γ ε T f g κ v) :
    GKEK.IsKineticCauchySupersolution direction U γ ε T f g κ v := by
  refine ⟨?_, ?_⟩
  · exact ⟨hv.data.1, hv.data.2, hv.bounded, hv.graph,
      ⟨hv.slice_L2, hv.cont_L2⟩, hv.initial⟩
  · intro ψ hψ hψD hψnonneg
    have hterminal : Disjoint (tsupport ψ)
        ({T} ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
      apply Set.disjoint_left.mpr
      intro z hzSupport hzTerminal
      have hzT : z.1 = T := by simpa using hzTerminal.1
      have hztop : z.1 < T := (Set.mem_Ioo.mp (hψD hzSupport).1).2
      rw [hzT] at hztop
      exact (lt_irrefl T) hztop
    have hweak := hv.weak ψ ⟨hψ, hterminal⟩
    have hinitial : (∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards with x
      rw [kineticSoftTimeMonotonicity_testAtInitialZero hψD x]
      simp
    rw [hinitial, add_zero] at hweak
    exact ge_of_eq hweak

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeMonotonicity_zeroWeakGradient
    {d : ℕ} (T : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (fun _ : ℝ × GKEK.Phase d => 0) (fun _ => 0) := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hD : IsOpen D := by
    dsimp [D]
    exact isOpen_Ioo.prod isOpen_univ
  refine ⟨hD, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro K hK hKD
    haveI instKineticSoftTimeMonotonicityZeroFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const 0
  · intro K hK hKD
    haveI instKineticSoftTimeMonotonicityZeroFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const 0
  · intro φ hφ hφD i
    simp

private theorem kineticSoftTimeMonotonicity_zeroSubsolution
    {d : ℕ} (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hT : 0 < T)
    (κ : GKEK.Phase d → ℝ)
    (hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ)
    (hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    GKEK.IsKineticCauchySubsolution direction U γ ε T
      (fun _ => 0) (fun _ => 0) κ (fun _ _ => 0) := by
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => 0) (fun _ => 0) κ := by
    refine ⟨MemLp.zero', MemLp.zero', hκBound, hκNonneg⟩
  have hadm : GKEK.KineticCauchyComparisonAdmissible U ε T
      (fun _ => 0) (fun _ => 0) κ (fun _ _ => 0) := by
    refine ⟨hT, hdata, ?_, ?_, ?_, ?_⟩
    · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact MemLp.zero'
    · refine ⟨fun _ => 0, ?_, ?_, ?_⟩
      · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) 2
          ((volume.restrict (Ioo 0 T)).prod μ)
        exact MemLp.zero'
      · change MemLp (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) 2
          ((volume.restrict (Ioo 0 T)).prod μ)
        exact MemLp.zero'
      · change GKEK.HasWeakMomentumGradientSpacetimeOn
          (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
          (fun _ : ℝ × GKEK.Phase d => 0) (fun _ => 0)
        exact kineticSoftTimeMonotonicity_zeroWeakGradient T
    · refine ⟨?_, ?_⟩
      · intro t ht
        change MemLp (fun _ : GKEK.Phase d => (0 : ℝ)) 2 μ
        exact MemLp.zero'
      · intro t ht
        have heq : (fun t : ℝ => ∫ x, ((0 : ℝ) - 0) ^ 2 ∂μ) = fun _ => 0 := by
          funext r
          simp
        rw [heq]
        exact tendsto_const_nhds
    · change (fun _ : GKEK.Phase d => (0 : ℝ)) =ᵐ[μ] fun _ => 0
      filter_upwards [] with x
      rfl
  refine ⟨hadm, ?_⟩
  intro ψ hψ hψD hψnonneg
  simp

/-- The time monotonicity step in the proof of Lemma (ca:lem:kinetic-soft). Each finite-strip
penalty solution is both a comparison subsolution and supersolution; the positive-time
representative and limit conclusions are proved in the main theorem of the lemma. -/
theorem kineticSoftPenaltySolutionComparisonClasses
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hUnonneg : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hUnonneg hUconf γ ε A B hAB k u uStar) :
    ∀ (T : ℝ), 0 < T →
      (GKEK.IsKineticCauchySubsolution .forward U γ ε T (fun _ => 0)
        (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u ∧
       GKEK.IsKineticCauchySupersolution .forward U γ ε T (fun _ => 0)
        (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) u) ∧
      (GKEK.IsKineticCauchySubsolution .adjoint U γ ε T (fun _ => 0)
        (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) uStar ∧
       GKEK.IsKineticCauchySupersolution .adjoint U γ ε T (fun _ => 0)
        (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
        (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x) uStar) := by
  intro T hT
  rcases hpen.2.2 T hT with ⟨hu, huStar⟩
  exact ⟨⟨kineticSoftTimeMonotonicity_solutionSubsolution .forward U γ ε T _ _ _ u hu,
      kineticSoftTimeMonotonicity_solutionSupersolution .forward U γ ε T _ _ _ u hu⟩,
    ⟨kineticSoftTimeMonotonicity_solutionSubsolution .adjoint U γ ε T _ _ _ uStar huStar,
      kineticSoftTimeMonotonicity_solutionSupersolution .adjoint U γ ε T _ _ _ uStar huStar⟩⟩

/-- The time monotonicity step in the proof of Lemma (ca:lem:kinetic-soft). Comparison with the zero
evolution gives nonnegativity of each penalty solution on positive-time Gibbs slices. -/
theorem kineticSoftPenaltyNonnegativeSlicesAe
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k u uStar) :
    ∀ t, 0 < t →
      ((fun _ : GKEK.Phase d => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] u t) ∧
      ((fun _ : GKEK.Phase d => (0 : ℝ)) ≤ᵐ[GKEK.gibbs U ε] uStar t) := by
  intro t ht
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  rcases hpen.2.2 T hT with ⟨hu, huStar⟩
  let κ : GKEK.Phase d → ℝ := fun x =>
    k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  let g : ℝ × GKEK.Phase d → ℝ := fun z =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2
  rcases hu.data.2 with ⟨_, _, hκBound, hκNonneg⟩
  have hzeroSubForward := kineticSoftTimeMonotonicity_zeroSubsolution
    .forward U γ ε T hT κ hκBound hκNonneg
  have hzeroSubAdjoint := kineticSoftTimeMonotonicity_zeroSubsolution
    .adjoint U γ ε T hT κ hκBound hκNonneg
  have huSuper := kineticSoftTimeMonotonicity_solutionSupersolution
    .forward U γ ε T (fun _ => 0) g κ u hu
  have huStarSuper := kineticSoftTimeMonotonicity_solutionSupersolution
    .adjoint U γ ε T (fun _ => 0) g κ uStar huStar
  have hsource : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z ≤ g z := by
    filter_upwards [] with z
    dsimp [g]
    by_cases hz : z.2 ∈ A.1
    · rw [Set.indicator_of_mem hz]
      exact mul_nonneg k.2.le (by norm_num)
    · rw [Set.indicator_of_notMem hz]
      simp only [mul_zero, le_refl]
  have hf : ∀ᵐ x ∂GKEK.gibbs U ε,
      (fun _ : GKEK.Phase d => (0 : ℝ)) x ≤ (fun _ => 0) x := by
    filter_upwards [] with x
    rfl
  let hcomp := (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hUlip).2.2.2.1
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, C, hc, hC, hconf⟩
  have hforward := hcomp T hT hU0 hConf .forward κ (fun _ => 0) (fun _ => 0)
    (fun _ => 0) g (fun _ _ => 0) u hzeroSubForward huSuper hf hsource
  have hadjoint := hcomp T hT hU0 hConf .adjoint κ (fun _ => 0) (fun _ => 0)
    (fun _ => 0) g (fun _ _ => 0) uStar hzeroSubAdjoint huStarSuper hf hsource
  have htT : t ∈ Icc 0 T := by
    refine ⟨le_of_lt ht, ?_⟩
    dsimp [T]
    linarith
  exact ⟨hforward t htT, hadjoint t htT⟩

set_option linter.style.haveILetI false in
/-- The time monotonicity step in the proof of Lemma (ca:lem:kinetic-soft). The closed-terminal
forcing is bounded by the interior absorption almost everywhere on every finite positive-time strip.
-/
theorem kineticSoftPenaltySourceLeAbsorption
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (_hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r}) :
    ∀ (T : ℝ), 0 < T →
      ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
        k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 ≤
          k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2 := by
  intro T hT
  let hterm := kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf
    γ ε hγ hε A.1 B.1 A.2 B.2
  have hA : A.1.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[GKEK.gibbs U ε]
      (interior A.1).indicator (fun _ => (1 : ℝ)) := hterm.2.2.2.2.2.2.1
  have hpoint : ∀ᵐ x ∂GKEK.gibbs U ε,
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) x ≤
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x := by
    filter_upwards [hA] with x hx
    rw [hx]
    by_cases hAx : x ∈ interior A.1
    · have hUnion : x ∈ interior A.1 ∪ interior B.1 := Or.inl hAx
      rw [Set.indicator_of_mem hAx, Set.indicator_of_mem hUnion]
    · rw [Set.indicator_of_notMem hAx]
      have hnonneg : 0 ≤ (interior A.1 ∪ interior B.1).indicator
          (fun _ => (1 : ℝ)) x := by
        by_cases hUnion : x ∈ interior A.1 ∪ interior B.1
        · rw [Set.indicator_of_mem hUnion]
          norm_num
        · rw [Set.indicator_of_notMem hUnion]
      simpa only [mul_zero] using mul_nonneg k.2.le hnonneg
  have hAmeas : MeasurableSet A.1 := by
    rcases A.2 with ⟨Ω, _, hAclose⟩
    rw [hAclose]
    exact isClosed_closure.measurableSet
  have hInteriorMeas : MeasurableSet (interior A.1 ∪ interior B.1) :=
    isOpen_interior.measurableSet.union isOpen_interior.measurableSet
  have hg : Measurable (fun z : ℝ × GKEK.Phase d =>
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2) := by
    exact (measurable_const.mul (measurable_const.indicator hAmeas)).comp measurable_snd
  have hκ : Measurable (fun z : ℝ × GKEK.Phase d =>
      k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2) := by
    exact (measurable_const.mul (measurable_const.indicator hInteriorMeas)).comp measurable_snd
  have hleMeas : MeasurableSet {z : ℝ × GKEK.Phase d |
      k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2 ≤
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) z.2} :=
    measurableSet_le hg hκ
  haveI instKineticSoftTimeMonotonicityGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    dsimp [GKEK.gibbs]
    infer_instance
  apply (Measure.ae_prod_iff_ae_ae hleMeas).2
  filter_upwards [] with t
  filter_upwards [hpoint] with x hx
  exact hx

/-- The strip-gluing construction follows the `splitLiftingWave` proof in
`CaLemKineticWeakCapacitySplitLiftingSource.lean`; adapted here to the penalty. -/
private theorem splitLiftingMeasurableOnUniv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (hf : Measurable f) : GKEK.MeasurableOnDomain Set.univ f := by
  change Measurable (fun x : {x // x ∈ (Set.univ : Set α)} => f x.1)
  exact hf.comp measurable_subtype_coe

private instance splitLiftingGibbsSFinite {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) : SFinite (GKEK.gibbs U ε) := by
  rw [GKEK.gibbs]
  infer_instance

private theorem splitLiftingVolumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    volume ≪ GKEK.gibbs U ε := by
  have hρ : AEMeasurable
      (fun x : GKEK.Phase d => ENNReal.ofReal
        (Real.exp (-GKEK.ham U x / ε))) volume := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hU.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    exact (ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (hham.neg.div_const ε))).measurable.aemeasurable
  have hρpos : ∀ᵐ x ∂volume,
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≠ 0 := by
    filter_upwards with x
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact Real.exp_pos _
  have h := MeasureTheory.withDensity_absolutelyContinuous' hρ hρpos
  simpa [GKEK.gibbs] using h

private theorem splitLiftingProductAE {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    (F : α × β → ℝ) (v : α → β → ℝ)
    (hF : Measurable F)
    (hv : AEStronglyMeasurable (Function.uncurry v) (μ.prod ν))
    (hSlice : ∀ᵐ a ∂μ, F ∘ (fun b => (a, b)) =ᵐ[ν] v a) :
    Function.uncurry (fun a b => F (a, b)) =ᵐ[μ.prod ν]
      Function.uncurry v := by
  let vM := AEStronglyMeasurable.mk (Function.uncurry v) hv
  have hvM : Measurable vM := hv.measurable_mk
  have hvAE : Function.uncurry v =ᵐ[μ.prod ν] vM := hv.ae_eq_mk
  have hvSection := MeasureTheory.Measure.ae_ae_eq_curry_of_prod hvAE
  have hsections : ∀ᵐ a ∂μ,
      F ∘ (fun b => (a, b)) =ᵐ[ν] (fun b => vM (a, b)) := by
    filter_upwards [hSlice, hvSection] with a hFa hVa
    change v a =ᵐ[ν] (fun b => vM (a, b)) at hVa
    exact hFa.trans hVa
  have hEqMeas : MeasurableSet {z : α × β | F z = vM z} :=
    measurableSet_eq_fun hF hvM
  have hEq := (MeasureTheory.Measure.ae_prod_iff_ae_ae hEqMeas).2 hsections
  filter_upwards [hEq, hvAE] with z hFz hvz
  exact hFz.trans hvz.symm

private theorem splitLiftingVolumeProdRestrict {d : ℕ} (I : Set ℝ) :
    (volume.restrict I).prod (volume : Measure (GKEK.Phase d)) =
      (volume : Measure (ℝ × GKEK.Phase d)).restrict
        (I ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (GKEK.Phase d))) I Set.univ
  simpa only [Measure.restrict_univ, ← Measure.volume_eq_prod ℝ
    (GKEK.Phase d)] using h

private theorem splitLiftingWeakGradientCongr {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d))
    (u v : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hEq : u =ᵐ[volume.restrict D] v)
    (hV : GKEK.HasWeakMomentumGradientSpacetimeOn D v G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D u G := by
  rcases hV with ⟨hDopen, hGmeas, hVloc, hGloc, hIBP⟩
  refine ⟨hDopen, hGmeas, ?_, hGloc, ?_⟩
  · intro K hK hKD
    have hle : volume.restrict K ≤ volume.restrict D :=
      Measure.restrict_mono_set volume hKD
    have hEqK := (Measure.absolutelyContinuous_of_le hle).ae_eq hEq
    exact (memLp_congr_ae hEqK).mpr (hVloc K hK hKD)
  · intro φ hφ hφD i
    have hcongr :
        ∫ z in D, u z * GKEK.spacetimeMomentumPartial φ i z ∂volume =
          ∫ z in D, v z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      apply integral_congr_ae
      filter_upwards [hEq] with z hz
      rw [hz]
    rw [hcongr]
    exact hIBP φ hφ hφD i

private theorem splitLiftingWave {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (k C : ℝ) (hk : 0 < k)
    (g₀ b : GKEK.Phase d → ℝ)
    (hg₀ : Measurable g₀) (hg₀_bound : ∀ x, 0 ≤ g₀ x ∧ g₀ x ≤ C)
    (hb : Measurable b) (hb_bound : ∀ x, 0 ≤ b x ∧ b x ≤ 1) :
    ∃ w : ℝ → GKEK.Phase d → ℝ,
      (∀ T, 0 < T → GKEK.IsKineticCauchySolution direction U γ ε T
        (fun _ => 0) (fun z => g₀ z.2) (fun x => k * b x) w) ∧
      ContinuousOn (Function.uncurry w)
        (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
      GKEK.Internal.Wells.kineticCauchySolution direction U hLip hU0 hConf
        γ hγ ε hε (fun _ => 0) (fun z => g₀ z.2) (fun x => k * b x) w := by
  classical
  have hdpos : 0 < d := by omega
  let g : ℝ × GKEK.Phase d → ℝ := fun z => g₀ z.2
  let κ : GKEK.Phase d → ℝ := fun x => k * b x
  have hg : Measurable g := hg₀.comp measurable_snd
  have hκ : Measurable κ := measurable_const.mul hb
  have hfBound : GKEK.EssentiallyBoundedOn volume Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) := by
    unfold GKEK.EssentiallyBoundedOn
    exact memLp_top_const 0
  have hgBound : GKEK.EssentiallyBoundedOn volume
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    have hCnonneg : 0 ≤ C := le_trans (hg₀_bound 0).1 (hg₀_bound 0).2
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self) C
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)]
      with z hz
    rw [Real.norm_eq_abs]
    rw [abs_of_nonneg (hg₀_bound z.2).1]
    exact (hg₀_bound z.2).2
  have hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    unfold GKEK.EssentiallyBoundedOn
    apply memLp_top_of_bound
      (hκ.aestronglyMeasurable.mono_measure Measure.restrict_le_self) k
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have hx := hb_bound x
    rw [abs_of_nonneg (mul_nonneg hk.le hx.1)]
    exact mul_le_of_le_one_right hk.le hx.2
  have hκNonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := by
    filter_upwards with x
    exact mul_nonneg hk.le (hb_bound x).1
  have hfMeas : GKEK.MeasurableOnDomain Set.univ
      (fun _ : GKEK.Phase d => (0 : ℝ)) :=
    splitLiftingMeasurableOnUniv _ measurable_const
  have hgMeas : GKEK.MeasurableOnDomain
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) g := by
    change Measurable (fun z : {z // z ∈
      Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))} => g₀ z.1.2)
    exact hg₀.comp (measurable_snd.comp measurable_subtype_coe)
  have hκMeas : GKEK.MeasurableOnDomain Set.univ κ :=
    splitLiftingMeasurableOnUniv κ hκ
  have hglobal := GKEK.Internal.Wells.cauchy_global_evolution hdpos direction
    U hLip hU0 hConf γ ε hγ hε (fun _ => 0) g κ hfMeas hgMeas hκMeas
    hfBound hgBound hκBound hκNonneg
  rcases hglobal with ⟨u, huGlobal, _hglobalUnique⟩
  rcases huGlobal with ⟨_, _, _, _, _, _, _, huEveryT⟩
  let hEvolution := GKEK.Internal.Cauchy.pdeKineticEvolution
    hd U γ ε hγ hε hLip
  have hFinite : ∀ n : ℕ, ∃ v : ℝ → GKEK.Phase d → ℝ,
      ∃ vCont : ℝ × GKEK.Phase d → ℝ,
        GKEK.IsKineticCauchySolution direction U γ ε ((n : ℝ) + 1)
          (fun _ => 0) g κ v ∧
        (∀ v', GKEK.IsKineticCauchySolution direction U γ ε ((n : ℝ) + 1)
          (fun _ => 0) g κ v' → ∀ t, t ∈ Set.Icc 0 ((n : ℝ) + 1) →
            v t =ᵐ[GKEK.gibbs U ε] v' t) ∧
        ContinuousOn vCont
          (Set.Ioc 0 ((n : ℝ) + 1) ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        ∀ t, 0 < t → t ≤ (n : ℝ) + 1 →
          (fun x => vCont (t, x)) =ᵐ[volume] v t := by
    intro n
    let T : ℝ := (n : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => 0) g κ := by
      refine ⟨hfBound, ?_, hκBound, hκNonneg⟩
      unfold GKEK.EssentiallyBoundedOn at hgBound ⊢
      apply hgBound.mono_measure
      apply Measure.restrict_mono_set volume
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht.1, hx⟩
    rcases hEvolution.2.2.1 T hT hU0 hConf (fun _ => 0) g κ hdata
        direction with ⟨v, hv, huniq, _, _, _, hrep⟩
    rcases hrep with ⟨vCont, hvCont, hvContAE, _⟩
    exact ⟨v, vCont, hv, huniq, hvCont, hvContAE⟩
  choose strip stripCont hstrip hstripUniq hstripCont hstripAE using hFinite
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    splitLiftingVolumeAbsolutelyContinuousGibbs U ε hLip
  have hGibbsVol : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hRepAE : ∀ (n : ℕ) (t : ℝ), 0 < t → t ≤ (n : ℝ) + 1 →
      (fun x => stripCont n (t, x)) =ᵐ[volume] u t := by
    intro n t ht htn
    have huT := huEveryT ((n : ℝ) + 1) (by positivity)
    have hstripU : strip n t =ᵐ[GKEK.gibbs U ε] u t := by
      exact hstripUniq n u huT t ⟨le_of_lt ht, by linarith⟩
    have hstripUvol : strip n t =ᵐ[volume] u t := hVolGibbs.ae_eq hstripU
    have hrepvol := hstripAE n t ht htn
    exact hrepvol.trans hstripUvol
  have hSliceCont (n : ℕ) (t : ℝ) (ht : 0 < t)
      (htn : t ≤ (n : ℝ) + 1) :
      Continuous (fun x => stripCont n (t, x)) := by
    have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x))
        (Set.univ : Set (GKEK.Phase d)) := by fun_prop
    have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
        (Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ) := by
      intro x hx
      exact ⟨⟨ht, htn⟩, Set.mem_univ _⟩
    apply continuousOn_univ.mp
    simpa only [Function.comp_def] using (hstripCont n).comp hmap hmaps
  have hRepCompat (n m : ℕ) (t : ℝ) (ht : 0 < t)
      (hnt : t ≤ (n : ℝ) + 1) (hmt : t ≤ (m : ℝ) + 1) :
      ∀ x, stripCont n (t, x) = stripCont m (t, x) := by
    intro x
    have hae : (fun y => stripCont n (t, y)) =ᵐ[volume]
        (fun y => stripCont m (t, y)) :=
      (hRepAE n t ht hnt).trans (hRepAE m t ht hmt).symm
    exact congrFun (Measure.eq_of_ae_eq hae
      (hSliceCont n t ht hnt) (hSliceCont m t ht hmt)) x
  let stripDomain (n : ℕ) : Set (ℝ × GKEK.Phase d) :=
    Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ
  let rep (n : ℕ) : ℝ × GKEK.Phase d → ℝ := fun z =>
    if z.1 = 0 then 0 else (stripDomain n).piecewise (stripCont n) 0 z
  have hrepMeas : ∀ n, Measurable (rep n) := by
    intro n
    have hstripCont' : ContinuousOn (stripCont n) (stripDomain n) := by
      simpa [stripDomain] using hstripCont n
    have hpositive : Measurable ((stripDomain n).piecewise (stripCont n) 0) :=
      hstripCont'.measurable_piecewise continuousOn_const
        (measurableSet_Ioc.prod MeasurableSet.univ)
    have hzset : MeasurableSet {z : ℝ × GKEK.Phase d | z.1 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage measurable_fst
    exact Measurable.ite hzset (measurable_const) hpositive
  let pickTime : (ℝ × GKEK.Phase d) → ℕ := fun z => Nat.ceil (max z.1 0)
  have hpickMeas : Measurable pickTime :=
    Nat.ceil_mono.measurable.comp (measurable_fst.max measurable_const)
  have hpredMeas (n : ℕ) : MeasurableSet {z : ℝ × GKEK.Phase d |
      n = pickTime z} := by
    convert (measurableSet_singleton n).preimage hpickMeas using 1
    ext z
    simp [eq_comm]
  let cover (z : ℝ × GKEK.Phase d) : ∃ n, n = pickTime z :=
    ⟨pickTime z, rfl⟩
  let globalSpacetime : ℝ × GKEK.Phase d → ℝ :=
    fun z => rep (Nat.find (cover z)) z
  have hglobalMeas : Measurable globalSpacetime := by
    simpa [globalSpacetime] using Measurable.find hrepMeas hpredMeas cover
  let w : ℝ → GKEK.Phase d → ℝ := fun t x => globalSpacetime (t, x)
  have hfindIndex (z : ℝ × GKEK.Phase d) :
      Nat.find (cover z) = pickTime z := Nat.find_spec (cover z)
  have hwZero : w 0 = fun _ => 0 := by
    funext x
    have hi : Nat.find (cover (0, x)) = 0 := by
      calc
        Nat.find (cover (0, x)) = pickTime (0, x) := hfindIndex (0, x)
        _ = 0 := by simp [pickTime]
    change rep (Nat.find (cover (0, x))) (0, x) = 0
    rw [hi]
    simp [rep]
  have hwPositiveRep (t : ℝ) (ht : 0 < t) :
      w t = fun x => stripCont (Nat.ceil t) (t, x) := by
    funext x
    let n : ℕ := Nat.ceil t
    have hmax : max t 0 = t := max_eq_left ht.le
    have hi : Nat.find (cover (t, x)) = n := by
      simpa [cover, pickTime, n, hmax] using hfindIndex (t, x)
    have hnpos : 1 ≤ n := (Nat.one_le_ceil_iff).2 ht
    have htn : t ≤ (n : ℝ) := by
      dsimp [n]
      exact Nat.le_ceil t
    have hdom : (t, x) ∈ stripDomain n := by
      change t ∈ Set.Ioc 0 ((n : ℝ) + 1) ∧ x ∈ Set.univ
      exact ⟨⟨ht, by linarith⟩, Set.mem_univ _⟩
    change rep (Nat.find (cover (t, x))) (t, x) = stripCont n (t, x)
    rw [hi]
    simp [rep, hdom, ht.ne']
  have hwToFixedRep (N : ℕ) (t : ℝ) (ht : 0 < t)
      (htN : t ≤ (N : ℝ) + 1) :
      ∀ x, w t x = stripCont N (t, x) := by
    intro x
    have hrep := hwPositiveRep t ht
    have hceilBound : t ≤ (Nat.ceil t : ℝ) + 1 := by
      have := Nat.le_ceil t
      linarith
    exact hrep ▸ hRepCompat (Nat.ceil t) N t ht hceilBound htN x
  have hwContinuous : ContinuousOn (Function.uncurry w)
      (Set.Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro z hz
    have ht : 0 < z.1 := hz.1
    let n : ℕ := Nat.ceil z.1
    have hn : z.1 < (n : ℝ) + 1 := by
      dsimp [n]
      linarith [Nat.le_ceil z.1]
    have hT : 0 < (n : ℝ) + 1 := by positivity
    have hnear : Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ ∈ 𝓝 z := by
      have hz' : z ∈ Set.Ioo 0 ((n : ℝ) + 1) ×ˢ Set.univ := by
        exact ⟨⟨ht, hn⟩, Set.mem_univ _⟩
      exact (isOpen_Ioo.prod isOpen_univ).mem_nhds hz'
    have heq : Function.uncurry w =ᶠ[𝓝 z]
        fun z' => stripCont n z' := by
      filter_upwards [hnear] with z' hz'
      have hzpos : 0 < z'.1 := hz'.1.1
      have hzbound : z'.1 ≤ (n : ℝ) + 1 := hz'.1.2.le
      have hfix := hwToFixedRep n z'.1 hzpos hzbound z'.2
      simpa [Function.uncurry, n] using hfix
    have hnbhd : Set.Ioc 0 ((n : ℝ) + 1) ×ˢ Set.univ ∈ 𝓝 z :=
      Filter.mem_of_superset hnear (by
        rintro z' ⟨⟨hz₁, hz₂⟩, hz'⟩
        exact ⟨⟨hz₁, hz₂.le⟩, hz'⟩)
    have hcont : ContinuousAt (fun z' => stripCont n z') z :=
      (hstripCont n).continuousAt hnbhd
    exact (hcont.congr heq.symm).continuousWithinAt
  have hwSolution : ∀ T, 0 < T →
      GKEK.IsKineticCauchySolution direction U γ ε T
        (fun _ => 0) g κ w := by
    intro T hT
    have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => 0) g κ := by
      refine ⟨hfBound, ?_, hκBound, hκNonneg⟩
      unfold GKEK.EssentiallyBoundedOn at hgBound ⊢
      apply hgBound.mono_measure
      apply Measure.restrict_mono_set volume
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      exact ⟨ht.1, hx⟩
    rcases hEvolution.2.2.1 T hT hU0 hConf (fun _ => 0) g κ hdata
        direction with ⟨v, hv, huniq, hpointBound, henergy, hL2, hrep⟩
    rcases hrep with ⟨vCont, hvCont, hvContAE, _⟩
    let Dcc : Set (ℝ × GKEK.Phase d) :=
      Set.Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
    let Dopen : Set (ℝ × GKEK.Phase d) :=
      Set.Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))
    have hAEGibbs : ∀ t, t ∈ Set.Icc 0 T →
        w t =ᵐ[GKEK.gibbs U ε] v t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        rw [hwZero]
        simpa using hv.initial.symm
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hN : t ≤ (Nat.ceil t : ℝ) + 1 := by
          linarith [Nat.le_ceil t]
        have hRepGibbs : (fun x => stripCont (Nat.ceil t) (t, x)) =ᵐ[
            GKEK.gibbs U ε] u t :=
          hGibbsVol.ae_eq (hRepAE (Nat.ceil t) t htpos hN)
        have hWGlobal : w t =ᵐ[GKEK.gibbs U ε] u t := by
          rw [hwPositiveRep t htpos]
          exact hRepGibbs
        have hGlobalV : u t =ᵐ[GKEK.gibbs U ε] v t := by
          exact (huniq u (huEveryT T hT) t ht).symm
        exact hWGlobal.trans hGlobalV
    have hAEVolume : ∀ t, t ∈ Set.Icc 0 T →
        w t =ᵐ[volume] v t := by
      intro t ht
      by_cases ht0 : t = 0
      · subst t
        have hzero : w 0 =ᵐ[GKEK.gibbs U ε] v 0 := hAEGibbs 0 ht
        exact hVolGibbs.ae_eq hzero
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have hN : t ≤ (Nat.ceil t : ℝ) + 1 := by
          linarith [Nat.le_ceil t]
        have hWGlobal : w t =ᵐ[volume] u t := by
          rw [hwPositiveRep t htpos]
          exact hRepAE (Nat.ceil t) t htpos hN
        have hGlobalV : u t =ᵐ[volume] v t :=
          hVolGibbs.ae_eq (huniq u (huEveryT T hT) t ht).symm
        exact hWGlobal.trans hGlobalV
    have hVsmClosed : AEStronglyMeasurable (Function.uncurry v)
        ((volume.restrict (Set.Icc 0 T)).prod
          (volume : Measure (GKEK.Phase d))) := by
      rw [splitLiftingVolumeProdRestrict (d := d) (Set.Icc 0 T)]
      exact hv.bounded.aestronglyMeasurable
    have hSliceVolClosed : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        (fun x => w t x) =ᵐ[volume] v t := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hAEVolume t ht
    have hEqProductClosed := splitLiftingProductAE globalSpacetime
      (fun t x => v t x) hglobalMeas hVsmClosed hSliceVolClosed
    have hEqProductClosed' := hEqProductClosed
    change globalSpacetime =ᵐ[((volume.restrict (Set.Icc 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry v at hEqProductClosed'
    have hEqClosed : globalSpacetime =ᵐ[volume.restrict Dcc]
        Function.uncurry v := by
      rw [← splitLiftingVolumeProdRestrict (d := d) (Set.Icc 0 T)]
      simpa [Dcc] using hEqProductClosed'
    have hBounded : GKEK.EssentiallyBoundedOn volume Dcc
        (Function.uncurry w) := by
      change MemLp globalSpacetime (⊤ : ℝ≥0∞) (volume.restrict Dcc)
      exact (memLp_congr_ae hEqClosed).mpr hv.bounded
    rcases hv.graph with ⟨G, hUmem, hGmem, hGweak⟩
    have hSliceGibbsOpen : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => w t x) =ᵐ[GKEK.gibbs U ε] v t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hAEGibbs t ⟨le_of_lt ht.1, ht.2.le⟩
    have hEqProductGibbs := splitLiftingProductAE globalSpacetime
      (fun t x => v t x) hglobalMeas hUmem.aestronglyMeasurable hSliceGibbsOpen
    have hEqProductGibbs' := hEqProductGibbs
    change globalSpacetime =ᵐ[((volume.restrict (Set.Ioo 0 T)).prod
      (GKEK.gibbs U ε))] Function.uncurry v at hEqProductGibbs'
    have hSliceVolOpen : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
        (fun x => w t x) =ᵐ[volume] v t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact hAEVolume t ⟨le_of_lt ht.1, ht.2.le⟩
    have htimeLe : volume.restrict (Set.Ioo 0 T) ≤
        volume.restrict (Set.Icc 0 T) :=
      Measure.restrict_mono_set volume Set.Ioo_subset_Icc_self
    have hVsmOpen : AEStronglyMeasurable (Function.uncurry v)
        ((volume.restrict (Set.Ioo 0 T)).prod
          (volume : Measure (GKEK.Phase d))) :=
      hVsmClosed.mono_measure (Measure.prod_mono htimeLe le_rfl)
    have hEqProductVolOpen := splitLiftingProductAE globalSpacetime
      (fun t x => v t x) hglobalMeas hVsmOpen hSliceVolOpen
    have hEqProductVolOpen' := hEqProductVolOpen
    change globalSpacetime =ᵐ[((volume.restrict (Set.Ioo 0 T)).prod
      (volume : Measure (GKEK.Phase d)))] Function.uncurry v at hEqProductVolOpen'
    have hEqOpen : globalSpacetime =ᵐ[volume.restrict Dopen]
        Function.uncurry v := by
      rw [← splitLiftingVolumeProdRestrict (d := d) (Set.Ioo 0 T)]
      simpa [Dopen] using hEqProductVolOpen'
    have hGraph : GKEK.KineticCauchyGraphSpace U ε T w := by
      refine ⟨G, ?_, hGmem, ?_⟩
      · change MemLp globalSpacetime (2 : ℝ≥0∞)
          ((volume.restrict (Set.Ioo 0 T)).prod (GKEK.gibbs U ε))
        exact (memLp_congr_ae hEqProductGibbs').mpr hUmem
      · exact splitLiftingWeakGradientCongr Dopen globalSpacetime
          (Function.uncurry v) G hEqOpen hGweak
    refine ⟨⟨hT, hv.data.2⟩, hBounded,
      (hAEGibbs 0 ⟨le_rfl, hT.le⟩).trans hv.initial, hGraph, ?_, ?_, ?_⟩
    · intro t ht
      exact (memLp_congr_ae (hAEGibbs t ht)).mpr (hv.slice_L2 t ht)
    · intro t₀ ht₀
      apply hv.cont_L2 t₀ ht₀ |>.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      apply integral_congr_ae
      filter_upwards [hAEGibbs t ht, hAEGibbs t₀ ht₀] with x hxt hx₀
      rw [hxt, hx₀]
    · intro ψ hψ
      have hleft :
          ∫ t in Set.Ioo 0 T, ∫ x,
            w t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
          ∫ t in Set.Ioo 0 T, ∫ x,
            v t x * (-GKEK.dT ψ (t, x)
              - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
              + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        apply integral_congr_ae
        filter_upwards [hAEGibbs t ⟨le_of_lt ht.1, ht.2.le⟩] with x hx
        rw [hx]
      rw [hleft]
      exact hv.weak ψ hψ
  have hwGlobal : GKEK.Internal.Wells.kineticCauchySolution direction U
      hLip hU0 hConf γ hγ ε hε (fun _ => 0) g κ w := by
    exact ⟨hfMeas, hκMeas, hgMeas, hfBound, hκBound, hgBound,
      hκNonneg, hwSolution⟩
  exact ⟨w, hwSolution, hwContinuous, hwGlobal⟩

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeMonotonicity_pointwiseAndL2Limit {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hMass : GKEK.gibbsTotalMass U ε < ⊤)
    (v : ℝ → GKEK.Phase d → ℝ)
    (hBounds : ∀ t, 0 < t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1)
    (hMono : ∀ t s, 0 < t → 0 < s → ∀ x, v t x ≤ v (t + s) x)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    ∃ h : GKEK.Phase d → ℝ,
      (∀ x, Tendsto (fun t => v t x) atTop (𝓝 (h x))) ∧
      Tendsto (fun t => ∫ x, (v t x - h x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (𝓝 0) ∧
      MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      (∀ x, 0 ≤ h x ∧ h x ≤ 1) := by
  classical
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  letI instKineticSoftTimeMonotonicityFiniteGibbs : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, GKEK.gibbsTotalMass] using hMass
  let vExt : ℝ → GKEK.Phase d → ℝ := fun t x => if 0 < t then v t x else 0
  have hExtMono (x : GKEK.Phase d) : Monotone (fun t : ℝ => vExt t x) := by
    intro a b hab
    by_cases ha : 0 < a
    · have hb : 0 < b := lt_of_lt_of_le ha hab
      by_cases habEq : a = b
      · simp [vExt, habEq]
      · have hlt : a < b := lt_of_le_of_ne hab (fun hab' => habEq hab')
        have hs : 0 < b - a := sub_pos.mpr hlt
        have h := hMono a (b - a) ha hs x
        have hsum : a + (b - a) = b := by ring
        rw [hsum] at h
        simpa [vExt, ha, hb] using h
    · by_cases hb : 0 < b
      · have hleft : vExt a x = 0 := by simp [vExt, ha]
        have hright : vExt b x = v b x := by simp [vExt, hb]
        change vExt a x ≤ vExt b x
        rw [hleft, hright]
        exact (hBounds b hb x).1
      · simp [vExt, ha, hb]
  have hExtNonneg (t : ℝ) (x : GKEK.Phase d) : 0 ≤ vExt t x := by
    by_cases ht : 0 < t
    · simpa [vExt, ht] using (hBounds t ht x).1
    · simp [vExt, ht]
  have hExtLeOne (t : ℝ) (x : GKEK.Phase d) : vExt t x ≤ 1 := by
    by_cases ht : 0 < t
    · simpa [vExt, ht] using (hBounds t ht x).2
    · simp [vExt, ht]
  let h : GKEK.Phase d → ℝ := fun x => ⨆ t : ℝ, vExt t x
  have hBddAbove (x : GKEK.Phase d) :
      BddAbove (Set.range (fun t : ℝ => vExt t x)) := by
    refine ⟨1, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hExtLeOne t x
  have hBddBelow (x : GKEK.Phase d) :
      BddBelow (Set.range (fun t : ℝ => vExt t x)) := by
    refine ⟨0, ?_⟩
    rintro y ⟨t, rfl⟩
    exact hExtNonneg t x
  have hPoint (x : GKEK.Phase d) :
      Tendsto (fun t : ℝ => vExt t x) atTop (𝓝 (h x)) :=
    tendsto_atTop_ciSup (hExtMono x) (hBddAbove x)
  have hLower (x : GKEK.Phase d) : 0 ≤ h x := by
    apply le_ciSup_of_le (hBddAbove x) 0
    simp [vExt]
  have hUpper (x : GKEK.Phase d) : h x ≤ 1 := by
    apply ciSup_le
    intro t
    exact hExtLeOne t x
  have hVsliceMeas (t : ℝ) : Measurable (vExt t) := by
    by_cases ht : 0 < t
    · have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x)) Set.univ := by
        fun_prop
      have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
        intro x _
        exact ⟨ht, Set.mem_univ _⟩
      have hcontSlice : Continuous (v t) := by
        apply continuousOn_univ.mp
        simpa only [Function.comp_def, Function.uncurry] using hcont.comp hmap hmaps
      simpa [vExt, ht] using hcontSlice.measurable
    · have hzero : vExt t = fun _ => (0 : ℝ) := by
        funext x
        by_cases hpos : 0 < t
        · exact (ht hpos).elim
        · simp [vExt, hpos]
      rw [hzero]
      exact measurable_const
  have hSeq (x : GKEK.Phase d) :
      Tendsto (fun n : ℕ => vExt ((n : ℝ) + 1) x) atTop (𝓝 (h x)) := by
    let rate : ℕ → ℝ := fun n => (n : ℝ) + 1
    have hrate : Tendsto rate atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro a
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil a, ?_⟩
      intro n hn
      have hceil : a ≤ (Nat.ceil a : ℝ) := Nat.le_ceil a
      have hn' : (Nat.ceil a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [rate]
      linarith
    have hpointRate : Tendsto (fun n : ℕ => vExt (rate n) x) atTop (𝓝 (h x)) :=
      (hPoint x).comp hrate
    simpa [rate, vExt, show ∀ n : ℕ, 0 < (n : ℝ) + 1 by intro n; positivity]
      using hpointRate
  have hMeas : Measurable h := by
    apply measurable_of_tendsto_metrizable (f := fun n x => vExt ((n : ℝ) + 1) x)
    · intro n
      exact hVsliceMeas ((n : ℝ) + 1)
    · exact tendsto_pi_nhds.mpr hSeq
  have hIntegrandMeas (t : ℝ) : AEStronglyMeasurable
      (fun x => (vExt t x - h x) ^ 2) μ :=
    ((((hVsliceMeas t).sub hMeas).pow_const 2).aestronglyMeasurable)
  have hOneIntegrable : Integrable (fun _ : GKEK.Phase d => (1 : ℝ)) μ :=
    integrable_const _
  have hDiffBound (t : ℝ) : ∀ᵐ x ∂μ,
      ‖(vExt t x - h x) ^ 2‖ ≤ 1 := by
    filter_upwards [] with x
    have hvt : 0 ≤ vExt t x ∧ vExt t x ≤ 1 :=
      ⟨hExtNonneg t x, hExtLeOne t x⟩
    have hdiff : |vExt t x - h x| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [hvt.1, hUpper x], by linarith [hvt.2, hLower x]⟩
    have hdiff' := abs_le.mp hdiff
    have hprod : 0 ≤ (1 - (vExt t x - h x)) * (1 + (vExt t x - h x)) :=
      mul_nonneg (by linarith [hdiff'.2]) (by linarith [hdiff'.1])
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (vExt t x - h x))]
    nlinarith [sq_abs (vExt t x - h x), hprod]
  have hIntegrandLimit (x : GKEK.Phase d) :
      Tendsto (fun t : ℝ => (vExt t x - h x) ^ 2) atTop (𝓝 0) := by
    have hsub : Tendsto (fun t : ℝ => vExt t x - h x) atTop (𝓝 0) := by
      simpa [h] using (hPoint x).sub_const (h x)
    simpa using hsub.pow 2
  have hDCT := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun _ : GKEK.Phase d => (1 : ℝ))
    (Filter.Eventually.of_forall hIntegrandMeas)
    (Filter.Eventually.of_forall hDiffBound) hOneIntegrable
    (Filter.Eventually.of_forall hIntegrandLimit)
  have hMemTop : MemLp h ⊤ μ := by
    apply memLp_top_of_bound hMeas.aestronglyMeasurable 1
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr (by constructor <;> linarith [hLower x, hUpper x])
  have hMem : MemLp h (2 : ℝ≥0∞) μ := hMemTop.mono_exponent (by norm_num)
  have hDCTExt : Tendsto
      (fun t : ℝ => ∫ x, (vExt t x - h x) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using hDCT
  have hOriginalEq : ∀ᶠ t : ℝ in atTop,
      (∫ x, (v t x - h x) ^ 2 ∂μ) =
        ∫ x, (vExt t x - h x) ^ 2 ∂μ := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    apply integral_congr_ae
    filter_upwards [] with x
    simp [vExt, ht]
  have hOriginalEq' : ∀ᶠ t : ℝ in atTop,
      (∫ x, (vExt t x - h x) ^ 2 ∂μ) =
        ∫ x, (v t x - h x) ^ 2 ∂μ :=
    hOriginalEq.mono fun t ht => ht.symm
  refine ⟨h, ?_, ?_, hMem, ?_⟩
  · intro x
    have hpos : ∀ᶠ t : ℝ in atTop, 0 < t := Filter.eventually_gt_atTop 0
    exact (hPoint x).congr' (by
      filter_upwards [hpos] with t ht
      simp [vExt, ht])
  · have hOriginal := hDCTExt.congr' hOriginalEq'
    simpa [μ] using hOriginal
  · intro x
    exact ⟨hLower x, hUpper x⟩

/- The following phase cutoff argument is adapted from `phaseTestCutoff` in
   `GeometricKineticEK/Helper/Cauchy/LcEqIbp.lean`. -/
private theorem kineticSoftTimeMonotonicity_phaseTestCutoff {d : ℕ}
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∃ η : GKEK.Phase d → ℝ,
      GKEK.IsPhaseTest η ∧
      (∀ x ∈ tsupport χ, η x = 1) ∧
      ∃ V : Set (GKEK.Phase d), IsOpen V ∧ tsupport χ ⊆ V ∧ ∀ x ∈ V, η x = 1 := by
  let K : Set (GKEK.Phase d) := tsupport χ
  obtain ⟨r, hr⟩ := hχ.2.isBounded.subset_ball (0 : GKEK.Phase d)
  let R := max r 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right r 1)
  have hKball : K ⊆ Metric.closedBall (0 : GKEK.Phase d) R := by
    intro x hx
    exact Metric.mem_closedBall.mpr ((Metric.mem_ball.mp (hr hx)).le.trans (le_max_left r 1))
  have hKopen : K ⊆ Metric.ball (0 : GKEK.Phase d) R := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp (hr hx)).trans_le (le_max_left r 1))
  have hopen : IsOpen (Metric.ball (0 : GKEK.Phase d) (R + 1)) := Metric.isOpen_ball
  have hopenR : IsOpen (Metric.ball (0 : GKEK.Phase d) R) := Metric.isOpen_ball
  have hclosed : IsClosed (Metric.closedBall (0 : GKEK.Phase d) R) := Metric.isClosed_closedBall
  obtain ⟨η, hηcd, -, hηsupp, hηone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hopen hclosed
      (Metric.closedBall_subset_ball (by linarith : R < R + 1))
  have hηcompact : HasCompactSupport η := by
    change IsCompact (closure (Function.support η))
    rw [hηsupp]
    exact (isCompact_closedBall (0 : GKEK.Phase d) (R + 1)).of_isClosed_subset
      isClosed_closure (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  refine ⟨η, ⟨hηcd, hηcompact⟩, ?_, ?_⟩
  · intro x hx
    exact (hηone x).1 (hKball hx)
  · refine ⟨Metric.ball 0 R, hopenR, hKopen, ?_⟩
    intro x hx
    exact (hηone x).1 (Metric.mem_closedBall.mpr hx.le)

private theorem kineticSoftTimeMonotonicity_generatorZeroOutside {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (χ : GKEK.Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) (x : GKEK.Phase d) (hx : x ∉ tsupport χ) :
    GKEK.generator U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hlocalχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hlocal : (fun z : ℝ × GKEK.Phase d => χ z.2) =ᶠ[𝓝 (0, x)] fun _ => 0 :=
    hlocalχ.comp_tendsto continuous_snd.continuousAt.tendsto
  have hder := GKEK.Internal.Cauchy.lionsStationaryDerivatives_congr χ
    (fun _ => (0 : ℝ)) x (hχ.1.of_le (by norm_num)).contDiffAt hlocalχ
  unfold GKEK.generator
  rw [hder.1, hder.2.1, hder.2.2]
  simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem kineticSoftTimeMonotonicity_stationaryGeneratorIntegralZero {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (χ : GKEK.Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) :
    ∫ x, GKEK.generator U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε = 0 := by
  obtain ⟨η, hη, hηone, hηopen⟩ := kineticSoftTimeMonotonicity_phaseTestCutoff χ hχ
  rcases hηopen with ⟨V, hVopen, hKV, hηV⟩
  have hpair := GKEK.Internal.Cauchy.lionsWeightedIntegrationByParts
    U γ ε hγ hε hLip χ η (hχ.1.of_le (by norm_num)) hη
  have hEtaAdjointZero (x : GKEK.Phase d) (hx : x ∈ tsupport χ) :
      GKEK.adjOp U γ ε (fun z => η z.2) (0, x) = 0 := by
    have hlocal : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hVopen.mem_nhds (hKV hx)] with y hy
      exact hηV y hy
    have hder := GKEK.Internal.Cauchy.lionsStationaryDerivatives_congr η
      (fun _ => (1 : ℝ)) x (hη.1.of_le (by norm_num)).contDiffAt hlocal
    unfold GKEK.adjOp
    rw [hder.1, hder.2.1, hder.2.2]
    simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  have hleft :
      ∫ x, GKEK.generator U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε =
        ∫ x, η x * GKEK.generator U γ ε (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε := by
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ tsupport χ
    · simp [hηone x hx]
    · simp [kineticSoftTimeMonotonicity_generatorZeroOutside U γ ε χ hχ x hx]
  have hright :
      ∫ x, χ x * GKEK.adjOp U γ ε (fun z => η z.2) (0, x)
        ∂GKEK.gibbs U ε = 0 := by
    calc
      _ = ∫ _x, (0 : ℝ) ∂GKEK.gibbs U ε := by
        apply integral_congr_ae
        filter_upwards with x
        by_cases hχx : χ x = 0
        · simp [hχx]
        · have hx : x ∈ tsupport χ := subset_tsupport χ (Function.mem_support.mpr hχx)
          simp [hEtaAdjointZero x hx]
      _ = 0 := by simp
  exact hleft.trans (hpair.1.trans hright)

private theorem kineticSoftTimeMonotonicity_partialEqLineDeriv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d)
    (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  let direction : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hphase
  have hsliceCD : ContDiff ℝ ∞ slice := hψ.comp hmap
  have hslice : DifferentiableAt ℝ slice z.2.p :=
    (hsliceCD.differentiable (by simp)).differentiableAt
  have hcurve : HasDerivAt (fun t : ℝ => z.2.p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
  have hslice0 : z.2.p + (0 : ℝ) • e = z.2.p := by simp
  have hslice' : DifferentiableAt ℝ slice (z.2.p + (0 : ℝ) • e) := by
    simpa only [hslice0] using hslice
  have hcomp := hslice'.hasFDerivAt.comp_hasDerivAt 0 hcurve
  have hpath (t : ℝ) :
      z + t • direction = (z.1, GKEK.Phase.mk z.2.q (z.2.p + t • e)) := by
    apply Prod.ext
    · simp [direction]
    · apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;> simp [direction, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, e, WithLp.ofLp_add, WithLp.ofLp_smul]
  have hline : HasDerivAt (fun t : ℝ => ψ (z + t • direction))
      (fderiv ℝ slice z.2.p e) 0 := by
    convert hcomp using 1
    · funext t
      exact congrArg ψ (hpath t)
    · simp
  change fderiv ℝ slice z.2.p e =
    lineDeriv ℝ ψ z (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  rw [← hline.deriv]
  rfl

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeMonotonicity_constantWeakGradient {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (hD : IsOpen D) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn D (fun _ => a) (fun _ => 0) := by
  refine ⟨hD, aestronglyMeasurable_const, ?_, ?_, ?_⟩
  · intro K hK hKD
    haveI instKineticSoftTimeMonotonicityConstFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const a
  · intro K hK hKD
    haveI instKineticSoftTimeMonotonicityConstFinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by simpa using hK.measure_lt_top⟩
    exact memLp_const 0
  · intro ψ hψ hψD i
    let v : ℝ × GKEK.Phase d :=
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    let φ : 𝓓(⟨D, hD⟩, ℝ) := ⟨ψ, hψ.1, hψ.2, hψD⟩
    have hline : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩
        (fun _ : ℝ × GKEK.Phase d => a) (fun _ => (0 : ℝ)) v :=
      TauCeti.hasWeakLineDerivOn_const a
    have hid := hline.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hleft := TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => a) φ v
    have hright := TauCeti.setIntegral_smul_eq_integral_smul
      (μ := volume) (Ω := ⟨D, hD⟩) (w := fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) φ
    have hidSet := hid
    rw [← hleft, ← hright] at hidSet
    have hid' : ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume =
        -∫ z in D, ψ z * (0 : ℝ) ∂volume := by
      change (∫ z in D, lineDeriv ℝ ψ z v * a ∂volume) =
        -(∫ z in D, ψ z * (0 : ℝ) ∂volume) at hidSet
      exact hidSet
    have hpartial : ∀ z, GKEK.spacetimeMomentumPartial ψ i z =
        lineDeriv ℝ ψ z v := by
      intro z
      simpa only [v] using kineticSoftTimeMonotonicity_partialEqLineDeriv ψ hψ.1 i z
    calc
      ∫ z in D, (fun _ : ℝ × GKEK.Phase d => a) z *
          GKEK.spacetimeMomentumPartial ψ i z ∂volume =
          ∫ z in D, lineDeriv ℝ ψ z v * a ∂volume := by
            apply setIntegral_congr_fun hD.measurableSet
            intro z hz
            change a * GKEK.spacetimeMomentumPartial ψ i z = _
            rw [hpartial z]
            ring
      _ = -∫ z in D, ψ z * (0 : ℝ) ∂volume := hid'
      _ = -∫ z in D, (fun _ : ℝ × GKEK.Phase d => (0 : GKEK.Pos d)) z i * ψ z ∂volume := by
        congr 1
        apply setIntegral_congr_fun hD.measurableSet
        intro z hz
        simp

private theorem kineticSoftTimeMonotonicity_phaseSliceTest {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) : GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  refine ⟨?_, ?_⟩
  · exact hψ.1.comp (contDiff_const.prodMk contDiff_id)
  · change IsCompact (tsupport (fun x => ψ (t, x)))
    let slice : GKEK.Phase d → ℝ × GKEK.Phase d := fun x => (t, x)
    have hsliceCont : Continuous slice := by fun_prop
    have hts : tsupport (fun x => ψ (t, x)) ⊆ Prod.snd '' tsupport ψ := by
      intro x hx
      have hpull := tsupport_comp_subset_preimage (f := slice) ψ hsliceCont hx
      exact ⟨(t, x), hpull, rfl⟩
    have hcompact : IsCompact (Prod.snd '' tsupport ψ) :=
      hψ.2.image continuous_snd
    exact hcompact.of_isClosed_subset
      (isClosed_tsupport (f := fun x => ψ (t, x))) hts

private theorem kineticSoftTimeMonotonicity_timePartialContDiff {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    ContDiff ℝ ∞ (GKEK.dT ψ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => ψ (t, z.2)
  have hmap : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × ℝ => (zp.2, zp.1.2)) := by fun_prop
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have ht : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1) := by fun_prop
  have hk : ContDiff ℝ ∞ (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) := contDiff_const
  have hderiv := hjoint.fderiv_apply ht hk (by simp)
  have heq : GKEK.dT ψ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    rfl
  rw [heq]
  exact hderiv

private theorem kineticSoftTimeMonotonicity_timePartialZeroOutside {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport ψ) : GKEK.dT ψ z = 0 := by
  have hnhds : (tsupport ψ)ᶜ ∈ 𝓝 z := (isClosed_tsupport ψ).isOpen_compl.mem_nhds hz
  have hline : Continuous (fun t : ℝ => (t, z.2)) := by fun_prop
  have heq : (fun t : ℝ => ψ (t, z.2)) =ᶠ[𝓝 z.1] fun _ => 0 := by
    filter_upwards [hline.continuousAt.preimage_mem_nhds hnhds] with t ht
    have hnot : (t, z.2) ∉ Function.support ψ := fun hm => ht (subset_tsupport ψ hm)
    simpa [Function.mem_support] using hnot
  have hderiv : HasDerivAt (fun t : ℝ => ψ (t, z.2)) 0 z.1 :=
    (hasDerivAt_const z.1 (0 : ℝ)).congr_of_eventuallyEq heq
  simpa [GKEK.dT] using hderiv.deriv

private theorem kineticSoftTimeMonotonicity_timePartialIsSmoothCompact {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ) :
    GKEK.IsSmoothCompactTimePhaseTest (GKEK.dT ψ) := by
  refine ⟨kineticSoftTimeMonotonicity_timePartialContDiff ψ hψ.1, ?_⟩
  change IsCompact (tsupport (GKEK.dT ψ))
  have hsupport : tsupport (GKEK.dT ψ) ⊆ tsupport ψ := by
    change closure (Function.support (GKEK.dT ψ)) ⊆ tsupport ψ
    apply closure_minimal
    · intro z hz
      by_contra hnot
      exact hz (kineticSoftTimeMonotonicity_timePartialZeroOutside ψ z hnot)
    · exact isClosed_tsupport ψ
  exact hψ.2.of_isClosed_subset (isClosed_tsupport (f := GKEK.dT ψ)) hsupport

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeMonotonicity_timeDerivativeIntegralZero {d : ℕ}
    (T : ℝ) (hT : 0 < T) (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ]
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    ∫ t in Ioo 0 T, ∫ x, GKEK.dT ψ (t, x) ∂μ ∂volume = 0 := by
  let f : ℝ × GKEK.Phase d → ℝ := GKEK.dT ψ
  have hcont : Continuous f :=
    (kineticSoftTimeMonotonicity_timePartialContDiff ψ hψ.1).continuous
  have hsupport : tsupport f ⊆ tsupport ψ := by
    change closure (Function.support f) ⊆ tsupport ψ
    apply closure_minimal
    · intro z hz
      by_contra hnot
      exact hz (kineticSoftTimeMonotonicity_timePartialZeroOutside ψ z hnot)
    · exact isClosed_tsupport ψ
  have hcompact : HasCompactSupport f := by
    change IsCompact (tsupport f)
    exact hψ.2.of_isClosed_subset (isClosed_tsupport (f := f)) hsupport
  let ν : Measure (ℝ × GKEK.Phase d) := (volume.restrict (Ioo 0 T)).prod μ
  letI instKineticSoftTimeMonotonicityTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    calc
      (volume.restrict (Ioo 0 T)) Set.univ = volume (Ioo 0 T) := by simp
      _ ≤ volume (Icc 0 T) := measure_mono Ioo_subset_Icc_self
      _ < ⊤ := isCompact_Icc.measure_lt_top
  letI instKineticSoftTimeMonotonicityProductLocallyFinite : IsLocallyFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hprodInt : Integrable f ν := hcont.integrable_of_hasCompactSupport hcompact
  have htimeSlice (x : GKEK.Phase d) :
      ∫ t in Ioo 0 T, GKEK.dT ψ (t, x) ∂volume = 0 := by
    let line : ℝ → ℝ := fun s => ψ (s, x)
    have hlineCont : ContDiff ℝ ∞ line :=
      hψ.1.comp (contDiff_id.prodMk contDiff_const)
    have hlineDerivInt : IntervalIntegrable (deriv line) volume 0 T :=
      (hlineCont.continuous_deriv (by norm_num)).intervalIntegrable 0 T
    have hzero (s : ℝ) (hs : s = 0 ∨ s = T) : line s = 0 := by
      by_contra hne
      have hts := subset_tsupport ψ (Function.mem_support.mpr hne)
      have hstrip := hψD hts
      rcases hs with rfl | rfl
      · exact (not_lt_of_ge le_rfl) hstrip.1.1
      · exact (not_lt_of_ge le_rfl) hstrip.1.2
    calc
      ∫ t in Ioo 0 T, GKEK.dT ψ (t, x) ∂volume =
          ∫ t in Ioc 0 T, GKEK.dT ψ (t, x) ∂volume :=
            (integral_Ioc_eq_integral_Ioo).symm
      _ = ∫ t in 0..T, GKEK.dT ψ (t, x) ∂volume :=
            (intervalIntegral.integral_of_le hT.le).symm
      _ = line T - line 0 := by
        calc
          _ = ∫ t in 0..T, deriv line t ∂volume := by
            apply intervalIntegral.integral_congr
            intro t _
            rfl
          _ = line T - line 0 := intervalIntegral.integral_deriv_eq_sub
            (fun t _ => hlineCont.differentiable (by norm_num) t) hlineDerivInt
      _ = 0 := by rw [hzero T (Or.inr rfl), hzero 0 (Or.inl rfl), sub_self]
  calc
    ∫ t in Ioo 0 T, ∫ x, GKEK.dT ψ (t, x) ∂μ ∂volume = ∫ z, f z ∂ν :=
      (integral_prod f hprodInt).symm
    _ = ∫ x, ∫ t in Ioo 0 T, GKEK.dT ψ (t, x) ∂volume ∂μ :=
      integral_prod_symm f hprodInt
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [] with x
      exact htimeSlice x

private theorem kineticSoftTimeMonotonicity_testOperatorZeroOutside {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε : ℝ) (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (x : GKEK.Phase d) (hx : x ∉ tsupport χ) :
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hlocalχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hlocal : (fun z : ℝ × GKEK.Phase d => χ z.2) =ᶠ[𝓝 (0, x)] fun _ => 0 :=
    hlocalχ.comp_tendsto continuous_snd.continuousAt.tendsto
  have hder := GKEK.Internal.Cauchy.lionsStationaryDerivatives_congr χ
    (fun _ => (0 : ℝ)) x (hχ.1.of_le (by norm_num)).contDiffAt hlocalχ
  cases direction with
  | forward =>
      change GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0
      unfold GKEK.adjOp
      rw [hder.1, hder.2.1, hder.2.2]
      simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  | adjoint =>
      change GKEK.generator U γ ε (fun z => χ z.2) (0, x) = 0
      unfold GKEK.generator
      rw [hder.1, hder.2.1, hder.2.2]
      simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

set_option linter.style.haveILetI false in
private theorem kineticSoftTimeMonotonicity_oneSupersolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (κ : GKEK.Phase d → ℝ) (hκmeas : Measurable κ)
    (C : ℝ) (hC : 0 ≤ C) (hκbound : ∀ x, ‖κ x‖ ≤ C)
    (hκnonneg : ∀ x, 0 ≤ κ x)
    (hMass : GKEK.gibbsTotalMass U ε < ⊤) :
    GKEK.IsKineticCauchySupersolution direction U γ ε T
      (fun _ => 1) (fun z => κ z.2) κ (fun _ _ => 1) := by
  classical
  let μ := GKEK.gibbs U ε
  letI instKineticSoftTimeMonotonicityFiniteGibbs : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ, GKEK.gibbsTotalMass] using hMass
  let I : Set ℝ := Ioo 0 T
  let D : Set (ℝ × GKEK.Phase d) := I ×ˢ (Set.univ : Set (GKEK.Phase d))
  have hD : IsOpen D := by dsimp [D, I]; exact isOpen_Ioo.prod isOpen_univ
  let ν : Measure (ℝ × GKEK.Phase d) := (volume.restrict I).prod μ
  letI instKineticSoftTimeMonotonicityTimeFinite : IsFiniteMeasure (volume.restrict I) := by
    refine ⟨?_⟩
    calc
      (volume.restrict I) Set.univ = volume I := by simp [I]
      _ ≤ volume (Icc 0 T) := measure_mono Ioo_subset_Icc_self
      _ < ⊤ := isCompact_Icc.measure_lt_top
  letI instKineticSoftTimeMonotonicityProductFinite : IsFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hκBound : GKEK.EssentiallyBoundedOn volume Set.univ κ := by
    change MemLp κ ⊤ (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    exact memLp_top_of_bound hκmeas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hκbound x)
  have hgBound : GKEK.EssentiallyBoundedOn volume D (fun z => κ z.2) := by
    change MemLp (fun z : ℝ × GKEK.Phase d => κ z.2) ⊤ (volume.restrict D)
    apply memLp_top_of_bound
      ((hκmeas.comp measurable_snd).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      C
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    simpa [Real.norm_eq_abs] using hκbound z.2
  have hdata : GKEK.IsBoundedKineticCauchyData T (fun _ => (1 : ℝ))
      (fun z => κ z.2) κ := ⟨memLp_top_const 1, hgBound, hκBound,
        Filter.Eventually.of_forall hκnonneg⟩
  let one : ℝ → GKEK.Phase d → ℝ := fun _ _ => 1
  have hweakGrad := kineticSoftTimeMonotonicity_constantWeakGradient D hD 1
  have hgraph : GKEK.KineticCauchyGraphSpace U ε T one := by
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · change MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) 2 ν
      exact memLp_const 1
    · exact memLp_const 0
    · exact hweakGrad
  have hL2 : GKEK.KineticL2ContinuousOnStrip U ε T one := by
    refine ⟨?_, ?_⟩
    · intro t ht
      exact memLp_const 1
    · intro t ht
      have hz : (fun r : ℝ => ∫ x, (one r x - one t x) ^ 2 ∂μ) = fun _ => 0 := by
        funext r
        simp [one]
      rw [hz]
      exact tendsto_const_nhds
  have hadm : GKEK.KineticCauchyComparisonAdmissible U ε T
      (fun _ => 1) (fun z => κ z.2) κ one := by
    refine ⟨hT, hdata, ?_, hgraph, hL2, ?_⟩
    · change MemLp (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact memLp_top_const 1
    · filter_upwards [] with x
      rfl
  refine ⟨hadm, ?_⟩
  intro ψ hψ hψD hψnonneg
  let χ : GKEK.Phase d → ℝ := fun x => ψ (0, x)
  have hχ : GKEK.IsPhaseTest χ := kineticSoftTimeMonotonicity_phaseSliceTest ψ hψ 0
  let L : GKEK.Phase d → ℝ := fun x =>
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => ψ (0, z.2)) (0, x)
  have hOpMean (t : ℝ) :
      ∫ x, GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) ∂μ = 0 := by
    let χt : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    have hχt := kineticSoftTimeMonotonicity_phaseSliceTest ψ hψ t
    cases direction
    · exact (GKEK.Internal.Cauchy.lionsWeightedIntegrationByParts U γ ε hγ hε
        hUlip χt χt (hχt.1.of_le (by norm_num)) hχt).2
    · exact kineticSoftTimeMonotonicity_stationaryGeneratorIntegralZero
        U γ ε hγ hε hUlip χt hχt
  have hChiBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, ‖ψ z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hψ.2.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
    refine ⟨max M 0, le_max_right _ _, ?_⟩
    intro z
    by_cases hz : z ∈ tsupport ψ
    · exact (hM z hz).trans (le_max_left _ _)
    · have hzero : ψ z = 0 := by
        by_contra hne
        exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
      simp [hzero]
  obtain ⟨M, hM, hψbound⟩ := hChiBound
  let source : ℝ × GKEK.Phase d → ℝ := fun z => κ z.2 * ψ z
  have hsourceMeas : Measurable source :=
    (hκmeas.comp measurable_snd).mul hψ.1.continuous.measurable
  have hsourceInt : Integrable source ν := by
    apply Integrable.of_bound hsourceMeas.aestronglyMeasurable (C * M)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hκbound z.2) (hψbound z) (abs_nonneg _) hC
  have hDψ := kineticSoftTimeMonotonicity_timePartialIsSmoothCompact ψ hψ
  have hDψInt : Integrable (GKEK.dT ψ) ν :=
    hDψ.1.continuous.integrable_of_hasCompactSupport hDψ.2
  have hDtimeInt : Integrable (fun t => ∫ x, GKEK.dT ψ (t, x) ∂μ) (volume.restrict I) :=
    hDψInt.integral_prod_left
  have hsourceTimeInt : Integrable (fun t => ∫ x, source (t, x) ∂μ) (volume.restrict I) :=
    hsourceInt.integral_prod_left
  have hDzero := kineticSoftTimeMonotonicity_timeDerivativeIntegralZero T hT μ ψ hψ hψD
  have hDZero' : ∫ t in I, ∫ x, GKEK.dT ψ (t, x) ∂μ ∂volume = 0 := by
    simpa [I] using hDzero
  have hIntegrableOp (t : ℝ) :
      Integrable (fun x => GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)) μ := by
    let χt : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    have hχt := kineticSoftTimeMonotonicity_phaseSliceTest ψ hψ t
    let Lt : GKEK.Phase d → ℝ := fun x =>
      GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => χt z.2) (0, x)
    have hLtSupport : Function.support Lt ⊆ tsupport χt := by
      intro x hx
      by_contra hxK
      have hzero : Lt x = 0 := by
        simpa [Lt, χt] using kineticSoftTimeMonotonicity_testOperatorZeroOutside
          direction U γ ε χt hχt x hxK
      exact (Function.mem_support.mp hx) hzero
    obtain ⟨_, COp, hCOp, hOpBound⟩ :=
      GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
        U γ ε hγ hε hUlip (tsupport χt) hχt.2
    have hOp := (hOpBound direction χt (hχt.1.of_le (by norm_num))).2.2
      (fun _ => (1 : ℝ)) continuous_const (Or.inr hLtSupport)
    have hOp' : Integrable Lt μ := by simpa [Lt, χt] using hOp
    have hLslice : Lt = fun x =>
        GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) := by
      funext x
      rfl
    rw [hLslice] at hOp'
    exact hOp'
  have hInner (t : ℝ) :
      ∫ x, one t x * (-GKEK.dT ψ (t, x)
        - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) + κ x * ψ (t, x)) ∂μ =
        -(∫ x, GKEK.dT ψ (t, x) ∂μ) + ∫ x, source (t, x) ∂μ := by
    have hχt := kineticSoftTimeMonotonicity_phaseSliceTest ψ hψ t
    have hDχt := kineticSoftTimeMonotonicity_phaseSliceTest (GKEK.dT ψ) hDψ t
    have hDint : Integrable (fun x => GKEK.dT ψ (t, x)) μ :=
      hDχt.1.continuous.integrable_of_hasCompactSupport hDχt.2
    have hKint : Integrable (fun x => source (t, x)) μ := by
      have hmap : Measurable (fun x : GKEK.Phase d => (t, x)) :=
        measurable_const.prodMk measurable_id
      apply Integrable.of_bound (hsourceMeas.comp hmap).aestronglyMeasurable (C * M)
      · filter_upwards [] with x
        change ‖κ x * ψ (t, x)‖ ≤ C * M
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hκbound x) (hψbound (t, x)) (abs_nonneg _) hC
    have hOpint := hIntegrableOp t
    have hOpzero := hOpMean t
    have hMinus :
        ∫ x, (-GKEK.dT ψ (t, x) -
          GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)) ∂μ =
          -(∫ x, GKEK.dT ψ (t, x) ∂μ) -
          ∫ x, GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) ∂μ := by
      calc
        _ = (∫ x, -GKEK.dT ψ (t, x) ∂μ) +
            ∫ x, -GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) ∂μ := by
          exact integral_add hDint.neg hOpint.neg
        _ = _ := by rw [integral_neg, integral_neg]; ring
    calc
      _ = ∫ x, (-GKEK.dT ψ (t, x)
          - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)
          + source (t, x)) ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with x
            simp [one, source]
      _ = (-(∫ x, GKEK.dT ψ (t, x) ∂μ) -
          ∫ x, GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) ∂μ) +
          ∫ x, source (t, x) ∂μ := by
            calc
              _ = (∫ x, (-GKEK.dT ψ (t, x) -
                GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x)) ∂μ) +
                ∫ x, source (t, x) ∂μ := by
                  exact integral_add (hDint.neg.sub hOpint) hKint
              _ = _ := by rw [hMinus]
      _ = -(∫ x, GKEK.dT ψ (t, x) ∂μ) + ∫ x, source (t, x) ∂μ := by
            rw [hOpzero]
            ring
  have hWeakEq :
      ∫ t in I, ∫ x, one t x * (-GKEK.dT ψ (t, x)
        - GKEK.gibbsAdjointTestOperator direction U γ ε ψ (t, x) + κ x * ψ (t, x))
          ∂μ ∂volume =
        ∫ t in I, ∫ x, κ x * ψ (t, x) ∂μ ∂volume := by
    calc
      _ = ∫ t in I, (-(∫ x, GKEK.dT ψ (t, x) ∂μ) +
        ∫ x, source (t, x) ∂μ) ∂volume := by
          apply setIntegral_congr_fun measurableSet_Ioo
          intro t ht
          exact hInner t
      _ = -(∫ t in I, ∫ x, GKEK.dT ψ (t, x) ∂μ ∂volume) +
        ∫ t in I, ∫ x, source (t, x) ∂μ ∂volume := by
          calc
            _ = (∫ t in I, -(∫ x, GKEK.dT ψ (t, x) ∂μ) ∂volume) +
              ∫ t in I, ∫ x, source (t, x) ∂μ ∂volume :=
                integral_add hDtimeInt.neg hsourceTimeInt
            _ = _ := by rw [integral_neg]
      _ = ∫ t in I, ∫ x, source (t, x) ∂μ ∂volume := by rw [hDZero']; simp
      _ = ∫ t in I, ∫ x, κ x * ψ (t, x) ∂μ ∂volume := by rfl
  rw [hWeakEq]

private theorem kineticSoftTimeMonotonicity_continuousOrderAE {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hVolGibbs : volume ≪ GKEK.gibbs U ε)
    (f g : GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hfg : f ≤ᵐ[GKEK.gibbs U ε] g) : ∀ x, f x ≤ g x := by
  have hfgVol : f ≤ᵐ[volume] g := hVolGibbs.ae_le hfg
  have hmax : (fun x => max (f x - g x) 0) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hfgVol] with x hx
    rw [max_eq_right (sub_nonpos.mpr hx)]
  have hEq : (fun x => max (f x - g x) 0) = fun _ => (0 : ℝ) :=
    Measure.eq_of_ae_eq hmax
      (Continuous.max (hf.sub hg) continuous_const) continuous_const
  intro x
  have hle : f x - g x ≤ max (f x - g x) 0 := le_max_left _ _
  have hxEq := congrFun hEq x
  rw [hxEq] at hle
  linarith

private theorem kineticSoftTimeMonotonicity_sliceContinuous {d : ℕ}
    (v : ℝ → GKEK.Phase d → ℝ)
    (hcont : ContinuousOn (Function.uncurry v)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))))
    (t : ℝ) (ht : 0 < t) : Continuous (v t) := by
  have hmap : ContinuousOn (fun x : GKEK.Phase d => (t, x)) Set.univ := by fun_prop
  have hmaps : MapsTo (fun x : GKEK.Phase d => (t, x)) Set.univ
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
    intro x hx
    exact ⟨ht, Set.mem_univ _⟩
  apply continuousOn_univ.mp
  have hc := hcont.comp hmap hmaps
  change ContinuousOn (fun x => v t x) Set.univ at hc
  exact hc

private theorem kineticSoftTimeMonotonicity_boundsAndMono {d : ℕ}
    (hd : 1 ≤ d) (direction : GKEK.KineticOperatorDirection)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (k : {r : ℝ // 0 < r})
    (g₀ κ : GKEK.Phase d → ℝ)
    (hg₀nonneg : ∀ x, 0 ≤ g₀ x)
    (hκmeas : Measurable κ) (hκbound : ∀ x, ‖κ x‖ ≤ k.1)
    (hκnonneg : ∀ x, 0 ≤ κ x)
    (hsourceOrder : ∀ T : ℝ, 0 < T →
      ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
        g₀ z.2 ≤ κ z.2)
    (hMass : GKEK.gibbsTotalMass U ε < ⊤)
    (w : ℝ → GKEK.Phase d → ℝ)
    (hwGlobal : GKEK.Internal.Wells.kineticCauchySolution direction U hUlip hU0
      hUconf γ hγ ε hε (fun _ => 0) (fun z => g₀ z.2) κ w)
    (hcont : ContinuousOn (Function.uncurry w)
      (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d)))) :
    (∀ t, 0 < t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1) ∧
    (∀ t s, 0 < t → 0 < s → ∀ x, w t x ≤ w (t + s) x) := by
  classical
  let hcomp := (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hUlip).2.2.2.1
  rcases hUconf with ⟨c, Cconf, hc, hCconf, hconf⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, Cconf, hc, hCconf, hconf⟩
  let g : ℝ × GKEK.Phase d → ℝ := fun z => g₀ z.2
  have hVolGibbs : volume ≪ GKEK.gibbs U ε :=
    splitLiftingVolumeAbsolutelyContinuousGibbs U ε hUlip
  have hBounds : ∀ t, 0 < t → ∀ x, 0 ≤ w t x ∧ w t x ≤ 1 := by
    intro t ht x
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hsol := hwGlobal.2.2.2.2.2.2.2 T hT
    have hsub := kineticSoftTimeMonotonicity_solutionSubsolution direction U γ ε T
      (fun _ => 0) g κ w hsol
    have hsuper := kineticSoftTimeMonotonicity_solutionSupersolution direction U γ ε T
      (fun _ => 0) g κ w hsol
    have hzero := kineticSoftTimeMonotonicity_zeroSubsolution direction U γ ε T hT κ
      (hsol.data.2.2.2.1) (hsol.data.2.2.2.2)
    have hzeroSource : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
        (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) z ≤ g z := by
      filter_upwards [] with z
      exact hg₀nonneg z.2
    have hinit : ∀ᵐ y ∂GKEK.gibbs U ε,
        (fun _ : GKEK.Phase d => (0 : ℝ)) y ≤ (fun _ => 0) y := by
      filter_upwards [] with y
      rfl
    have hlowAE := hcomp T hT hU0 hConf direction κ (fun _ => 0) (fun _ => 0)
      (fun _ => 0) g (fun _ _ => 0) w hzero hsuper hinit hzeroSource t
      ⟨le_of_lt ht, by dsimp [T]; linarith⟩
    have hsource : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
        g z ≤ κ z.2 := hsourceOrder T hT
    have hOne : GKEK.IsKineticCauchySupersolution direction U γ ε T
        (fun _ => 1) (fun z => κ z.2) κ (fun _ _ => 1) := by
      exact kineticSoftTimeMonotonicity_oneSupersolution direction U hUlip γ ε T
        hγ hε hT κ hκmeas k.1 k.2.le hκbound hκnonneg hMass
    have hOneInit : ∀ᵐ y ∂GKEK.gibbs U ε,
        (fun _ : GKEK.Phase d => (0 : ℝ)) y ≤ (fun _ => (1 : ℝ)) y := by
      filter_upwards [] with y
      norm_num
    have huppAE := hcomp T hT hU0 hConf direction κ (fun _ => 0) (fun _ => 1)
      g (fun z => κ z.2) w (fun _ _ => 1) hsub hOne hOneInit hsource t
      ⟨le_of_lt ht, by dsimp [T]; linarith⟩
    have hSliceCont := kineticSoftTimeMonotonicity_sliceContinuous w hcont t ht
    have hzeroCont : Continuous (fun _ : GKEK.Phase d => (0 : ℝ)) := continuous_const
    have honeCont : Continuous (fun _ : GKEK.Phase d => (1 : ℝ)) := continuous_const
    have hlo := kineticSoftTimeMonotonicity_continuousOrderAE U ε hVolGibbs
      (fun _ => 0) (w t) hzeroCont hSliceCont hlowAE
    have hupp := kineticSoftTimeMonotonicity_continuousOrderAE U ε hVolGibbs
      (w t) (fun _ => 1) hSliceCont honeCont huppAE
    exact ⟨hlo x, hupp x⟩
  refine ⟨hBounds, ?_⟩
  intro t s ht hs x
  let T := t + 1
  have hT : 0 < T := by dsimp [T]; linarith
  have hsol := hwGlobal.2.2.2.2.2.2.2 T hT
  obtain ⟨f_s, hf_smeas, hf_sbound, hf_sae, htranslated⟩ :=
    GKEK.Internal.Wells.cauchyTimeTranslation_regularFields hd direction U hUlip hU0
      (⟨c, Cconf, hc, hCconf, hconf⟩ : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
        ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) γ ε hγ hε (fun _ => 0) g₀ κ w hwGlobal s hs
  rcases htranslated T hT with ⟨hdata, hbounded, hinitial, hgraph, hslice, hcontShift, hweak⟩
  let wShift : ℝ → GKEK.Phase d → ℝ := fun r y => w (r + s) y
  have hshiftSol : GKEK.IsKineticCauchySolution direction U γ ε T f_s g κ wShift :=
    ⟨⟨hT, hdata⟩, hbounded, hinitial, hgraph, hslice, hcontShift, hweak⟩
  have hshiftSuper := kineticSoftTimeMonotonicity_solutionSupersolution direction U γ ε T
    f_s g κ wShift hshiftSol
  have hfsNonneg : ∀ᵐ y ∂GKEK.gibbs U ε, 0 ≤ f_s y := by
    filter_upwards [hf_sae] with y hy
    rw [hy]
    exact (hBounds s hs y).1
  have hinit : ∀ᵐ y ∂GKEK.gibbs U ε,
      (fun _ : GKEK.Phase d => (0 : ℝ)) y ≤ f_s y := hfsNonneg
  have hsourceEq : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      g z ≤ g z := by filter_upwards [] with z; rfl
  have hmonoAE := hcomp T hT hU0 hConf direction κ (fun _ => 0) f_s g g
    w wShift (kineticSoftTimeMonotonicity_solutionSubsolution direction U γ ε T
      (fun _ => 0) g κ w hsol) hshiftSuper hinit hsourceEq t
      ⟨le_of_lt ht, by dsimp [T]; linarith⟩
  have htime : 0 < t + s := by linarith
  have hleftCont := kineticSoftTimeMonotonicity_sliceContinuous w hcont t ht
  have hrightCont := kineticSoftTimeMonotonicity_sliceContinuous w hcont (t + s) htime
  have hshiftCont : Continuous (wShift t) := by simpa [wShift] using hrightCont
  exact kineticSoftTimeMonotonicity_continuousOrderAE U ε hVolGibbs
    (w t) (wShift t) hleftCont hshiftCont hmonoAE x

/-- The time monotonicity step in the proof of Lemma (ca:lem:kinetic-soft). The fixed global Cauchy
evolutions for the forward and adjoint penalties have continuous positive-time representatives
increasing to bounded pointwise limits, with strong Gibbs- `L²` convergence. -/
theorem kineticSoftTimeMonotonicity
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ)
    (hpen : IsKineticParabolicPenalty hd U hUlip hU0 hUconf γ ε A B hAB k u uStar) :
    ∃ uRep uStarRep : ℝ → GKEK.Phase d → ℝ,
      ∃ h hStar : GKEK.Phase d → ℝ,
        (∀ T, 0 < T →
          IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
            (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
            (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator
              (fun _ => (1 : ℝ)) x) uRep ∧
          IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
            (fun z => k.1 * A.1.indicator (fun _ => (1 : ℝ)) z.2)
            (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator
              (fun _ => (1 : ℝ)) x) uStarRep) ∧
        ContinuousOn (Function.uncurry uRep)
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        ContinuousOn (Function.uncurry uStarRep)
          (Ioi 0 ×ˢ (Set.univ : Set (GKEK.Phase d))) ∧
        (∀ t, 0 < t →
          uRep t =ᵐ[GKEK.gibbs U ε] u t ∧
          uStarRep t =ᵐ[GKEK.gibbs U ε] uStar t) ∧
        (∀ t s, 0 < t → 0 < s → ∀ x,
          0 ≤ uRep t x ∧ uRep t x ≤ uRep (t + s) x ∧ uRep (t + s) x ≤ 1 ∧
          0 ≤ uStarRep t x ∧ uStarRep t x ≤ uStarRep (t + s) x ∧
          uStarRep (t + s) x ≤ 1) ∧
        (∀ x,
          Tendsto (fun t => uRep t x) atTop (𝓝 (h x)) ∧
          Tendsto (fun t => uStarRep t x) atTop (𝓝 (hStar x))) ∧
        Tendsto (fun t => ∫ x, (uRep t x - h x)^2 ∂GKEK.gibbs U ε)
          atTop (𝓝 0) ∧
        Tendsto (fun t => ∫ x, (uStarRep t x - hStar x)^2 ∂GKEK.gibbs U ε)
          atTop (𝓝 0) ∧
        MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
        MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
        (∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ hStar x ∧ hStar x ≤ 1) := by
  classical
  rcases hUconf with ⟨c, hc, C, hC, hconf⟩
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C, hc, hC, hconf⟩
  have hUconfGlobal : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := ⟨c, C, hc, hC, hconf⟩
  let g₀ : GKEK.Phase d → ℝ := fun x =>
    k.1 * A.1.indicator (fun _ => (1 : ℝ)) x
  let b : GKEK.Phase d → ℝ := fun x =>
    (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x
  let κ : GKEK.Phase d → ℝ := fun x => k.1 * b x
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAeq⟩
    rw [hAeq]
    exact isClosed_closure
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hUnionMeas : MeasurableSet (interior A.1 ∪ interior B.1) :=
    (isOpen_interior.measurableSet.union isOpen_interior.measurableSet)
  have hg₀meas : Measurable g₀ := by
    dsimp [g₀]
    exact measurable_const.mul (measurable_const.indicator hAmeas)
  have hbmeas : Measurable b := by
    dsimp [b]
    exact measurable_const.indicator hUnionMeas
  have hg₀bound : ∀ x, 0 ≤ g₀ x ∧ g₀ x ≤ k.1 := by
    intro x
    by_cases hx : x ∈ A.1
    · simp [g₀, hx, k.2.le]
    · simp [g₀, hx, k.2.le]
  have hbBound : ∀ x, 0 ≤ b x ∧ b x ≤ 1 := by
    intro x
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · simp [b, hx]
    · simp [b, hx]
  have hκmeas : Measurable κ := by
    dsimp [κ]
    exact measurable_const.mul hbmeas
  have hκbound : ∀ x, ‖κ x‖ ≤ k.1 := by
    intro x
    have hkx := hbBound x
    by_cases hx : x ∈ interior A.1 ∪ interior B.1
    · norm_num [κ, b, Set.indicator_of_mem hx, abs_of_nonneg k.2.le]
    · simp [κ, b, Set.indicator_of_notMem hx, k.2.le]
  have hκnonneg : ∀ x, 0 ≤ κ x := by
    intro x
    exact mul_nonneg k.2.le (hbBound x).1
  have hsourceOrder := kineticSoftPenaltySourceLeAbsorption hd U hUlip hU0
    (⟨c, hc, C, hC, hconf⟩ : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) γ ε hγ hε A B hAB k
  have hMass : GKEK.gibbsTotalMass U ε < ⊤ := by
    have hfinite := GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite
      U ε hε hUlip hConf
    change GKEK.gibbs U ε Set.univ < ⊤
    exact hfinite.measure_univ_lt_top
  obtain ⟨uRep, huRepEvery, huRepCont, huRepGlobal⟩ :=
    splitLiftingWave hd U hUlip hU0 hConf γ ε hγ hε .forward k.1 k.1 k.2
      g₀ b hg₀meas hg₀bound hbmeas hbBound
  obtain ⟨uStarRep, huStarRepEvery, huStarRepCont, huStarRepGlobal⟩ :=
    splitLiftingWave hd U hUlip hU0 hConf γ ε hγ hε .adjoint k.1 k.1 k.2
      g₀ b hg₀meas hg₀bound hbmeas hbBound
  have hRepBoundsMono := kineticSoftTimeMonotonicity_boundsAndMono hd .forward U
    hUlip hU0 hUconfGlobal γ ε hγ hε k g₀ κ (fun x => (hg₀bound x).1)
    hκmeas hκbound hκnonneg
    (fun T hT => by
      filter_upwards [hsourceOrder T hT] with z hz
      exact hz)
    hMass uRep huRepGlobal huRepCont
  have hStarBoundsMono := kineticSoftTimeMonotonicity_boundsAndMono hd .adjoint U
    hUlip hU0 hUconfGlobal γ ε hγ hε k g₀ κ (fun x => (hg₀bound x).1)
    hκmeas hκbound hκnonneg
    (fun T hT => by
      filter_upwards [hsourceOrder T hT] with z hz
      exact hz)
    hMass uStarRep huStarRepGlobal huStarRepCont
  have hRepAE : ∀ t, 0 < t → uRep t =ᵐ[GKEK.gibbs U ε] u t := by
    intro t ht
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hsol := huRepEvery T hT
    have hraw := (hpen.2.2 T hT).1
    obtain ⟨v, hv, huniq, _, _, _, _⟩ :=
      (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hUlip).2.2.1
        T hT hU0 hConf (fun _ => 0) (fun z => g₀ z.2) κ hsol.data.2 .forward
    have huv := huniq uRep hsol t ⟨le_of_lt ht, by dsimp [T]; linarith⟩
    have huv' := huniq u hraw t ⟨le_of_lt ht, by dsimp [T]; linarith⟩
    exact huv.symm.trans huv'
  have hStarAE : ∀ t, 0 < t → uStarRep t =ᵐ[GKEK.gibbs U ε] uStar t := by
    intro t ht
    let T := t + 1
    have hT : 0 < T := by dsimp [T]; linarith
    have hsol := huStarRepEvery T hT
    have hraw := (hpen.2.2 T hT).2
    obtain ⟨v, hv, huniq, _, _, _, _⟩ :=
      (GKEK.Internal.Cauchy.pdeKineticEvolution hd U γ ε hγ hε hUlip).2.2.1
        T hT hU0 hConf (fun _ => 0) (fun z => g₀ z.2) κ hsol.data.2 .adjoint
    have huv := huniq uStar hraw t ⟨le_of_lt ht, by dsimp [T]; linarith⟩
    have huv' := huniq uStarRep hsol t ⟨le_of_lt ht, by dsimp [T]; linarith⟩
    exact huv'.symm.trans huv
  obtain ⟨h, hRepPoint, hRepL2, hRepMem, hRepRange⟩ :=
    kineticSoftTimeMonotonicity_pointwiseAndL2Limit U ε hMass uRep
      hRepBoundsMono.1 hRepBoundsMono.2 huRepCont
  obtain ⟨hStar, hStarPoint, hStarL2, hStarMem, hStarRange⟩ :=
    kineticSoftTimeMonotonicity_pointwiseAndL2Limit U ε hMass uStarRep
      hStarBoundsMono.1 hStarBoundsMono.2 huStarRepCont
  refine ⟨uRep, uStarRep, h, hStar, ?_, huRepCont, huStarRepCont,
    ?_, ?_, ?_, hRepL2, hStarL2, hRepMem, hStarMem, ?_⟩
  · intro T hT
    exact ⟨huRepEvery T hT, huStarRepEvery T hT⟩
  · intro t ht
    exact ⟨hRepAE t ht, hStarAE t ht⟩
  · intro t s ht hs x
    rcases hRepBoundsMono.1 t ht x with ⟨hl₀, hu₀⟩
    rcases hRepBoundsMono.2 t s ht hs x with hinc
    have hu₁ := (hRepBoundsMono.1 (t + s) (by linarith) x).2
    rcases hStarBoundsMono.1 t ht x with ⟨hl₀Star, hu₀Star⟩
    rcases hStarBoundsMono.2 t s ht hs x with hincStar
    have hu₁Star := (hStarBoundsMono.1 (t + s) (by linarith) x).2
    exact ⟨hl₀, hinc, hu₁, hl₀Star, hincStar, hu₁Star⟩
  · intro x
    exact ⟨hRepPoint x, hStarPoint x⟩
  · intro x
    exact ⟨hRepRange x |>.1, hRepRange x |>.2, hStarRange x |>.1, hStarRange x |>.2⟩



end GKEK.Internal.Capacity

end
