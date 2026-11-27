/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
public import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacity
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification

/-! # Common boundary source mass (equation (eq:ek-source-mass)) -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Assembly

private theorem ekSourceMassIsClosed {d : ℕ} {A : Set (GKEK.Phase d)}
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) : IsClosed A := by
  obtain ⟨Ω, hΩ, hEq⟩ := hA
  rw [hEq]
  exact isClosed_closure

private theorem ekSourceMassFrontierSubset {d : ℕ} {A : Set (GKEK.Phase d)}
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) : frontier A ⊆ A :=
  frontier_subset_closure.trans (ekSourceMassIsClosed hA).closure_eq.le

private theorem ekSourceMassIntegralOne {d : ℕ} (ν : Measure (GKEK.Phase d))
    [IsFiniteMeasure ν] (S : Set (GKEK.Phase d)) (hS : ν Sᶜ = 0)
    (f : GKEK.Phase d → ℝ) (hf : ∀ x ∈ S, f x = 1) :
    ∫ x, f x ∂ν = (ν S).toReal := by
  have hae : f =ᵐ[ν] fun _ => (1 : ℝ) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
    exact hf x (by simpa using hx)
  rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one, measureReal_def,
    measure_congr (ae_eq_univ.mpr hS)]

private theorem ekSourceMassIntegralZero {d : ℕ} (ν : Measure (GKEK.Phase d))
    (S : Set (GKEK.Phase d)) (hS : ν Sᶜ = 0) (f : GKEK.Phase d → ℝ)
    (hf : ∀ x ∈ S, f x = 0) : ∫ x, f x ∂ν = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hS] with x hx
  exact hf x (by simpa using hx)

private theorem ekSourceMassToRealEq {d : ℕ} (μ ν : Measure (GKEK.Phase d))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : Set (GKEK.Phase d))
    (h : (μ S).toReal = (ν S).toReal) : μ S = ν S := by
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp h

/-- Equation (eq:ek-source-mass). The forward and adjoint weighted source identities have the same
mass on `∂A`, which is the common equilibrium boundary mass. -/
theorem sourceMassCommon {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A)
    (hB : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B) (hAB : Disjoint A B)
    (hAwell : A ⊆ GKEK.well U lam (GKEK.Phase.mk qa 0))
    (hBwell : B ⊆ GKEK.well U lam (GKEK.Phase.mk qb 0))
    (hAball : ∃ r > 0, Metric.ball (GKEK.Phase.mk qa 0) r ⊆ A)
    (hBball : ∃ r > 0, Metric.ball (GKEK.Phase.mk qb 0) r ⊆ B)
    (μA μB ηA ηB : Measure (GKEK.Phase d))
    (hfinite : IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB)
    (hsupport : μA ((frontier A)ᶜ) = 0 ∧ ηA ((frontier A)ᶜ) = 0 ∧
      μB ((frontier B)ᶜ) = 0 ∧ ηB ((frontier B)ᶜ) = 0)
    (hforward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) φ =
          (∫ x, φ x ∂μA) - ∫ x, φ x ∂μB)
    (hadjoint : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) φ =
          (∫ x, φ x ∂ηA) - ∫ x, φ x ∂ηB) :
    GKEK.Internal.Assembly.sourceCapacityMass A ηA = μA (frontier A) := by
  have hd : 1 ≤ d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hd0 : 0 < d := by omega
  have hqaMin : IsLocalMin U qa := by
    change qa ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hU.minima]
    simp
  have hqbMin : IsLocalMin U qb := by
    change qb ∈ {q : GKEK.Pos d | IsLocalMin U q}
    rw [hU.minima]
    simp
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hq' : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      change q ∈ {q : GKEK.Pos d | IsLocalMin U q} at hq
      rw [hU.minima] at hq
      exact hq
    simpa using hq'
  obtain ⟨c, hc, C, hconf⟩ := hU.coercive
  have hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, max C 0, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ max C 0 := le_max_left _ _
    linarith [hconf q]
  have hUconfined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, hc, C, hC, hconf⟩ := hUconf
    exact ⟨c, C, hc, hC, hconf⟩
  obtain ⟨rA, hrA, hAball'⟩ := hAball
  obtain ⟨rB, hrB, hBball'⟩ := hBball
  let A' : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨A, hA⟩
  let B' : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D} := ⟨B, hB⟩
  obtain ⟨f, hf, _⟩ := GKEK.Internal.Capacity.kineticSelectedFamily
    hd U hU.lip hU.nonneg hUconf γ ε hγ hε A' B' hAB
  have hfC2 : GKEK.Internal.Capacity.IsKineticBoundaryC2Lifting A B f := by
    rcases hf with ⟨hfTest, hLift⟩
    refine ⟨⟨hfTest.1.of_le (by norm_num), hfTest.2⟩, hLift⟩
  rcases GKEK.Internal.Capacity.kineticWeakCapacity hd U hU.lip hU.nonneg hUconf
      γ ε hγ hε A' B' hAB with ⟨hkWeak, hkStarWeak, _, _, hweak⟩
  rcases hweak with ⟨hstationary, _, _, _, _, _, _, hweakTime⟩
  rcases hweakTime with ⟨_, _, _, _, _, hweakHard⟩
  rcases hweakHard with ⟨hInfWeak, hStarInfWeak, _, _, _, _, hweakTail⟩
  rcases hweakTail with ⟨_, _, _, _, _, _, _, _, _, _, hpointWeak,
    _, _, _, _, _, _, _, _, hholderWeak, hcapMeasures⟩
  rcases hcapMeasures with
    ⟨μAcap, μBcap, ηAcap, ηBcap, hfiniteAcap, hfiniteBcap, hfiniteηAcap, hfiniteηBcap,
      -, -, -, -, -, -, -, -, hfrontAcap, hfrontBcap, hfrontηAcap, hfrontηBcap,
      hpairFcap, hpairStarCap, hmassCap, hcapRest⟩
  rcases hcapRest with ⟨hliftMassCap, _, _⟩
  have hselF := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    hd0 U hU.lip hU.nonneg hUconfined qa qb hqaMin hqbMin hU.ne hminima γ ε lam rA rB
    hγ hε hrA hrB A' B' hAB hAball' hBball' hAwell hBwell .forward hkWeak hInfWeak
    (fun k => (hstationary k).1) (fun x => (hpointWeak x).1)
  have hselStar := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    hd0 U hU.lip hU.nonneg hUconfined qa qb hqaMin hqbMin hU.ne hminima γ ε lam rA rB
    hγ hε hrA hrB A' B' hAB hAball' hBball' hAwell hBwell .adjoint hkStarWeak hStarInfWeak
    (fun k => (hstationary k).2) (fun x => (hpointWeak x).2)
  rcases hfinite with ⟨hfiniteμA, hfiniteμB, hfiniteηA, hfiniteηB⟩
  rcases hsupport with ⟨hsuppμA, hsuppηA, hsuppμB, hsuppηB⟩
  rcases hf with ⟨hfTest, OA, OB, hOA, hOB, hAOA, hBOB, hOAB, hfA, hfB⟩
  have hfrontA : frontier A ⊆ A := ekSourceMassFrontierSubset hA
  have hfrontB : frontier B ⊆ B := ekSourceMassFrontierSubset hB
  have hμAone : ∫ x, f x ∂μA = (μA (frontier A)).toReal :=
    @ekSourceMassIntegralOne d μA hfiniteμA (frontier A) hsuppμA f
      (fun x hx => hfA x (hAOA (hfrontA hx)))
  have hηAone : ∫ x, f x ∂ηA = (ηA (frontier A)).toReal :=
    @ekSourceMassIntegralOne d ηA hfiniteηA (frontier A) hsuppηA f
      (fun x hx => hfA x (hAOA (hfrontA hx)))
  have hμBzero : ∫ x, f x ∂μB = 0 :=
    ekSourceMassIntegralZero μB (frontier B) hsuppμB f
      (fun x hx => hfB x (hBOB (hfrontB hx)))
  have hηBzero : ∫ x, f x ∂ηB = 0 :=
    ekSourceMassIntegralZero ηB (frontier B) hsuppηB f
      (fun x hx => hfB x (hBOB (hfrontB hx)))
  have hgivenF : (μA (frontier A)).toReal =
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) f := by
    have heq := hforward f hfTest
    rw [hμBzero, sub_zero] at heq
    rw [← hμAone]
    exact heq.symm
  have hgivenStar : (ηA (frontier A)).toReal =
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) f := by
    have heq := hadjoint f hfTest
    rw [hηBzero, sub_zero] at heq
    rw [← hηAone]
    exact heq.symm
  have hmassReal : (μA (frontier A)).toReal = (ηA (frontier A)).toReal := by
    calc
      (μA (frontier A)).toReal =
          GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
            (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) f := hgivenF
      _ = GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε hInfWeak f := by
        rw [show GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hInfWeak
          from funext hselF]
      _ = ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A μAcap) :=
        (hliftMassCap f hfC2).1.symm
      _ = ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A ηAcap) :=
        congrArg ENNReal.toReal hmassCap
      _ = GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStarInfWeak f :=
        (hliftMassCap f hfC2).2
      _ = GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
            (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) f := by
        rw [show GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B = hStarInfWeak
          from funext hselStar.1]
      _ = (ηA (frontier A)).toReal := hgivenStar.symm
  have hmass : ηA (frontier A) = μA (frontier A) :=
    @ekSourceMassToRealEq d ηA μA hfiniteηA hfiniteμA (frontier A) hmassReal.symm
  simpa [GKEK.Internal.Assembly.sourceCapacityMass] using hmass

end GKEK.Internal.Assembly

end
