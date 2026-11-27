/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

import GeometricKineticEK.Helper.Capacity.CaLemKineticSelectedFamily
import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityGradientAndAeValues
import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityUniqueMeasureLimits
import GeometricKineticEK.Helper.Capacity.CaLemKineticWeakCapacityBoundarySupport
import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # Equilibrium source equations on the boundaries

Equation (ca:eq:kinetic-equilibrium).

One shared selected family of finite-penalty potentials is taken from the selected family step in
the proof of Lemma (ca:lem:kinetic-weak-capacity). The gradient and terminal-value properties of its
hard limits come from the gradient and a.e. values step in the proof of Lemma
(ca:lem:kinetic-weak-capacity); the four limit measures, their continuous-test convergence and the
two weighted source equations come from the unique measure limits step in the proof of Lemma
(ca:lem:kinetic-weak-capacity) (the measure subsequences step in the proof of Lemma
(ca:lem:kinetic-weak-capacity) and the signed weak equations of equation
(ca:eq:kinetic-distribution-convention)); and the boundary support step in the proof of Lemma
(ca:lem:kinetic-weak-capacity) shows that the four measures are carried by the frontiers of `A` and
`B`. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Manifold

namespace GKEK.Internal.Capacity

private theorem kineticEquilibriumGibbsFinite {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q) (hd : 1 ≤ d)
    (ε : ℝ) (hε : 0 < ε) : IsFiniteMeasure (GKEK.gibbs U ε) := by
  obtain ⟨c, hc, C₀, hC₀, hconf⟩ := hUconf
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, C₀, hc, hC₀, hconf⟩
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using
    (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hUlip hU0 hConf).1

private theorem kineticEquilibriumMemLp {d : ℕ} (μ : Measure (GKEK.Phase d)) [IsFiniteMeasure μ]
    (f : C(GKEK.Phase d, ℝ)) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : MemLp f (2 : ℝ≥0∞) μ := by
  refine MemLp.of_bound f.continuous.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hf x).1]
  exact (hf x).2

/-- Equation (ca:eq:kinetic-equilibrium): for every `ε > 0` the equilibrium potentials `h` and
`hStar` of one shared selected finite-penalty family (with Gibbs-`L²` gradients and terminal values)
satisfy the weighted source equations `-ρ_ε L_ε h = μ_A - μ_B` and `-ρ_ε L_ε^* h^* = η_A - η_B`
against all compactly supported smooth phase tests, with finite nonnegative measures that are the
weak limits of the finite-penalty soft measures and are carried by `∂A`, `∂B`. -/
theorem kineticEquilibrium {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (A B : {D : Set (GKEK.Phase d) //
    GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) : ∃ hk
    hkStar : {r : ℝ // 0 < r} → {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}, ∃ Gk GStarK :
    {r : ℝ // 0 < r} → GKEK.Phase d → GKEK.Pos d, ∃ h hStar : GKEK.Phase d → ℝ, ∃ G GStar :
    GKEK.Phase d → GKEK.Pos d, ∃ μA μB ηA ηB : Measure (GKEK.Phase d), (∀ k,
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1 (fun x => k.1 *
    A.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ =>
    (1:ℝ)) x * (hk k).1 x) ∧ GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hkStar
    k).1 (fun x => k.1 * A.1.indicator (fun _ => (1:ℝ)) x - k.1 * (interior A.1 ∪ interior
    B.1).indicator (fun _ => (1:ℝ)) x * (hkStar k).1 x)) ∧ (∀ k, GKEK.HasWeakMomentumGradientOn
    Set.univ (hk k).1 (Gk k) ∧ MemLp (Gk k) (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
    GKEK.HasWeakMomentumGradientOn Set.univ (hkStar k).1 (GStarK k) ∧ MemLp (GStarK k) (2 : ℝ≥0∞)
    (GKEK.gibbs U ε)) ∧ (∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x)) ∧ Tendsto (fun k =>
    (hkStar k).1 x) atTop (𝓝 (hStar x))) ∧ Tendsto (fun k => ∫ x, ((hk k).1 x - h x)^2 ∂GKEK.gibbs
    U ε) atTop (𝓝 0) ∧ Tendsto (fun k => ∫ x, ((hkStar k).1 x - hStar x)^2 ∂GKEK.gibbs U ε) atTop
    (𝓝 0) ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ hStar x ∧ hStar x ≤ 1) ∧ MemLp h (2 : ℝ≥0∞) (GKEK.gibbs
    U ε) ∧ MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ GKEK.HasWeakMomentumGradientOn Set.univ h G ∧
    GKEK.HasWeakMomentumGradientOn Set.univ hStar GStar ∧ MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
    MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧ (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A.1 → h x = 1) ∧
    (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior B.1 → h x = 0) ∧ (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior A.1 →
    hStar x = 1) ∧ (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ interior B.1 → hStar x = 0) ∧ (∃ Cε : ℝ, 0 ≤ Cε ∧ ∀
    k, GKEK.kineticEnergy U γ ε (Gk k) + k.1 * (∫ x in A.1, (1 - (hk k).1 x)^2 ∂GKEK.gibbs U ε) +
    k.1 * (∫ x in B.1, ((hk k).1 x)^2 ∂GKEK.gibbs U ε) ≤ Cε ∧ GKEK.kineticEnergy U γ ε (GStarK k)
    + k.1 * (∫ x in A.1, (1 - (hkStar k).1 x)^2 ∂GKEK.gibbs U ε) + k.1 * (∫ x in B.1, ((hkStar
    k).1 x)^2 ∂GKEK.gibbs U ε) ≤ Cε) ∧ (∃ M : ℝ, 0 ≤ M ∧ ∀ k,
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k)
    (hkStar k)).1 Set.univ ≤ ENNReal.ofReal M ∧ (GKEK.Internal.Capacity.kineticSoftMeasures hd U
    hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.1 Set.univ ≤ ENNReal.ofReal M ∧
    (GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k)
    (hkStar k)).2.2.1 Set.univ ≤ ENNReal.ofReal M ∧ (GKEK.Internal.Capacity.kineticSoftMeasures hd
    U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.2 Set.univ ≤ ENNReal.ofReal M) ∧
    IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧ IsFiniteMeasure ηB ∧ μA A.1ᶜ =
    0 ∧ μB B.1ᶜ = 0 ∧ ηA A.1ᶜ = 0 ∧ ηB B.1ᶜ = 0 ∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f →
    Tendsto (fun k => ∫ x, f x ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
    γ hγ ε hε A B hAB k (hk k) (hkStar k)).1) atTop (𝓝 (∫ x, f x ∂μA))) ∧ (∀ (f : GKEK.Phase d →
    ℝ), Continuous f → Tendsto (fun k => ∫ x, f x ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd
    U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.1) atTop (𝓝 (∫ x, f x ∂μB))) ∧ (∀
    (f : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun k => ∫ x, f x
    ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB k (hk k)
    (hkStar k)).2.2.1) atTop (𝓝 (∫ x, f x ∂ηA))) ∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f →
    Tendsto (fun k => ∫ x, f x ∂(GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
    γ hγ ε hε A B hAB k (hk k) (hkStar k)).2.2.2) atTop (𝓝 (∫ x, f x ∂ηB))) ∧ (∀ φ,
    GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ = ∫ x, φ x
    ∂μA - ∫ x, φ x ∂μB) ∧ (∀ φ, GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing .adjoint
    Set.univ U γ ε hStar φ = ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB) ∧ μA (frontier A.1)ᶜ = 0 ∧ μB (frontier
    B.1)ᶜ = 0 ∧ ηA (frontier A.1)ᶜ = 0 ∧ ηB (frontier B.1)ᶜ = 0 := by
  classical
  have hfin := kineticEquilibriumGibbsFinite U hUlip hU0 hUconf hd ε hε
  obtain ⟨f, -, -, hk, hkStar, Gk, GStarK, u, uStar, h, hStar, -, -, heq, hgrad, -, -, hpt, hL2,
    hL2Star, hmemh, hmemhStar, ⟨Cε, hCε0, hen⟩, ⟨M, hM0, hM⟩⟩ :=
    kineticSelectedFamily hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
  have hrateMem : ∀ k, MemLp (hk k).1 (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
      MemLp (hkStar k).1 (2 : ℝ≥0∞) (GKEK.gibbs U ε) := fun k =>
    ⟨kineticEquilibriumMemLp _ _ (hk k).2, kineticEquilibriumMemLp _ _ (hkStar k).2⟩
  obtain ⟨G, GStar, hG, hGStar, hGm, hGStarm, -, -, hAh, hBh, hAhS, hBhS⟩ :=
    kineticWeakCapacityGradientAndAEValues hd U hUlip hU0 hUconf γ ε hγ hε A B hAB
      (fun k => (hk k).1) (fun k => (hkStar k).1) Gk GStarK (fun k => ⟨(hgrad k).1, (hgrad k).2.1⟩)
      (fun k => ⟨(hgrad k).2.2.1, (hgrad k).2.2.2⟩) hrateMem Cε hCε0 hen h hStar
      ⟨hmemh, hmemhStar⟩ ⟨hL2, hL2Star⟩
  obtain ⟨μA, μB, ηA, ηB, hfμA, hfμB, hfηA, hfηB, cA, cB, cAS, cBS, tA, tB, tAS, tBS, hE, hES⟩ :=
    kineticWeakCapacityUniqueMeasureLimits hd U hUlip hU0 hUconf γ ε hγ hε A B hAB hk hkStar h hStar
      ⟨hmemh, hmemhStar⟩ hpt ⟨hL2, hL2Star⟩ heq ⟨M, hM0, hM⟩
  have hbd : ∀ x, 0 ≤ h x ∧ h x ≤ 1 ∧ 0 ≤ hStar x ∧ hStar x ≤ 1 := by
    intro x
    obtain ⟨h1, h2⟩ := hpt x
    refine ⟨ge_of_tendsto' h1 fun k => ((hk k).2 x).1, le_of_tendsto' h1 fun k => ((hk k).2 x).2,
      ge_of_tendsto' h2 fun k => ((hkStar k).2 x).1, le_of_tendsto' h2 fun k => ((hkStar k).2 x).2⟩
  obtain ⟨sA, sB, sAS, sBS⟩ := kineticWeakCapacityBoundarySupport U hUlip hU0 hUconf ε γ hε hγ A B
    hAB μA μB ηA ηB ⟨hfμA, hfμB, hfηA, hfηB⟩ ⟨cA, cB, cAS, cBS⟩ h hStar
    ⟨hAh, hBh, hAhS, hBhS⟩ hE hES
  exact ⟨hk, hkStar, Gk, GStarK, h, hStar, G, GStar, μA, μB, ηA, ηB, heq, hgrad, hpt, hL2,
    hL2Star, hbd, hmemh, hmemhStar, hG, hGStar, hGm, hGStarm, hAh, hBh, hAhS, hBhS,
    ⟨Cε, hCε0, hen⟩, ⟨M, hM0, hM⟩, hfμA, hfμB, hfηA, hfηB, cA, cB, cAS, cBS, tA, tB, tAS, tBS,
    hE, hES, sA, sB, sAS, sBS⟩

end GKEK.Internal.Capacity

end
