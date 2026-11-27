/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence

/-!
# Weighted test approximation and equivalence
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy

/-- Lemma (ca:lem:weighted-tests): weighted tests converge to their limiting tests, and the weighted
and ordinary distributional formulations are equivalent. -/
theorem weightedTests {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) : (∀
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d)), IsOpen D →
    LocallyLipschitzOn (Phase.q '' D) U → ∀ u : Phase d → ℝ, LocallyIntegrableOn u D volume → ∀
    σ : GKEK.SignedRadonMeasureOn D, (GKEK.GibbsWeightedDistributionEquationOn direction D U γ ε
    u σ ↔ GKEK.OrdinaryDistributionEquationOn direction D U γ ε u σ) ∧ (∀ kind,
    GKEK.GibbsWeightedDistributionInequalityOn kind direction D U γ ε u σ ↔
    GKEK.OrdinaryDistributionInequalityOn kind direction D U γ ε u σ)) ∧ (∀ (direction :
    GKEK.KineticOperatorDirection) (D : Set (ℝ × Phase d)), IsOpen D → LocallyLipschitzOn
    (Phase.q '' (Prod.snd '' D)) U → ∀ u : ℝ × Phase d → ℝ, LocallyIntegrableOn u D (volume.prod
    volume) → ∀ σ : GKEK.SignedRadonMeasureOn D,
    (GKEK.GibbsWeightedParabolicDistributionEquationOn direction D U γ ε u σ ↔
    GKEK.OrdinaryParabolicDistributionEquationOn direction D U γ ε u σ) ∧ (∀ kind,
    GKEK.GibbsWeightedParabolicDistributionInequalityOn kind direction D U γ ε u σ ↔
    GKEK.OrdinaryParabolicDistributionInequalityOn kind direction D U γ ε u σ)) ∧ (∀ T : ℝ, 0 <
    T → LocallyLipschitz U → ∀ (direction : GKEK.KineticOperatorDirection) (f : Phase d → ℝ) (g
    : ℝ × Phase d → ℝ) (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ), LocallyIntegrableOn f Set.univ
    (GKEK.gibbs U ε) → LocallyIntegrableOn g (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U
    ε)) → LocallyIntegrableOn (fun z => κ z.2 * u z.1 z.2) (Icc 0 T ×ˢ Set.univ) (volume.prod
    (GKEK.gibbs U ε)) → LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ)
    (volume.prod (GKEK.gibbs U ε)) → (GKEK.KineticCauchyWeakForm direction U γ ε T f g κ u ↔
    GKEK.OrdinaryKineticCauchyWeakForm direction U γ ε T f g κ u)) ∧ (∀ T : ℝ, 0 < T →
    LocallyLipschitz U → ∀ f r u, LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) →
    LocallyIntegrableOn r (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U ε)) →
    LocallyIntegrableOn (Function.uncurry u) (Icc 0 T ×ˢ Set.univ) (volume.prod (GKEK.gibbs U
    ε)) → (GKEK.LionsWeakFormR U γ ε T f r u ↔ GKEK.OrdinaryLionsWeakFormR U γ ε T f r u)) ∧ (∀
    (D : Set (Phase d)) (_hD : IsOpen D) (K : Set (Phase d)) (_hK : IsCompact K)
    (_hKD : K ⊆ D)
    (_hLip : LocallyLipschitzOn (Phase.q '' D) U) (ϑ : Pos d → ℝ) (_hϑ : ContDiff ℝ ∞ ϑ ∧
    HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧ (∀ q, ϑ (-q) = ϑ q) ∧ (tsupport ϑ ⊆ Metric.closedBall
    0 1) ∧ (∫ q, ϑ q ∂volume = 1)) (φ : Phase d → ℝ) (_hφ : GKEK.IsPhaseC2Test φ) (_hφsupport :
    tsupport φ ⊆ D) (sign : GKEK.GibbsTestSign),
    let Uj : ℕ → Pos d → ℝ := fun j => smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩;
    let vj : ℕ → Phase d → ℝ := fun j x => GKEK.GibbsWeightedPhaseTest (Uj j) ε sign φ x;
    let v : Phase d → ℝ := fun x => φ x * Real.exp (sign.exponent * ham U x / ε);
    ∃ N : ℕ, (∀ j ≥ N, ContDiff ℝ 2 (vj j) ∧
    HasCompactSupport (vj j) ∧ tsupport (vj j) ⊆ tsupport φ) ∧ UniformlyConverges vj v ∧ (∀ i :
    Fin d, UniformlyConverges (fun j x => GKEK.phaseMomentumPartial (vj j) i x) (fun x =>
    GKEK.phaseMomentumPartial v i x)) ∧ (∀ i j : Fin d, UniformlyConverges (fun n x =>
    GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial (vj n) i) j x) (fun x =>
    GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x)) ∧ (∀ i : Fin d, ∀ η : ℝ≥0∞,
    0 < η → ∃ N, ∀ j ≥ N, eLpNorm (fun x => GKEK.phaseMomentumPartial (vj j) i x -
    GKEK.phaseMomentumPartial v i x) 2 (volume.restrict K) < η) ∧ (∀ i j : Fin d, ∀ η : ℝ≥0∞, 0
    < η → ∃ N, ∀ n ≥ N, eLpNorm (fun x => GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial
    (vj n) i) j x - GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial v i) j x) 2
    (volume.restrict K) < η) ∧ (∃ C : ℝ, 0 ≤ C ∧ ∀ j ≥ N, ∀ x, x ∈ K → ‖GKEK.gradQ (fun z => (vj
    j) z.2) (0,x)‖ ≤ C) ∧ (∃ G : Phase d → Pos d, HasWeakPositionGradientOn D v G ∧ ∀ r : ℝ≥0∞,
    1 ≤ r → r < ⊤ → Tendsto (fun j : ℕ => eLpNorm (fun x => GKEK.gradQ (fun z => (vj j) z.2)
    (0,x) - G x) r (volume.restrict K)) atTop (𝓝 0))) := by
  rcases weightedTestsEquivalence U γ ε hγ hε with
    ⟨hphase, hparabolic, hcauchy, hlions⟩
  refine ⟨hphase, hparabolic, hcauchy, hlions, ?_⟩
  intro D hD K hK hKD hLip ϑ hϑ φ hφ hφsupport sign
  exact weightedTestsConvergence U ε hε D hD K hK hKD hLip ϑ hϑ φ hφ hφsupport sign

end GKEK.Internal.Cauchy

end
