/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqWeightedControl

/-!
# Weighted kinetic control
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Wells

/-- The weighted kinetic control estimate (Proposition (prop:weighted-control)), provided by the
global estimate for its displayed bound (equation (eq:weighted-control)). -/
theorem weighted_control {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam R η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hR : max (U q_a) (U q_b) < R)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hAball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hBball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (u r : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d),
        MemLp u 2 (GKEK.gibbs U ε) → MemLp G 2 (GKEK.gibbs U ε) →
        MemLp r 2 (GKEK.gibbs U ε) → GKEK.HasWeakMomentumGradientOn Set.univ u G →
        GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r →
        ∫ x, u x ^ 2 ∂GKEK.gibbs U ε ≤
          Cη * Real.exp (η / ε) *
            (∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε +
              ∫ x, r x ^ 2 ∂GKEK.gibbs U ε +
              ∫ x in interior A.1 ∪ interior B.1, u x ^ 2 ∂GKEK.gibbs U ε) +
            ∫ x in {x | R ≤ GKEK.ham U x}, u x ^ 2 ∂GKEK.gibbs U ε := by
  exact weighted_control_global hd U hU_lip hU_nonneg hU_confined q_a q_b hStanding
    γ lam R η hγ hη hlam hR A B hAB r_a r_b hra hrb hAball hBball hAwell hBwell

end GKEK.Internal.Wells
