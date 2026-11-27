/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkPenaltyTruncatedPoisson
public import GeometricKineticEK.Helper.Assembly.EqEkPenaltyFiniteTime

/-! # Finite-time finite-penalty duality -/

@[expose] public section

open GKEK Set MeasureTheory

namespace GKEK.Internal.Assembly

/-- Proposition (prop:ek-penalty-finite-time): combine the finite-time truncated Poisson equation
and the finite-penalty averaging identity for the same occupation integral. -/
theorem penaltyFiniteTimeProposition {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (k T : ℝ) (hk : 0 < k) (hT : 0 < T)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    let u := GKEK.Internal.Assembly.killedTimeIntegral (w ε k) T
    let G : GKEK.Phase d → GKEK.Pos d := fun x =>
      ∫ t in Set.Icc (0 : ℝ) T, Classical.choose hw.grad t x
    (∀ x, 0 ≤ u x ∧ u x ≤ T) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
      MemLp G 2 (GKEK.gibbs U ε) ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u
        (fun x => (Bᶜ).indicator (fun _ => 1) x - w ε k T x -
          B.indicator (fun _ => k * u x) x) ∧
      ∫ x, u x ∂GKEK.Internal.Assembly.killedPenaltyMeasure U ε k A
        (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B) =
        ∫ x, GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B x *
          ((Bᶜ).indicator (fun _ => 1) x - w ε k T x) ∂GKEK.gibbs U ε := by
  have hPoisson := penaltyTruncatedPoisson U qa qb hU γ hγ lam hlevel B hB ε hε
    w k hk T hT hw
  have hDual := penaltyFiniteTime U qa qb hU γ ε hγ hε lam hlevel A B hA hB
    k T hk hT w hw
  dsimp only at hPoisson hDual ⊢
  exact ⟨hPoisson.1, hPoisson.2.1, hPoisson.2.2.1, hPoisson.2.2.2, hDual⟩

end GKEK.Internal.Assembly

end
