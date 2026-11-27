/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyFiniteTimeStationaryDuality

/-! # Finite-penalty averaging identity -/

@[expose] public section

open GKEK Set MeasureTheory

namespace GKEK.Internal.Assembly

/-- The finite-time averaging identity in equation (eq:ek-penalty-finite-time). -/
theorem penaltyFiniteTime {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (k T : ℝ) (hk : 0 < k) (hT : 0 < T)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∫ x, GKEK.Internal.Assembly.killedTimeIntegral (w ε k) T x ∂
        GKEK.Internal.Assembly.killedPenaltyMeasure U ε k A
          (GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B) =
      ∫ x, GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A B x *
        ((Bᶜ).indicator (fun _ => 1) x - w ε k T x) ∂GKEK.gibbs U ε := by
  have h := penaltyFiniteTimeStationaryDuality U qa qb hU γ ε hγ hε lam hlevel A B hA hB
    k T hk hT w hw
  dsimp only at h
  linarith

end GKEK.Internal.Assembly

end
