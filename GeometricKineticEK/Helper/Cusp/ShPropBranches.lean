/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShPropBranchesPositiveLimit
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesReflectedLimit

/-! # Two uniform thermal branch limits

Proposition (sh:prop:branches): the positive and the negative thermal branch suprema tend to zero.
The result is assembled from the two producers `cuspPositiveBranchLimit` (the positive limit step in
the proof of Proposition (sh:prop:branches)) and `cuspReflectedBranchLimit` (the reflected limit
step in the proof of Proposition (sh:prop:branches)), which both refer to the same Wells selector
`selectedForwardPotential`. -/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Cusp

/-- Proposition (sh:prop:branches): for the Wells selector
`h_ε = selectedForwardPotential U γ ε A B` and every fixed `P > 0`, `0 ≤ T < ∞`, the two suprema of
`h_ε` over the positive and negative entrance sections `q₁ = 0`, `p₁ = ±√ε P`, `Q ≤ T ε` of the
transverse region tend to zero as `ε ↓ 0`. Continuity and the range `[0, 1]` of `h_ε` at every
positive temperature are included. No uniformity in `P` or `T` is asserted.

The positive limit is `cuspPositiveBranchLimit`; the negative limit is the second conjunct of
`cuspReflectedBranchLimit`, applied to the same selector. -/
theorem cuspTwoBranchLimits {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hsharp : CuspSharpProfile geo.unstable) (hstand : GKEK.Standing U qa qb) (lam : ℝ)
    (hlam : lam < geo.height) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hlevel : GKEK.IsLevel U qa qb lam)
    (hAB : Disjoint A B) (γ : ℝ) (hγ : 0 < γ)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) :
    (∀ ε, 0 < ε → Continuous (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      (∀ x, 0 ≤ GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∧
        GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ≤ 1)) ∧
    ∀ P T, 0 < P → 0 ≤ T →
      Filter.Tendsto (fun ε => cuspPositiveBranchSup geo.chart
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
        {y | geo.transverse y < geo.saddleRadius}
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) ∧
      Filter.Tendsto (fun ε => cuspNegativeBranchSup geo.chart
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
        {y | geo.transverse y < geo.saddleRadius}
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy ε P T)
        (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  obtain ⟨hglob, hpos⟩ := cuspPositiveBranchLimit hd U qa qb geo hsharp hstand lam hlam A B hA hB
    hlevel hAB γ hγ force
  obtain ⟨-, hneg⟩ := cuspReflectedBranchLimit hd U qa qb geo hsharp hstand lam hlam A B hA hB
    hlevel hAB γ hγ force
  exact ⟨hglob, fun P T hP hT => ⟨hpos P T hP hT, (hneg P T hP hT).2⟩⟩

end GKEK.Internal.Cusp

end
