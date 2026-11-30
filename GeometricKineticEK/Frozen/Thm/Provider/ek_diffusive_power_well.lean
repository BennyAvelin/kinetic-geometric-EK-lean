/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.PowerMin
public import GeometricKineticEK.Frozen.Defs.powerNumer
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkPowerDiffusiveApply

/-!
# Provider for the frozen anchor `GKEK.ek_diffusive_power_well`

The provider proves `GKEK.Internal.ek_diffusive_power_well` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_diffusive_power_well.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

noncomputable section

namespace GKEK.Internal

/-- Provider for the diffusive step in the proof of Corollary (cor:ek-power). -/
theorem ek_diffusive_power_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (c β : Fin d → ℝ) (hP : GKEK.PowerMin U qa c β) (B : Set (GKEK.Phase d)) :
    ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), ∀ lam : ℝ, GKEK.IsLevel U qa qb lam →
      GKEK.IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : GKEK.Phase d)
        (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
        (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
        GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
        Disjoint B
          (closure ((fun c => z + P c) ''
            (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
        (∀ x ∈ B, GKEK.ham U x ≤ Hs - rs) →
        ∀ A ⊆ V₀, GKEK.IsTerminal U lam qa A →
          Disjoint A
            (closure ((fun c => z + P c) ''
              (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
          (∀ x ∈ A, GKEK.ham U x ≤ Hs - rs) →
          ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
            (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
            (∀ᶠ ε in 𝓝[>] (0 : ℝ),
              GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ∞) ∧
            (∀ᶠ ε in 𝓝[>] (0 : ℝ),
              0 < GKEK.capDiff hd U P Hs a A B ε ∧
                GKEK.capDiff hd U P Hs a A B ε < ∞) ∧
            (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[
              𝓝[>] (0 : ℝ)]
              (fun ε => GKEK.powerNumer U qa c β ε /
                (GKEK.capDiff hd U P Hs a A B ε).toReal) := by
  exact GKEK.Internal.Examples.WellMass.corEkPowerDiffusiveApply
    d hd0 hd U qa qb hU c β hP B

end GKEK.Internal

end
