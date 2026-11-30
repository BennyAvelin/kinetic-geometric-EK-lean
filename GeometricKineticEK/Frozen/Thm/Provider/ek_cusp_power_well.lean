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
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Frozen.Defs.PowerMin
public import GeometricKineticEK.Frozen.Defs.powerNumer
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkPowerCuspApply

/-!
# Provider for the frozen anchor `GKEK.ek_cusp_power_well`

The provider proves `GKEK.Internal.ek_cusp_power_well` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_cusp_power_well.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

/-- The cusp step in the proof of Corollary (cor:ek-power). The case-specific result is the
fixed-radius application of `GKEK.ek_cusp` and the power numerator asymptotic. -/
theorem ek_cusp_power_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (c β : Fin d → ℝ) (hP : PowerMin U qa c β) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0, CuspSaddle hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => powerNumer U qa c β ε / (capCusp hd U A B ε).toReal := by
  exact GKEK.Internal.Examples.WellMass.corEkPowerCuspApply d hd0 hd U qa qb hU c β hP B

end GKEK.Internal

end
