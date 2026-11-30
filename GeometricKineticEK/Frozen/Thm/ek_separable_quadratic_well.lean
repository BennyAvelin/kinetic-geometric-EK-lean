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
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.CuspSaddleSep
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Frozen.Thm.Provider.ek_separable_quadratic_well

/-!
# FROZEN: `GKEK.ek_separable_quadratic_well` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, cor:ek-quadratic (separable case) (line 2472).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **cor:ek-quadratic, separable cusp case** (hypotheses of thm:ek-separable). -/
theorem ek_separable_quadratic_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0, CuspSaddleSep hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => quadNumer U qa Qa ε / (capCusp hd U A B ε).toReal := by
  exact GKEK.Internal.ek_separable_quadratic_well d hd0 hd U qa qb hU Qa hQa B

end GKEK

end
