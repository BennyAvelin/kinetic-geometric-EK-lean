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
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Frozen.Thm.Provider.example_cusp_1d

/-!
# FROZEN: `GKEK.example_cusp_1d` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, sh:subsec:examples (1-D example (|q|-1)^2) (line 2584).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **1-D cusp example.** The standing assumptions hold with minima `∓1`, the communication
height is `1`, the cusp hypotheses of `thm:ek-cusp` hold, `𝓖^C_ε(A,B) ≃ ε e^{-1/ε}`, and
`T_ε(x_a) ≃ √2 π e^{1/ε}` for every admissible `B`, level, friction and `A ⊆ V₀`, uniformly on
`V₀`. -/
theorem example_cusp_1d (hd : Module.finrank ℝ (Pos 1) = (1 - 1) + 1) :
    Standing cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) ∧
    Raw.commHeight cusp1dU (Phase.mk (EuclideanSpace.single 0 (-1)) 0)
        (Phase.mk (EuclideanSpace.single 0 1) 0) = 1 ∧
    CuspSaddle hd cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) ∧
    ∀ B : Set (Phase 1), ∃ V₀ ∈ 𝓝 (Phase.mk (EuclideanSpace.single 0 (-1)) 0),
      ∀ lam : ℝ, IsLevel cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam →
      IsTerminal cusp1dU lam (EuclideanSpace.single 0 1) B →
      ∀ γ > 0, ∀ A ⊆ V₀, IsTerminal cusp1dU lam (EuclideanSpace.single 0 (-1)) A →
      ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution cusp1dU γ ε B k (w ε k)) →
        ((fun ε => (capCusp hd cusp1dU A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * Real.exp (-1 / ε)) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk (EuclideanSpace.single 0 (-1)) 0)).toReal)
          ~[𝓝[>] (0 : ℝ)] fun ε => Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) ∧
        ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
          |(Raw.hitTime (w ε) x).toReal / (Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) - 1| ≤ η := by
  exact GKEK.Internal.example_cusp_1d hd

end GKEK

end
