/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Thm.Provider.penalized_exists

/-!
# FROZEN: `GKEK.penalized_exists` (SEALED)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, ca:lem:pde-kinetic-evolution (existence) (line 3179).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- **Existence of the penalized solutions** (part of `ca:lem:pde-kinetic-evolution`), stated
separately so that the main theorems are not vacuous. Only the standing regularity and
confinement are assumed; `B` is any Borel set. -/
theorem penalized_exists (d : ℕ) (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (U : Pos d → ℝ)
    (hlip : LocallyLipschitz U) (hnn : ∀ q, 0 ≤ U q)
    (hcoer : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (Phase d)) (hB : MeasurableSet B) :
    ∃ w : ℝ → ℝ → ℝ → Phase d → ℝ, ∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k) := by
  exact GKEK.Internal.penalized_exists d hd0 γ hγ U hlip hnn hcoer B hB

end GKEK

end
