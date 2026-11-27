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
public import GeometricKineticEK.Frozen.Defs.well
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid

/-!
# FROZEN: `GKEK.IsTerminal` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:terminals (line 138).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- `A` is an admissible terminal at `q₀` for the level `λ` (eq:terminals): a positively tilted
closed ellipsoid centered at `(q₀, 0)` contained in the well `K(λ)` of `(q₀, 0)`. -/
def IsTerminal (U : Pos d → ℝ) (lam : ℝ) (q₀ : Pos d) (A : Set (Phase d)) : Prop :=
  (∃ θ r, 0 < θ ∧ 0 < r ∧ A = tiltedEllipsoid q₀ θ r) ∧ A ⊆ well U lam (Phase.mk q₀ 0)

end GKEK

end
