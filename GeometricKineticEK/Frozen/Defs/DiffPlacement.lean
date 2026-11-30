/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.bridge

/-!
# FROZEN: `GKEK.DiffPlacement` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:terminals (diffusive placement) (line 138).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- The terminal placement required after eq:terminals in the diffusive case. -/
def DiffPlacement (U : Pos d → ℝ) (z : Phase d) (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (Hs rs : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (A : Set (Phase d)) :
    Prop :=
  Disjoint A (closure (bridge z P I)) ∧ ∀ x ∈ A, ham U x ≤ Hs - rs

end GKEK

end
