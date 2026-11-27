/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# FROZEN: `GKEK.well` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:communication-height (K_a(lambda)) (line 134).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- The well `K(λ)`: the connected component of `{𝓗 ≤ λ}` containing `x`. -/
def well (U : Pos d → ℝ) (lam : ℝ) (x : Phase d) : Set (Phase d) :=
  connectedComponentIn {y | ham U y ≤ lam} x

end GKEK

end
