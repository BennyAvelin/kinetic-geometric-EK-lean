/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p

/-!
# FROZEN: `GKEK.qsTransverseMatrix` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:ek-quadratic-profiles (line 2683).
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

/-- `B_* = EᵀD_*E` as a matrix in the standard basis of `ℝ^{2d-1}` (eq:ek-quadratic-profiles). -/
def qsTransverseMatrix (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d) :
    Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ :=
  Matrix.of fun i j =>
    WithLp.ofLp (E (EuclideanSpace.single i 1)).q ⬝ᵥ A *ᵥ WithLp.ofLp (E (EuclideanSpace.single j 1)).q
      + inner ℝ (E (EuclideanSpace.single i 1)).p (E (EuclideanSpace.single j 1)).p

end GKEK

end
