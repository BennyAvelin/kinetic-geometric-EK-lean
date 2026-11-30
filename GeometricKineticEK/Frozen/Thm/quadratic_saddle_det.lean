/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.qsTransverseMatrix
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Frozen.Thm.Provider.quadratic_saddle_det

/-!
# FROZEN: `GKEK.quadratic_saddle_det` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, prop:ek-quadratic (eq:ek-quadratic-determinant) (line 2692).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **prop:ek-quadratic, first claim** (eq:ek-quadratic-determinant): `B_* = EᵀD_*E` is positive
definite and `det B_* = (a/μ)|det A_*|`. -/
theorem quadratic_saddle_det (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (A : Matrix (Fin d) (Fin d) ℝ)
    (lam1 : ℝ) (e : Pos d) (hA : MorseIndexOne A lam1 e)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (hE : ∀ y, inner ℝ (qsNormal γ lam1 e) (E y) = 0) :
    (qsTransverseMatrix A E).PosDef ∧
      (qsTransverseMatrix A E).det = qsDiff γ lam1 / qsRate γ lam1 * |A.det| := by
  exact GKEK.Internal.quadratic_saddle_det hd0 γ hγ A lam1 e hA E hE

end GKEK

end
