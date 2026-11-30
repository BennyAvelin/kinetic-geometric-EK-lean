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

/-!
# Comparator challenge for `GKEK.quadratic_saddle_det`

Source `prop:ek-quadratic (eq:ek-quadratic-determinant)` in `manuscript/manuscript.tex`.

The statement and its context are copied from
`GeometricKineticEK/Frozen/Thm/quadratic_saddle_det.lean`.
The imports give the frozen definitions used by the statement. The proof is the single
intentional `sorry` of this file.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

theorem quadratic_saddle_det (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (A : Matrix (Fin d) (Fin d) ℝ)
    (lam1 : ℝ) (e : Pos d) (hA : MorseIndexOne A lam1 e)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (hE : ∀ y, inner ℝ (qsNormal γ lam1 e) (E y) = 0) :
    (qsTransverseMatrix A E).PosDef ∧
      (qsTransverseMatrix A E).det = qsDiff γ lam1 / qsRate γ lam1 * |A.det| := by
  sorry

end GKEK

end
