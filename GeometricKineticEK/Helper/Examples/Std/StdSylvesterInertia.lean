/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Signature
public import Mathlib.Basic.Real.Basic
public import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Invariance of quadratic-form inertia under congruence
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Std

/-- Congruence by an invertible matrix preserves the
positive and negative indices and the dimension of the radical of a symmetric real quadratic form.
-/
theorem sylvesterInertia {n : ℕ} (D P : Matrix (Fin n) (Fin n) ℝ) (hD : D.IsSymm)
    (hP : IsUnit P.det) :
    sigPos (Matrix.toQuadraticForm' (Matrix.transpose P * D * P)) =
        sigPos (Matrix.toQuadraticForm' D) ∧
      sigNeg (Matrix.toQuadraticForm' (Matrix.transpose P * D * P)) =
        sigNeg (Matrix.toQuadraticForm' D) ∧
      Module.finrank ℝ (Matrix.toQuadraticForm' (Matrix.transpose P * D * P)).radical =
        Module.finrank ℝ (Matrix.toQuadraticForm' D).radical := by
  have hEqT :
      QuadraticMap.Equivalent
        (Matrix.toQuadraticForm' (Matrix.transpose P * Matrix.transpose D * P))
        (Matrix.toQuadraticForm' (Matrix.transpose D)) := by
    refine ⟨?_⟩
    simpa only [Matrix.transpose_transpose] using
      (Matrix.isometryEquivCongr (P := Matrix.transpose P)
        (Matrix.isUnit_det_transpose P hP) (Matrix.transpose D))
  have hEq :
      QuadraticMap.Equivalent (Matrix.toQuadraticForm' (Matrix.transpose P * D * P))
        (Matrix.toQuadraticForm' D) := by
    simpa only [hD.eq] using hEqT
  exact ⟨hEq.sigPos_eq, hEq.sigNeg_eq, hEq.rank_radical_eq⟩

end GKEK.Internal.Examples.Std

end
