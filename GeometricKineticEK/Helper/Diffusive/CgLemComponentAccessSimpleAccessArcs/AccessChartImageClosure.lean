/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# Closure of the affine chart image
-/

@[expose] public section

open Set

namespace GKEK.Internal.Diffusive

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access). The closure of a
product-coordinate chart image is the image of the product of the coordinate closures. -/
theorem accessChartImage_closure {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) =
      (fun c => z + P c) '' ((WithLp.toLp 2) '' (closure I ×ˢ closure Y)) := by
  let C : GKEK.Chart (2 * d - 1) ≃L[ℝ]
      ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    WithLp.prodContinuousLinearEquiv 2 ℝ ℝ _
  have hcoord :
      closure ((WithLp.toLp 2) '' (I ×ˢ Y)) =
        (WithLp.toLp 2) '' (closure I ×ˢ closure Y) := by
    have himage (S : Set (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))) :
        (C.toHomeomorph.symm : ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)) →
          GKEK.Chart (2 * d - 1)) '' S = (WithLp.toLp 2) '' S := by
      ext c
      simp [C, WithLp.prodContinuousLinearEquiv_symm_apply]
    have hclosure :=
      C.toHomeomorph.symm.isClosedMap.closure_image_eq_of_continuous
        C.toHomeomorph.symm.continuous (I ×ˢ Y)
    simpa only [himage, closure_prod_eq] using hclosure
  let f : GKEK.Chart (2 * d - 1) ≃ₜ GKEK.Phase d :=
    P.toHomeomorph.trans (Homeomorph.addLeft z)
  calc
    closure ((fun c => z + P c) '' ((WithLp.toLp 2) '' (I ×ˢ Y))) =
        (f : GKEK.Chart (2 * d - 1) → GKEK.Phase d) ''
          closure ((WithLp.toLp 2) '' (I ×ˢ Y)) := by
      have hf : (f : GKEK.Chart (2 * d - 1) → GKEK.Phase d) = fun c => z + P c := rfl
      rw [← hf]
      exact f.isClosedMap.closure_image_eq_of_continuous f.continuous _
    _ = (fun c => z + P c) '' ((WithLp.toLp 2) '' (closure I ×ˢ closure Y)) := by
      rw [hcoord]
      rfl

end GKEK.Internal.Diffusive

end
