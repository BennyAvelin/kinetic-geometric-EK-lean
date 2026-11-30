/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import GeometricKineticEK.Frozen.Defs.hessMat
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Helper.Examples.Std.StdC2TaylorExpansion

/-!
# Quadratic expansion at a local minimum
-/

@[expose] public section

open Filter Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private theorem hessMat_quadraticForm {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa z : GKEK.Pos d) :
    (fderiv ℝ (fderiv ℝ U) qa z) z =
      WithLp.ofLp z ⬝ᵥ (GKEK.hessMat U qa *ᵥ WithLp.ofLp z) := by
  classical
  have hrepr : z = ∑ i, z i • EuclideanSpace.single i (1 : ℝ) := by
    symm
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr z
  let H := fderiv ℝ (fderiv ℝ U) qa
  have houter : H z z = ∑ i, z i * H (EuclideanSpace.single i 1) z := by
    calc
      H z z = H (∑ i, z i • EuclideanSpace.single i 1) z :=
        congrArg (fun x : GKEK.Pos d => H x z) hrepr
      _ = ∑ i, z i * H (EuclideanSpace.single i 1) z := by
        simp only [map_sum, map_smul]
        rw [sum_apply]
        simp only [smul_apply, smul_eq_mul]
  have hinner (i : Fin d) :
      H (EuclideanSpace.single i 1) z =
        ∑ j, z j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    calc
      H (EuclideanSpace.single i 1) z =
          H (EuclideanSpace.single i 1) (∑ j, z j • EuclideanSpace.single j 1) :=
        congrArg (H (EuclideanSpace.single i 1)) hrepr
      _ = ∑ j, z j * H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
        simp only [map_sum, map_smul, smul_eq_mul]
  calc
    (fderiv ℝ (fderiv ℝ U) qa z) z =
        ∑ i, ∑ j, (z i * z j) * H (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
      rw [houter]
      simp_rw [hinner, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = WithLp.ofLp z ⬝ᵥ (GKEK.hessMat U qa *ᵥ WithLp.ofLp z) := by
      simp only [dotProduct, Matrix.mulVec, GKEK.hessMat, Matrix.of_apply]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- The minimum expansion step in the proof of Corollary (cor:ek-morse), sourced: Taylor expansion
at the marked local minimum gives the frozen quadratic-minimum condition. -/
theorem corEkMorseMinimumExpansion {d : ℕ} (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d)
    (hU : ContDiffAt ℝ 2 U qa) (hmin : IsLocalMin U qa)
    (hQa : (GKEK.hessMat U qa).PosDef) :
    GKEK.QuadMin U qa (GKEK.hessMat U qa) := by
  unfold GKEK.QuadMin
  refine ⟨hQa, ?_⟩
  have hzero : fderiv ℝ U qa = 0 := hmin.fderiv_eq_zero
  have htaylor := GKEK.Internal.Examples.Std.c2TaylorExpansion U qa hU
  have hfunctions :
      (fun z : GKEK.Pos d =>
        U (qa + z) - U qa - (1 / 2 : ℝ) *
          (WithLp.ofLp z ⬝ᵥ (GKEK.hessMat U qa *ᵥ WithLp.ofLp z))) =
      (fun ξ : GKEK.Pos d =>
        U (qa + ξ) - U qa - fderiv ℝ U qa ξ -
          (1 / 2 : ℝ) * ((fderiv ℝ (fderiv ℝ U) qa ξ) ξ)) := by
    funext z
    rw [hzero]
    simp only [zero_apply, sub_zero]
    rw [hessMat_quadraticForm]
  rw [hfunctions]
  exact htaylor

end GKEK.Internal.Examples.Quadratic

end
