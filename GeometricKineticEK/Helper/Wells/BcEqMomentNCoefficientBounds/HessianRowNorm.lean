/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Hessian row norm identity

The gradient of each negative profile derivative is a row of the Hessian, up to sign (the explicit
momentum coefficient bounds for the Bogovskii moment estimate). -/

@[expose] public noncomputable section

open scoped ContDiff

namespace GKEK.Internal.Wells

private theorem bcMoment_gradientCoordinate {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate: the Euclidean norm of the gradients of the profile's negative coordinate derivatives is
the Euclidean norm of the component array of its Hessian. -/
theorem bc_moment_hessian_row_norm {d : ℕ} (ζ : GKEK.Pos d → ℝ)
    (hζ : ContDiff ℝ 2 ζ) (p : GKEK.Pos d) :
    let ζj : Fin d → GKEK.Pos d → ℝ :=
      fun j y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)
    Real.sqrt (∑ j : Fin d, ‖gradient (ζj j) p‖ ^ 2) =
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (gradient ζ) p (EuclideanSpace.single j 1) i) ^ 2) := by
  dsimp only
  have hζgrad : ContDiff ℝ 1 (gradient ζ) :=
    hζ.gradient_right (m := 1) (by norm_num)
  have hζgradDiff : DifferentiableAt ℝ (gradient ζ) p :=
    hζgrad.differentiable_one.differentiableAt
  have hζj : ∀ j : Fin d, (fun y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)) =
      fun y => -gradient ζ y j := by
    intro j
    funext y
    rw [bcMoment_gradientCoordinate]
  have hcoordDeriv (i j : Fin d) :
      fderiv ℝ (fun y : GKEK.Pos d => gradient ζ y j) p
          (EuclideanSpace.single i 1) =
        fderiv ℝ (gradient ζ) p (EuclideanSpace.single i 1) j := by
    let L : GKEK.Pos d →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj j).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap
    have hcomp := ContinuousLinearMap.fderiv_comp_left (g := L) hζgradDiff
    have hcomp' := congrArg
      (fun T : GKEK.Pos d →L[ℝ] ℝ => T (EuclideanSpace.single i 1)) hcomp
    have hfun : L ∘ gradient ζ = fun y => gradient ζ y j := by
      funext y
      simp [L]
    rw [hfun] at hcomp'
    simpa [L] using hcomp'
  have hrow (i j : Fin d) :
      gradient (fun y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)) p i =
        -fderiv ℝ (gradient ζ) p (EuclideanSpace.single i 1) j := by
    calc
      gradient (fun y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)) p i =
          fderiv ℝ (fun y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)) p
            (EuclideanSpace.single i 1) := by
        symm
        exact bcMoment_gradientCoordinate _ _ _
      _ = -fderiv ℝ (fun y => gradient ζ y j) p (EuclideanSpace.single i 1) := by
        rw [hζj j]
        change fderiv ℝ (-(fun y : GKEK.Pos d => gradient ζ y j)) p
            (EuclideanSpace.single i 1) = _
        rw [fderiv_neg]
        simp
      _ = -fderiv ℝ (gradient ζ) p (EuclideanSpace.single i 1) j := by
        rw [hcoordDeriv]
  have hnorm (j : Fin d) :
      ‖gradient (fun y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)) p‖ ^ 2 =
        ∑ i : Fin d,
          (fderiv ℝ (gradient ζ) p (EuclideanSpace.single i 1) j) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
    · simp only [Real.norm_eq_abs, sq_abs]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hrow i j]
      ring
    · positivity
  apply congrArg Real.sqrt
  calc
    ∑ j : Fin d,
        ‖gradient (fun y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)) p‖ ^ 2 =
      ∑ j : Fin d, ∑ i : Fin d,
        (fderiv ℝ (gradient ζ) p (EuclideanSpace.single i 1) j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hnorm j
    _ = ∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (gradient ζ) p (EuclideanSpace.single j 1) i) ^ 2 := by
      rw [Finset.sum_comm]

end GKEK.Internal.Wells
