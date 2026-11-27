/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import TauCeti.Analysis.Calculus.Gradient
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.HessianRowNorm
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Pointwise force-integrand bound

The drift and diffusion pieces of the force integrand are bounded by the profile gradient and
Hessian row norms (the explicit momentum coefficient bounds for the Bogovskii moment estimate). -/

@[expose] public noncomputable section

open scoped ContDiff

namespace GKEK.Internal.Wells

private theorem bcMoment_innerVectorNormBound {d : ℕ}
    (F : Fin d → GKEK.Pos d) (v : GKEK.Pos d) :
    ‖(WithLp.toLp 2 (fun j : Fin d => inner ℝ (F j) v) : GKEK.Pos d)‖ ≤
      Real.sqrt (∑ j : Fin d, ‖F j‖ ^ 2) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs]
  have hsum : ∑ j : Fin d, |inner ℝ (F j) v| ^ 2 ≤
      ‖v‖ ^ 2 * ∑ j : Fin d, ‖F j‖ ^ 2 := by
    calc
      ∑ j : Fin d, |inner ℝ (F j) v| ^ 2 =
          ∑ j : Fin d, (inner ℝ (F j) v) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        simp [sq_abs]
      _ ≤ ∑ j : Fin d, (‖F j‖ * ‖v‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        simpa [sq_abs] using
          (sq_le_sq₀ (abs_nonneg (inner ℝ (F j) v))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
            (abs_real_inner_le_norm (F j) v)
      _ = ‖v‖ ^ 2 * ∑ j : Fin d, ‖F j‖ ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hroot : Real.sqrt (‖v‖ ^ 2 * ∑ j : Fin d, ‖F j‖ ^ 2) =
      Real.sqrt (∑ j : Fin d, ‖F j‖ ^ 2) * ‖v‖ := by
    rw [Real.sqrt_mul (sq_nonneg ‖v‖), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    ring
  rw [← hroot]
  exact Real.sqrt_le_sqrt hsum

private theorem bcMoment_forceGradientCoordinate {d : ℕ} (ζ : GKEK.Pos d → ℝ)
    (p : GKEK.Pos d) (j : Fin d) :
    fderiv ℝ ζ p (EuclideanSpace.single j 1) = gradient ζ p j := by
  calc
    fderiv ℝ ζ p (EuclideanSpace.single j 1) =
        inner ℝ (gradient ζ p) (EuclideanSpace.single j 1) :=
      (inner_gradient_left (f := ζ) (x := p)
        (y := EuclideanSpace.single j (1 : ℝ))).symm
    _ = gradient ζ p j := by
      rw [EuclideanSpace.inner_single_right]
      simp

/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate: the Euclidean norm of the pointwise force-integrand vector is bounded by the profile
gradient and Hessian terms. -/
theorem bc_moment_force_integrand_norm_le {d : ℕ} (ζ : GKEK.Pos d → ℝ)
    (hζ : ContDiff ℝ 2 ζ) (V p g : GKEK.Pos d) (U₀ P γ ε : ℝ)
    (hV : ‖V‖ ≤ U₀) (hp : ‖p‖ ≤ P) (hγ : 0 < γ) (hε : 0 < ε)
    (hε_le : ε ≤ 1) :
    let ζj : Fin d → GKEK.Pos d → ℝ :=
      fun j y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)
    let H := Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (gradient ζ) p (EuclideanSpace.single j 1) i) ^ 2)
    ‖(WithLp.toLp 2 (fun j : Fin d =>
      inner ℝ (ζj j p • (V + γ • p) + (γ * ε) • gradient (ζj j) p) g) :
        GKEK.Pos d)‖ ≤
      ‖g‖ * ((U₀ + γ * P) * ‖gradient ζ p‖ + γ * H) := by
  dsimp only
  let ζj : Fin d → GKEK.Pos d → ℝ :=
    fun j y => -fderiv ℝ ζ y (EuclideanSpace.single j 1)
  let w : GKEK.Pos d := V + γ • p
  let drift : GKEK.Pos d :=
    WithLp.toLp 2 (fun j : Fin d => inner ℝ (ζj j p • w) g)
  let diffusion : GKEK.Pos d :=
    WithLp.toLp 2 (fun j : Fin d =>
      inner ℝ ((γ * ε) • gradient (ζj j) p) g)
  let H : ℝ := Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
    (fderiv ℝ (gradient ζ) p (EuclideanSpace.single j 1) i) ^ 2)
  have hsplit :
      (WithLp.toLp 2 (fun j : Fin d =>
        inner ℝ (ζj j p • w + (γ * ε) • gradient (ζj j) p) g) : GKEK.Pos d) =
        drift + diffusion := by
    ext j
    simp [drift, diffusion, inner_add_left]
  have hw : ‖w‖ ≤ U₀ + γ * P := by
    dsimp [w]
    calc
      ‖V + γ • p‖ ≤ ‖V‖ + ‖γ • p‖ := norm_add_le _ _
      _ = ‖V‖ + γ * ‖p‖ := by simp [norm_smul, Real.norm_eq_abs, abs_of_pos hγ]
      _ ≤ U₀ + γ * P := by
        exact add_le_add hV (mul_le_mul_of_nonneg_left hp hγ.le)
  have hdrift_eq : drift = (-inner ℝ w g) • gradient ζ p := by
    dsimp only [drift, w]
    ext j
    change inner ℝ (-(fderiv ℝ ζ p (EuclideanSpace.single j 1)) •
      (V + γ • p)) g = (-inner ℝ (V + γ • p) g) * gradient ζ p j
    rw [real_inner_smul_left, bcMoment_forceGradientCoordinate]
    ring
  have hdrift : ‖drift‖ ≤ ‖g‖ * ((U₀ + γ * P) * ‖gradient ζ p‖) := by
    rw [hdrift_eq, norm_smul, Real.norm_eq_abs, abs_neg]
    have hi := abs_real_inner_le_norm w g
    have hprod : |inner ℝ w g| * ‖gradient ζ p‖ ≤
        (U₀ + γ * P) * ‖g‖ * ‖gradient ζ p‖ := by
      calc
        |inner ℝ w g| * ‖gradient ζ p‖ ≤
            (‖w‖ * ‖g‖) * ‖gradient ζ p‖ :=
          mul_le_mul_of_nonneg_right hi (norm_nonneg _)
        _ ≤ ((U₀ + γ * P) * ‖g‖) * ‖gradient ζ p‖ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hw (norm_nonneg _)) (norm_nonneg _)
    calc
      |inner ℝ w g| * ‖gradient ζ p‖ ≤
          (U₀ + γ * P) * ‖g‖ * ‖gradient ζ p‖ := hprod
      _ = ‖g‖ * ((U₀ + γ * P) * ‖gradient ζ p‖) := by ring
  have hdiffusion_eq :
      diffusion = (γ * ε) •
        (WithLp.toLp 2 (fun j : Fin d => inner ℝ (gradient (ζj j) p) g) :
          GKEK.Pos d) := by
    ext j
    simp [diffusion, inner_smul_left]
  have hrow : Real.sqrt (∑ j : Fin d, ‖gradient (ζj j) p‖ ^ 2) = H := by
    simpa [H, ζj] using bc_moment_hessian_row_norm ζ hζ p
  have hdiffusion : ‖diffusion‖ ≤ γ * H * ‖g‖ := by
    rw [hdiffusion_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hγ hε)]
    have hvector := bcMoment_innerVectorNormBound
      (fun j : Fin d => gradient (ζj j) p) g
    have hcoef : γ * ε ≤ γ := by
      nlinarith [mul_le_mul_of_nonneg_left hε_le hγ.le]
    calc
      (γ * ε) * ‖(WithLp.toLp 2 (fun j : Fin d =>
          inner ℝ (gradient (ζj j) p) g) : GKEK.Pos d)‖ ≤
          (γ * ε) *
            (Real.sqrt (∑ j : Fin d, ‖gradient (ζj j) p‖ ^ 2) * ‖g‖) :=
        mul_le_mul_of_nonneg_left hvector (mul_nonneg hγ.le hε.le)
      _ = (γ * ε) * (H * ‖g‖) := by rw [hrow]
      _ ≤ γ * (H * ‖g‖) :=
        mul_le_mul_of_nonneg_right hcoef
          (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      _ = γ * H * ‖g‖ := by ring
  calc
    ‖(WithLp.toLp 2 (fun j : Fin d =>
        inner ℝ (ζj j p • w + (γ * ε) • gradient (ζj j) p) g) :
          GKEK.Pos d)‖ ≤ ‖drift‖ + ‖diffusion‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    _ ≤ ‖g‖ * ((U₀ + γ * P) * ‖gradient ζ p‖) +
        γ * H * ‖g‖ := add_le_add hdrift hdiffusion
    _ = ‖g‖ * ((U₀ + γ * P) * ‖gradient ζ p‖ + γ * H) := by ring

end GKEK.Internal.Wells
