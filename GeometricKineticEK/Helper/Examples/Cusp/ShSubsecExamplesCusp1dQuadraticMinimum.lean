/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Frozen.Defs.QuadMin

/-!
# Quadratic minimum of the one-dimensional cusp example
-/

@[expose] public section

open Filter Topology Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Cusp

private theorem cusp1dQuadraticIdentity (ξ : ℝ) (hξ : |ξ| < 1) :
    GKEK.cusp1dU
      (EuclideanSpace.single 0 (-1 : ℝ) + EuclideanSpace.single 0 ξ) = ξ ^ 2 := by
  have hcoord :
      (((EuclideanSpace.single 0 (-1 : ℝ) : GKEK.Pos 1) +
        EuclideanSpace.single 0 ξ).ofLp 0) = -1 + ξ := by
    simp
  rw [GKEK.cusp1dU, hcoord]
  rw [abs_of_neg (by have := abs_lt.mp hξ; linarith)]
  ring

private theorem cusp1dSingle_coord (z : GKEK.Pos 1) :
    (EuclideanSpace.single 0 (WithLp.ofLp z 0) : GKEK.Pos 1) = z := by
  ext i
  fin_cases i
  rfl

private theorem cusp1dNorm_sq (z : GKEK.Pos 1) :
    ‖z‖ ^ 2 = (WithLp.ofLp z 0) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

private theorem cusp1dQuadForm (z : GKEK.Pos 1) :
    (1 / 2 : ℝ) *
      (WithLp.ofLp z ⬝ᵥ
        (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)) *ᵥ WithLp.ofLp z)) =
      (WithLp.ofLp z 0) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Matrix.diagonal]
  ring

private theorem cusp1dU_at_leftWell :
    GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ) : GKEK.Pos 1) = 0 := by
  rw [GKEK.cusp1dU]
  norm_num

/-- Section (sh:subsec:examples): The one-dimensional cusp potential has the exact quadratic
expansion at its left well, with positive Hessian `2`. -/
theorem cusp1dQuadraticMinimum :
    (∀ ξ : ℝ, |ξ| < 1 →
      GKEK.cusp1dU
        (EuclideanSpace.single 0 (-1 : ℝ) + EuclideanSpace.single 0 ξ) = ξ ^ 2) ∧
      GKEK.QuadMin GKEK.cusp1dU
        (EuclideanSpace.single 0 (-1 : ℝ))
        (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ))) := by
  constructor
  · intro ξ hξ
    exact cusp1dQuadraticIdentity ξ hξ
  · rw [GKEK.QuadMin]
    constructor
    · apply Matrix.PosDef.diagonal
      intro i
      norm_num
    · refine (isLittleO_iff.2 fun ε hε => ?_)
      have hsmall : ∀ᶠ z : GKEK.Pos 1 in 𝓝 (0 : GKEK.Pos 1), ‖z‖ < 1 := by
        filter_upwards [Metric.ball_mem_nhds (0 : GKEK.Pos 1)
          (by norm_num : (0 : ℝ) < 1)] with z hz
        simpa only [Metric.mem_ball, dist_eq_norm, norm_zero, sub_zero] using hz
      filter_upwards [hsmall] with z hz
      have hcoord : |WithLp.ofLp z 0| < 1 := by
        have hnormSq : ‖z‖ ^ 2 < 1 := by
          nlinarith only [hz, norm_nonneg z]
        have habsSq : |WithLp.ofLp z 0| ^ 2 < 1 := by
          rw [sq_abs, ← cusp1dNorm_sq]
          exact hnormSq
        nlinarith only [habsSq, abs_nonneg (WithLp.ofLp z 0)]
      have hU :
          GKEK.cusp1dU
            (EuclideanSpace.single 0 (-1 : ℝ) + z) = (WithLp.ofLp z 0) ^ 2 := by
        have h := cusp1dQuadraticIdentity (WithLp.ofLp z 0) hcoord
        rw [cusp1dSingle_coord] at h
        exact h
      have hzero :
          GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ) + z) -
            GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) -
            (1 / 2 : ℝ) *
              (WithLp.ofLp z ⬝ᵥ
                (Matrix.diagonal (fun _ : Fin 1 => (2 : ℝ)) *ᵥ WithLp.ofLp z)) = 0 := by
        rw [hU, cusp1dU_at_leftWell, cusp1dQuadForm]
        ring
      rw [hzero]
      simpa only [norm_zero] using mul_nonneg hε.le (norm_nonneg (‖z‖ ^ 2 : ℝ))

end GKEK.Internal.Examples.Cusp
