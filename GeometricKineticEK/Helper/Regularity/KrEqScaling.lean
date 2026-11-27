/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs

/-!
# Scaling of the retarded Kolmogorov kernel
-/

@[expose] public section

namespace GKEK.Internal.Regularity

private lemma rpow_scale_three_halves {t : ℝ} (ht : 0 < t) :
    Real.rpow t (-(3 / 2 : ℝ)) * t = Real.rpow t (-(1 / 2 : ℝ)) := by
  calc
    Real.rpow t (-(3 / 2 : ℝ)) * t =
        Real.rpow t (-(3 / 2 : ℝ)) * Real.rpow t 1 := by
      congr 1
      exact (Real.rpow_one t).symm
    _ = Real.rpow t (-(3 / 2 : ℝ) + 1) := by
      exact (Real.rpow_add ht _ _).symm
    _ = Real.rpow t (-(1 / 2 : ℝ)) := by congr 1; ring

private lemma rpow_scale_three_halves_sq {t : ℝ} (ht : 0 < t) :
    Real.rpow t (-(3 / 2 : ℝ)) ^ 2 = Real.rpow t (-3 : ℝ) := by
  calc
    Real.rpow t (-(3 / 2 : ℝ)) ^ 2 =
        Real.rpow (Real.rpow t (-(3 / 2 : ℝ))) (2 : ℝ) := by
      exact (Real.rpow_natCast _ 2).symm
    _ = Real.rpow t (-(3 / 2 : ℝ) * 2) := by
      exact (Real.rpow_mul ht.le _ _).symm
    _ = Real.rpow t (-3 : ℝ) := by congr 1; ring

private lemma rpow_scale_one_half_sq {t : ℝ} (ht : 0 < t) :
    Real.rpow t (-(1 / 2 : ℝ)) ^ 2 = Real.rpow t (-1 : ℝ) := by
  calc
    Real.rpow t (-(1 / 2 : ℝ)) ^ 2 =
        Real.rpow (Real.rpow t (-(1 / 2 : ℝ))) (2 : ℝ) := by
      exact (Real.rpow_natCast _ 2).symm
    _ = Real.rpow t (-(1 / 2 : ℝ) * 2) := by
      exact (Real.rpow_mul ht.le _ _).symm
    _ = Real.rpow t (-1 : ℝ) := by congr 1; ring

private lemma kernelPrefactorScaling {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) =
      Real.rpow t (-(2 * (d : ℝ))) *
        Real.rpow (3 / (4 * Real.pi ^ 2)) ((d : ℝ) / 2) := by
  have hconst : 0 ≤ 3 / (4 * Real.pi ^ 2) := by positivity
  have hden : Real.rpow (t ^ 4) ((d : ℝ) / 2) =
      Real.rpow t (2 * (d : ℝ)) := by
    calc
      Real.rpow (t ^ 4) ((d : ℝ) / 2) =
          (Real.rpow t ((d : ℝ) / 2)) ^ 4 := by
        symm
        exact Real.rpow_pow_comm ht.le _ 4
      _ = Real.rpow t (((d : ℝ) / 2) * 4) := by
        calc
          (Real.rpow t ((d : ℝ) / 2)) ^ 4 =
              Real.rpow (Real.rpow t ((d : ℝ) / 2)) (4 : ℝ) := by
            exact (Real.rpow_natCast _ 4).symm
          _ = Real.rpow t (((d : ℝ) / 2) * 4) := by
            exact (Real.rpow_mul ht.le _ _).symm
      _ = Real.rpow t (2 * (d : ℝ)) := by congr 1; ring
  calc
    Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) =
        Real.rpow (3 / (4 * Real.pi ^ 2)) ((d : ℝ) / 2) /
          Real.rpow (t ^ 4) ((d : ℝ) / 2) := by
      rw [show 3 / (4 * Real.pi ^ 2 * t ^ 4) =
        (3 / (4 * Real.pi ^ 2)) / (t ^ 4) by field_simp]
      exact Real.div_rpow hconst (by positivity) _
    _ = Real.rpow (3 / (4 * Real.pi ^ 2)) ((d : ℝ) / 2) /
          Real.rpow t (2 * (d : ℝ)) := by rw [hden]
    _ = Real.rpow t (-(2 * (d : ℝ))) *
          Real.rpow (3 / (4 * Real.pi ^ 2)) ((d : ℝ) / 2) := by
      have hneg : Real.rpow t (-(2 * (d : ℝ))) =
          (Real.rpow t (2 * (d : ℝ)))⁻¹ := Real.rpow_neg ht.le _
      rw [hneg]
      ring

private lemma kernelExponentScaling {d : ℕ} {t : ℝ} (ht : 0 < t)
    (x v : GKEK.Pos d) :
    -(3 * ‖x - (t / 2) • v‖ ^ 2 / t ^ 3 + ‖v‖ ^ 2 / (4 * t)) =
      -(3 * ‖Real.rpow t (-(3 / 2 : ℝ)) • x -
          (1 / 2 : ℝ) • (Real.rpow t (-(1 / 2 : ℝ)) • v)‖ ^ 2 +
        ‖Real.rpow t (-(1 / 2 : ℝ)) • v‖ ^ 2 / 4) := by
  let a := Real.rpow t (-(3 / 2 : ℝ))
  let b := Real.rpow t (-(1 / 2 : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have haSq : a ^ 2 = Real.rpow t (-3 : ℝ) := by
    dsimp [a]
    exact rpow_scale_three_halves_sq ht
  have hbSq : b ^ 2 = Real.rpow t (-1 : ℝ) := by
    dsimp [b]
    exact rpow_scale_one_half_sq ht
  have hab : a * t = b := by
    dsimp [a, b]
    exact rpow_scale_three_halves ht
  have hspace : a • x - (1 / 2 : ℝ) • (b • v) = a • (x - (t / 2) • v) := by
    have hsmul : (1 / 2 : ℝ) • (b • v) = ((1 / 2 : ℝ) * b) • v := by
      exact smul_smul _ _ _
    have hcoeff : (1 / 2 : ℝ) * b = a * (t / 2) := by
      rw [← hab]
      ring
    calc
      a • x - (1 / 2 : ℝ) • (b • v) = a • x - ((1 / 2 : ℝ) * b) • v := by
        rw [hsmul]
      _ = a • x - (a * (t / 2)) • v := by rw [hcoeff]
      _ = a • (x - (t / 2) • v) := by rw [smul_sub, smul_smul]
  have hspaceNorm : ‖a • (x - (t / 2) • v)‖ ^ 2 =
      ‖x - (t / 2) • v‖ ^ 2 / t ^ 3 := by
    have hneg : Real.rpow t (-3 : ℝ) = (t ^ 3)⁻¹ := by
      calc
        Real.rpow t (-3 : ℝ) = (Real.rpow t (3 : ℝ))⁻¹ := Real.rpow_neg ht.le _
        _ = (t ^ 3)⁻¹ := by congr 1; exact Real.rpow_natCast t 3
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_pow, haSq, hneg]
    ring
  have hvelocityNorm : ‖b • v‖ ^ 2 = ‖v‖ ^ 2 / t := by
    have hb : 0 < b := Real.rpow_pos_of_pos ht _
    have hneg : Real.rpow t (-1 : ℝ) = t⁻¹ := by
      calc
        Real.rpow t (-1 : ℝ) = (Real.rpow t (1 : ℝ))⁻¹ := Real.rpow_neg ht.le _
        _ = t⁻¹ := by congr 1; exact Real.rpow_one t
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb, mul_pow, hbSq, hneg]
    ring
  have hspace' :
      Real.rpow t (-(3 / 2 : ℝ)) • x -
          (1 / 2 : ℝ) • (Real.rpow t (-(1 / 2 : ℝ)) • v) =
        Real.rpow t (-(3 / 2 : ℝ)) • (x - (t / 2) • v) := by
    simpa [a, b] using hspace
  have hspaceNorm' :
      ‖Real.rpow t (-(3 / 2 : ℝ)) • (x - (t / 2) • v)‖ ^ 2 =
        ‖x - (t / 2) • v‖ ^ 2 / t ^ 3 := by
    simpa [a] using hspaceNorm
  have hvelocityNorm' :
      ‖Real.rpow t (-(1 / 2 : ℝ)) • v‖ ^ 2 = ‖v‖ ^ 2 / t := by
    simpa [b] using hvelocityNorm
  rw [hspace', hspaceNorm', hvelocityNorm']
  congr 1
  field_simp [ne_of_gt ht]

/-- The kernel scaling identity: the retarded Gaussian's parabolic scaling, with unit-time profile
`G(1,·,·)` (the kernel scaling identity). -/
theorem kernelScaling {d : ℕ} {t : ℝ} (ht : 0 < t) (x v : GKEK.Pos d) :
    GKEK.Internal.Regularity.retardedKernel t (GKEK.Phase.mk x v) =
      Real.rpow t (-(2 * (d : ℝ))) *
        GKEK.Internal.Regularity.retardedKernel 1
          (GKEK.Phase.mk (Real.rpow t (-(3 / 2 : ℝ)) • x)
            (Real.rpow t (-(1 / 2 : ℝ)) • v)) := by
  simp only [retardedKernel, ht, one_pos, ite_true, one_pow, div_one,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
  rw [kernelPrefactorScaling ht, kernelExponentScaling ht]
  ring_nf

end GKEK.Internal.Regularity

end
