/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecCoverCenteredCylinders

/-!
# Shear estimate for intersecting covering cylinders

The common point compares the position axes of the two cylinders, and the velocity difference
controls the shear between that point and any point in the first cylinder (the shear step in the
proof of the enlargement-under-intersection lemma). -/

@[expose] public section

namespace GKEK.Internal.Regularity

private theorem coveringCylinder_mem_coordinates {d : ℕ} {s : ℝ} (hs : 0 < s)
    (c z : ℝ × GKEK.Phase d)
    (hz : z ∈ coveringCylinder s hs c) :
    c.1 - 2 * s ^ 2 < z.1 ∧ z.1 ≤ c.1 + 2 * s ^ 2 ∧
      ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < 8 * s ^ 3 ∧
      ‖z.2.p - c.2.p‖ < 2 * s := by
  simp only [coveringCylinder, GKEK.kineticCylinder, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, WithLp.ofLp_fst, GKEK.Phase.p,
    WithLp.ofLp_snd, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hcancel :
        WithLp.fst z.2 - (WithLp.fst c.2 + (2 * s ^ 2) • WithLp.snd c.2) -
            (z.1 - (c.1 + 2 * s ^ 2)) • WithLp.snd c.2 =
          WithLp.fst z.2 - WithLp.fst c.2 - (z.1 - c.1) • WithLp.snd c.2 := by
      module
    simp only [add_zero] at hq
    rw [hcancel] at hq
    simpa [GKEK.Phase.q, GKEK.Phase.p,
      show (2 * s) ^ 3 = 8 * s ^ 3 by ring] using hq
  · simpa [zero_add, add_zero, GKEK.Phase.p] using hp

/-- The shear step in the proof of the enlargement-under-intersection lemma: the position-axis shear
estimate for two intersecting covering cylinders with `s₁ ≤ 2 s₂`. -/
theorem coveringCylinderShear {d : ℕ} (z₁ z₂ : ℝ × GKEK.Phase d) (s₁ s₂ : ℝ)
    (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (p : ℝ × GKEK.Phase d)
    (hp₁ : p ∈ coveringCylinder s₁ hs₁ z₁)
    (hp₂ : p ∈ coveringCylinder s₂ hs₂ z₂) (hscale : s₁ ≤ 2 * s₂)
    (z : ℝ × GKEK.Phase d) (hz : z ∈ coveringCylinder s₁ hs₁ z₁) :
    ‖z.2.q - (z₂.2.q + (z.1 - z₂.1) • z₂.2.p)‖ < 232 * s₂ ^ 3 := by
  have hp₁c := coveringCylinder_mem_coordinates hs₁ z₁ p hp₁
  have hp₂c := coveringCylinder_mem_coordinates hs₂ z₂ p hp₂
  have hzc := coveringCylinder_mem_coordinates hs₁ z₁ z hz
  rcases hp₁c with ⟨hp₁lo, hp₁hi, hp₁q, hp₁v⟩
  rcases hp₂c with ⟨_, _, hp₂q, hp₂v⟩
  rcases hzc with ⟨hzlo, hzhi, hzq, hzv⟩
  have htime : |z.1 - p.1| < 4 * s₁ ^ 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have hvelocity : ‖z₁.2.p - z₂.2.p‖ < 2 * s₁ + 2 * s₂ := by
    have hp₁v' : ‖z₁.2.p - p.2.p‖ < 2 * s₁ := by
      simpa [norm_sub_rev] using hp₁v
    calc
      ‖z₁.2.p - z₂.2.p‖ = ‖(z₁.2.p - p.2.p) + (p.2.p - z₂.2.p)‖ := by
        congr 1
        abel
      _ ≤ ‖z₁.2.p - p.2.p‖ + ‖p.2.p - z₂.2.p‖ := norm_add_le _ _
      _ < 2 * s₁ + 2 * s₂ := add_lt_add hp₁v' hp₂v
  have hdecomp :
      z.2.q - (z₂.2.q + (z.1 - z₂.1) • z₂.2.p) =
        (z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p) +
          ((p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p) -
            (p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p)) +
          (z.1 - p.1) • (z₁.2.p - z₂.2.p) := by
    module
  have hnorm :
      ‖z.2.q - (z₂.2.q + (z.1 - z₂.1) • z₂.2.p)‖ ≤
        ‖z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p‖ +
          (‖p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p‖ +
            ‖p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p‖) +
          (|z.1 - p.1| * ‖z₁.2.p - z₂.2.p‖) := by
    calc
      ‖z.2.q - (z₂.2.q + (z.1 - z₂.1) • z₂.2.p)‖ =
          ‖(z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p) +
            ((p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p) -
              (p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p)) +
            (z.1 - p.1) • (z₁.2.p - z₂.2.p)‖ := congrArg norm hdecomp
      _ ≤ ‖(z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p) +
            ((p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p) -
              (p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p))‖ +
            ‖(z.1 - p.1) • (z₁.2.p - z₂.2.p)‖ := norm_add_le _ _
      _ ≤ (‖z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p‖ +
            ‖(p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p) -
              (p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p)‖) +
            ‖(z.1 - p.1) • (z₁.2.p - z₂.2.p)‖ := by
          gcongr
          exact norm_add_le _ _
      _ ≤ (‖z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p‖ +
            (‖p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p‖ +
              ‖p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p‖)) +
            ‖(z.1 - p.1) • (z₁.2.p - z₂.2.p)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ = ‖z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p‖ +
            (‖p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p‖ +
              ‖p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p‖) +
            (|z.1 - p.1| * ‖z₁.2.p - z₂.2.p‖) := by
          rw [norm_smul, Real.norm_eq_abs]
  have hproduct : |z.1 - p.1| * ‖z₁.2.p - z₂.2.p‖ <
      (4 * s₁ ^ 2) * (2 * s₁ + 2 * s₂) := by
    by_cases hzero : ‖z₁.2.p - z₂.2.p‖ = 0
    · simp only [hzero, mul_zero]
      positivity
    · exact mul_lt_mul htime (le_of_lt hvelocity)
        (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)) (by positivity)
  have hsum :
      ‖z.2.q - (z₂.2.q + (z.1 - z₂.1) • z₂.2.p)‖ <
        24 * s₁ ^ 3 + 8 * s₁ ^ 2 * s₂ + 8 * s₂ ^ 3 := by
    rw [show (4 * s₁ ^ 2) * (2 * s₁ + 2 * s₂) =
      8 * s₁ ^ 3 + 8 * s₁ ^ 2 * s₂ by ring] at hproduct
    have hsum' := add_lt_add (add_lt_add hzq (add_lt_add hp₂q hp₁q)) hproduct
    calc
      _ ≤ ‖z.2.q - z₁.2.q - (z.1 - z₁.1) • z₁.2.p‖ +
            (‖p.2.q - z₂.2.q - (p.1 - z₂.1) • z₂.2.p‖ +
              ‖p.2.q - z₁.2.q - (p.1 - z₁.1) • z₁.2.p‖) +
            (|z.1 - p.1| * ‖z₁.2.p - z₂.2.p‖) := hnorm
      _ < 24 * s₁ ^ 3 + 8 * s₁ ^ 2 * s₂ + 8 * s₂ ^ 3 := by nlinarith [hsum']
  have hscale_cube : s₁ ^ 3 ≤ (2 * s₂) ^ 3 := by
    gcongr
  have hscale_square : s₁ ^ 2 ≤ (2 * s₂) ^ 2 := by
    gcongr
  have hscale_shear : s₁ ^ 2 * s₂ ≤ (2 * s₂) ^ 2 * s₂ :=
    mul_le_mul_of_nonneg_right hscale_square (le_of_lt hs₂)
  have hscale_cube' : 24 * s₁ ^ 3 ≤ 24 * (2 * s₂) ^ 3 :=
    mul_le_mul_of_nonneg_left hscale_cube (by positivity)
  have hscale_shear' : 8 * (s₁ ^ 2 * s₂) ≤ 8 * ((2 * s₂) ^ 2 * s₂) :=
    mul_le_mul_of_nonneg_left hscale_shear (by positivity)
  calc
    ‖z.2.q - (z₂.2.q + (z.1 - z₂.1) • z₂.2.p)‖ <
        24 * s₁ ^ 3 + 8 * s₁ ^ 2 * s₂ + 8 * s₂ ^ 3 := by
      exact hsum
    _ ≤ 24 * (2 * s₂) ^ 3 + 8 * (2 * s₂) ^ 2 * s₂ + 8 * s₂ ^ 3 := by
      nlinarith
    _ = 232 * s₂ ^ 3 := by ring

end GKEK.Internal.Regularity

end
