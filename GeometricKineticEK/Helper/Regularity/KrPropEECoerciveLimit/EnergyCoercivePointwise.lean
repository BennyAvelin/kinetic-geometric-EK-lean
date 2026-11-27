/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs

/-! # Pointwise absorption for the coercive energy estimate

The coercive limit step in the proof of the kinetic energy estimate. -/

@[expose] public section

namespace GKEK.Internal.Regularity

-- The pointwise proof expands two parameterized Young estimates and combines their
-- polynomial consequences with the energy inequality.
set_option maxHeartbeats 400000 in
-- The two rational Young estimates are normalized together with the full target inequality.
/-- The coercive limit step in the proof of the kinetic energy estimate: the ellipticity and
coefficient bounds absorb the two mixed terms in the tested energy inequality. -/
theorem energy_coercive_pointwise {d : ℕ} {lam Λ C a c u s Tψ Tχ : ℝ}
    {A : GKEK.Pos d →L[ℝ] GKEK.Pos d} {B g D : GKEK.Pos d}
    (hlam : 0 < lam) (hΛ : 0 ≤ Λ) (hC : 1 ≤ C) (hCΛ : 4 * Λ ^ 2 / lam ≤ C)
    (ha : 0 ≤ a ∧ a ≤ 1) (hc : 0 ≤ c) (hu : 0 ≤ u)
    (hA : ‖A‖ ≤ Λ) (hB : ‖B‖ ≤ Λ)
    (hell : lam * ‖g‖ ^ 2 ≤ inner ℝ (A g) g) (hT : Tψ ≤ |Tχ|) :
    let p := a * c
    (lam / 2) * (p ^ 2 * ‖g‖ ^ 2) +
      ((1 / 2 : ℝ) * (u ^ 2 * Tψ) - 2 * (p * u * inner ℝ (A g) (a • D)) +
        p ^ 2 * u * (inner ℝ B g + s)) ≤
      p ^ 2 * inner ℝ (A g) g +
        C * (u ^ 2 * (|Tχ| + ‖D‖ ^ 2 + c ^ 2)) + c ^ 2 * u * |s| := by
  dsimp only
  set p : ℝ := a * c with hp
  let x : ℝ := p * ‖g‖
  let y : ℝ := u * ‖D‖
  let w : ℝ := c * u
  have hp_nonneg : 0 ≤ p := by rw [hp]; exact mul_nonneg ha.1 hc
  have ha_sq_le : a ^ 2 ≤ a := by
    nlinarith [mul_nonneg ha.1 (sub_nonneg.mpr ha.2)]
  have ha_sq_le_one : a ^ 2 ≤ 1 := by
    have hleft : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
    have hright : 0 ≤ 1 + a := by linarith [ha.1]
    nlinarith [mul_nonneg hleft hright]
  have hpa : p * a ≤ p := by
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_right ha_sq_le hc]
  have hp2c : p ^ 2 ≤ p * c := by
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_right ha_sq_le (sq_nonneg c)]
  have hp2 : p ^ 2 ≤ c ^ 2 := by
    rw [hp]
    nlinarith [mul_le_mul_of_nonneg_right ha_sq_le_one (sq_nonneg c)]
  have hAop : ‖A g‖ ≤ Λ * ‖g‖ := by
    calc
      ‖A g‖ ≤ ‖A‖ * ‖g‖ := ContinuousLinearMap.le_opNorm A g
      _ ≤ Λ * ‖g‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  have hAsmul : ‖a • D‖ = a * ‖D‖ := by
    simp [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
  have hinnerA : |inner ℝ (A g) (a • D)| ≤ Λ * ‖g‖ * (a * ‖D‖) := by
    calc
      |inner ℝ (A g) (a • D)| ≤ ‖A g‖ * ‖a • D‖ := abs_real_inner_le_norm _ _
      _ ≤ Λ * ‖g‖ * (a * ‖D‖) := by
        rw [hAsmul]
        exact mul_le_mul_of_nonneg_right hAop (mul_nonneg ha.1 (norm_nonneg _))
  have hinnerB : |inner ℝ B g| ≤ Λ * ‖g‖ := by
    calc
      |inner ℝ B g| ≤ ‖B‖ * ‖g‖ := abs_real_inner_le_norm _ _
      _ ≤ Λ * ‖g‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
  have hEllp : lam * x ^ 2 ≤ p ^ 2 * inner ℝ (A g) g := by
    calc
      lam * x ^ 2 = p ^ 2 * (lam * ‖g‖ ^ 2) := by dsimp [x]; ring
      _ ≤ p ^ 2 * inner ℝ (A g) g :=
        mul_le_mul_of_nonneg_left hell (sq_nonneg p)
  have htransport :
      (1 / 2 : ℝ) * (u ^ 2 * Tψ) ≤ (1 / 2 : ℝ) * (u ^ 2 * |Tχ|) := by
    have hmul := mul_le_mul_of_nonneg_left hT (sq_nonneg u)
    nlinarith [hmul]
  have hdiffusion :
      -2 * (p * u * inner ℝ (A g) (a • D)) ≤ 2 * Λ * (x * y) := by
    have hinnerLower : -inner ℝ (A g) (a • D) ≤ Λ * ‖g‖ * (a * ‖D‖) := by
      have hb := (abs_le.mp hinnerA).1
      linarith
    have hscaled := mul_le_mul_of_nonneg_left hinnerLower
      (show 0 ≤ 2 * p * u by positivity)
    have hcoeff := mul_le_mul_of_nonneg_right hpa
      (show 0 ≤ 2 * Λ * u * ‖g‖ * ‖D‖ by positivity)
    dsimp [x, y]
    nlinarith [hscaled, hcoeff]
  have hdrift : p ^ 2 * u * inner ℝ B g ≤ Λ * (x * w) := by
    have hinnerUpper : inner ℝ B g ≤ Λ * ‖g‖ := (abs_le.mp hinnerB).2
    have hscaled := mul_le_mul_of_nonneg_left hinnerUpper
      (mul_nonneg (sq_nonneg p) hu)
    have hcoeff := mul_le_mul_of_nonneg_right hp2c
      (show 0 ≤ Λ * ‖g‖ * u by positivity)
    dsimp [x, w]
    nlinarith [hscaled, hcoeff]
  have hsource : p ^ 2 * u * s ≤ c ^ 2 * u * |s| := by
    have hs := mul_le_mul_of_nonneg_left (le_abs_self s)
      (mul_nonneg (sq_nonneg p) hu)
    have hpabs := mul_le_mul_of_nonneg_right hp2
      (show 0 ≤ u * |s| by positivity)
    nlinarith [hs, hpabs]
  have hLambdaQuot : Λ ^ 2 / lam ≤ C := by
    have hnonneg : 0 ≤ Λ ^ 2 / lam := div_nonneg (sq_nonneg Λ) hlam.le
    have hfour : 4 * (Λ ^ 2 / lam) ≤ C := by
      calc
        4 * (Λ ^ 2 / lam) = 4 * Λ ^ 2 / lam := by ring
        _ ≤ C := hCΛ
    linarith
  have hYoung1 : 2 * Λ * (x * y) ≤ lam / 4 * x ^ 2 + C * y ^ 2 := by
    have hsq : 0 ≤ ((lam * x / 2 - 2 * Λ * y) ^ 2) / lam :=
      div_nonneg (sq_nonneg _) hlam.le
    have heq : ((lam * x / 2 - 2 * Λ * y) ^ 2) / lam =
        lam / 4 * x ^ 2 - 2 * Λ * (x * y) + (4 * Λ ^ 2 / lam) * y ^ 2 := by
      field_simp [ne_of_gt hlam]
      ring
    rw [heq] at hsq
    have hweight := mul_le_mul_of_nonneg_right hCΛ (sq_nonneg y)
    linarith [hsq, hweight]
  have hYoung2 : Λ * (x * w) ≤ lam / 4 * x ^ 2 + C * w ^ 2 := by
    have hsq : 0 ≤ ((lam * x / 2 - Λ * w) ^ 2) / lam :=
      div_nonneg (sq_nonneg _) hlam.le
    have heq : ((lam * x / 2 - Λ * w) ^ 2) / lam =
        lam / 4 * x ^ 2 - Λ * (x * w) + (Λ ^ 2 / lam) * w ^ 2 := by
      field_simp [ne_of_gt hlam]
      ring
    rw [heq] at hsq
    have hweight := mul_le_mul_of_nonneg_right hLambdaQuot (sq_nonneg w)
    linarith [hsq, hweight]
  have habsorb :
      lam / 2 * x ^ 2 + 2 * Λ * (x * y) + Λ * (x * w) ≤
        lam * x ^ 2 + C * (y ^ 2 + w ^ 2) := by
    linarith [hYoung1, hYoung2]
  have hx : x ^ 2 = p ^ 2 * ‖g‖ ^ 2 := by dsimp [x]; ring
  have hy : y ^ 2 = u ^ 2 * ‖D‖ ^ 2 := by dsimp [y]; ring
  have hw : w ^ 2 = c ^ 2 * u ^ 2 := by dsimp [w]; ring
  have hforce :
      -2 * (p * u * inner ℝ (A g) (a • D)) +
        p ^ 2 * u * (inner ℝ B g + s) ≤
      2 * Λ * (x * y) + Λ * (x * w) + c ^ 2 * u * |s| := by
    have heq : p ^ 2 * u * (inner ℝ B g + s) =
        p ^ 2 * u * inner ℝ B g + p ^ 2 * u * s := by ring
    rw [heq]
    linarith [hdiffusion, hdrift, hsource]
  have htested :
      (lam / 2) * (p ^ 2 * ‖g‖ ^ 2) +
        ((1 / 2 : ℝ) * (u ^ 2 * Tψ) -
          2 * (p * u * inner ℝ (A g) (a • D)) +
          p ^ 2 * u * (inner ℝ B g + s)) ≤
      lam / 2 * x ^ 2 + (1 / 2 : ℝ) * (u ^ 2 * |Tχ|) +
        2 * Λ * (x * y) + Λ * (x * w) + c ^ 2 * u * |s| := by
    rw [hx]
    linarith [htransport, hforce]
  have hcutoff :
      (1 / 2 : ℝ) * (u ^ 2 * |Tχ|) ≤ C * (u ^ 2 * |Tχ|) := by
    have hnonneg : 0 ≤ u ^ 2 * |Tχ| := by positivity
    have hweight := mul_le_mul_of_nonneg_right hC hnonneg
    calc
      (1 / 2 : ℝ) * (u ^ 2 * |Tχ|) ≤ 1 * (u ^ 2 * |Tχ|) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnonneg
      _ ≤ C * (u ^ 2 * |Tχ|) := hweight
  calc
    (lam / 2) * (p ^ 2 * ‖g‖ ^ 2) +
        ((1 / 2 : ℝ) * (u ^ 2 * Tψ) -
          2 * (p * u * inner ℝ (A g) (a • D)) +
          p ^ 2 * u * (inner ℝ B g + s))
        ≤ lam / 2 * x ^ 2 + (1 / 2 : ℝ) * (u ^ 2 * |Tχ|) +
          2 * Λ * (x * y) + Λ * (x * w) + c ^ 2 * u * |s| := htested
    _ ≤ lam * x ^ 2 + C * (u ^ 2 * |Tχ|) + C * (y ^ 2 + w ^ 2) +
          c ^ 2 * u * |s| := by
      linarith [habsorb, hcutoff]
    _ ≤ p ^ 2 * inner ℝ (A g) g + C * (u ^ 2 * |Tχ|) +
          C * (y ^ 2 + w ^ 2) + c ^ 2 * u * |s| := by
      linarith [hEllp]
    _ = p ^ 2 * inner ℝ (A g) g +
          C * (u ^ 2 * (|Tχ| + ‖D‖ ^ 2 + c ^ 2)) + c ^ 2 * u * |s| := by
      rw [hy, hw]
      ring

end GKEK.Internal.Regularity
