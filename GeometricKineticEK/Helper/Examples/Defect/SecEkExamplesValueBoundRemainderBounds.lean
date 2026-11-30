/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.Defs
public import GeometricKineticEK.Frozen.Defs.oscRemainder
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Value and derivative bounds for the oscillatory remainder
-/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Examples.Defect

/-- Section (sec:ek-examples). The frozen remainder is bounded by `g^2 / 4` for `g(s) = s^2`, and
its derivative has the stated formula away from zero. -/
theorem remainder_bounds :
    (∀ s : ℝ, |GKEK.oscRemainder s| ≤ valueBoundG s ^ 2 / 4) ∧
      (∀ s : ℝ, s ≠ 0 →
        deriv GKEK.oscRemainder s =
          s ^ 3 * Real.sin ((s ^ 2)⁻¹) - (1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹)) := by
  constructor
  · intro s
    by_cases hs : s = 0
    · simp [GKEK.oscRemainder, valueBoundG, hs]
    · simp only [GKEK.oscRemainder, ite_eq_right hs, valueBoundG]
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hsin : |Real.sin ((s ^ 2)⁻¹)| ≤ 1 := Real.abs_sin_le_one _
      calc
        |s ^ 4| * |Real.sin ((s ^ 2)⁻¹)| / 4 ≤ |s ^ 4| * 1 / 4 := by
          apply (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).2
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hsin (abs_nonneg (s ^ 4)))
        _ = s ^ 4 / 4 := by
          rw [mul_one, abs_of_nonneg (by positivity : 0 ≤ s ^ 4)]
        _ = (s ^ 2) ^ 2 / 4 := by ring
  · intro s hs
    have hpow : HasDerivAt (fun x : ℝ => x ^ 4) (4 * s ^ 3) s := by
      convert hasDerivAt_pow 4 s using 1
    have hinv : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * s) / (s ^ 2) ^ 2) s := by
      convert (hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs) using 1
      ring
    have hsin : HasDerivAt (fun x : ℝ => Real.sin ((x ^ 2)⁻¹))
        (Real.cos ((s ^ 2)⁻¹) * (-(2 * s) / (s ^ 2) ^ 2)) s := by
      exact (Real.hasDerivAt_sin _).comp s hinv
    have hraw := (hpow.mul hsin).div_const 4
    have hformula :
        (4 * s ^ 3 * Real.sin ((s ^ 2)⁻¹) +
          s ^ 4 * (Real.cos ((s ^ 2)⁻¹) * (-(2 * s) / (s ^ 2) ^ 2))) / 4 =
          s ^ 3 * Real.sin ((s ^ 2)⁻¹) - (1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹) := by
      field_simp [hs]
      ring
    have hbase : HasDerivAt (fun x : ℝ => x ^ 4 * Real.sin ((x ^ 2)⁻¹) / 4)
        (s ^ 3 * Real.sin ((s ^ 2)⁻¹) - (1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹)) s := by
      apply hraw.congr_deriv hformula
    have hEq : (fun x : ℝ => GKEK.oscRemainder x) =ᶠ[𝓝 s]
        (fun x : ℝ => x ^ 4 * Real.sin ((x ^ 2)⁻¹) / 4) := by
      filter_upwards [eventually_ne_nhds hs] with x hx
      simp [GKEK.oscRemainder, hx]
    exact (hbase.congr_of_eventuallyEq hEq).deriv

end GKEK.Internal.Examples.Defect
