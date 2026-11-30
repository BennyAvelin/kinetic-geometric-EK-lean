/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Basic.Sign.Basic

/-!
# Derivatives of absolute and signed real powers
-/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Examples.Std

private lemma absRpowDerivAt_ne {p u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.rpow |x| p)
      (p * Real.rpow |u| (p - 2) * u) u := by
  have hpow : HasDerivAt (fun x : ℝ => Real.rpow |x| p)
      ((SignType.sign u : ℝ) * p * Real.rpow |u| (p - 1)) u := by
    exact (hasDerivAt_abs hu).rpow_const (Or.inl (abs_ne_zero.mpr hu))
  have hpower : Real.rpow |u| (p - 1) = Real.rpow |u| (p - 2) * |u| := by
    calc
      Real.rpow |u| (p - 1) = Real.rpow |u| ((p - 2) + 1) := by congr 1; ring
      _ = Real.rpow |u| (p - 2) * |u| := Real.rpow_add_one (abs_ne_zero.mpr hu) _
  convert hpow using 1
  calc
      p * Real.rpow |u| (p - 2) * u =
          p * Real.rpow |u| (p - 2) * (|u| * SignType.sign u) := by rw [abs_mul_sign]
      _ = (SignType.sign u : ℝ) * p * Real.rpow |u| (p - 1) := by rw [hpower]; ring

private lemma absRpowMulIdDerivAt_ne {p u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.rpow |x| p * x)
      ((p + 1) * Real.rpow |u| p) u := by
  have hpow : HasDerivAt (fun x : ℝ => Real.rpow |x| p)
      ((SignType.sign u : ℝ) * p * Real.rpow |u| (p - 1)) u := by
    exact (hasDerivAt_abs hu).rpow_const (Or.inl (abs_ne_zero.mpr hu))
  have hpower : Real.rpow |u| (p - 1) * |u| = Real.rpow |u| p := by
    calc
      Real.rpow |u| (p - 1) * |u| = Real.rpow |u| ((p - 1) + 1) :=
        (Real.rpow_add_one (abs_ne_zero.mpr hu) (p - 1)).symm
      _ = Real.rpow |u| p := by congr 1; ring
  have hmul := hpow.mul (hasDerivAt_id u)
  have hcoeff :
      ((SignType.sign u : ℝ) * p * Real.rpow |u| (p - 1) * id u +
        Real.rpow |u| p * 1) = (p + 1) * Real.rpow |u| p := by
    simp only [id_def, mul_one]
    calc
      (SignType.sign u : ℝ) * p * Real.rpow |u| (p - 1) * u + Real.rpow |u| p =
          p * Real.rpow |u| (p - 1) * ((SignType.sign u : ℝ) * u) +
            Real.rpow |u| p := by ring
      _ = p * Real.rpow |u| (p - 1) * |u| + Real.rpow |u| p := by rw [sign_mul_self]
      _ = p * (Real.rpow |u| (p - 1) * |u|) + Real.rpow |u| p := by ring
      _ = p * Real.rpow |u| p + Real.rpow |u| p := by rw [hpower]
      _ = (p + 1) * Real.rpow |u| p := by ring
  exact hmul.congr_deriv hcoeff

private lemma absRpowDerivAt_zero {p : ℝ} (hp : 2 < p) :
    HasDerivAt (fun x : ℝ => Real.rpow |x| p) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun x : ℝ => Real.rpow |x| (p - 2) * x) 0 := by
    have hpowcont : Continuous (fun x : ℝ => Real.rpow |x| (p - 2)) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).comp continuous_abs
    exact (hpowcont.mul continuous_id).continuousAt
  have hzero : Real.rpow |(0 : ℝ)| (p - 2) * 0 = 0 := mul_zero _
  have hp0 : 0 < p := by linarith
  have hzeroPow : Real.rpow (0 : ℝ) p = 0 := Real.zero_rpow hp0.ne'
  have hlim : Tendsto (fun x : ℝ => Real.rpow |x| (p - 2) * x) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [hzero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : slope (fun x : ℝ => Real.rpow |x| p) 0 =ᶠ[𝓝[≠] 0]
      fun x => Real.rpow |x| (p - 2) * x := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    have hx0 : x ≠ 0 := hx
    have hpow : Real.rpow |x| p = Real.rpow |x| (p - 2) * Real.rpow |x| 2 := by
      calc
        Real.rpow |x| p = Real.rpow |x| ((p - 2) + 2) := by congr 1; ring
        _ = Real.rpow |x| (p - 2) * Real.rpow |x| 2 :=
          Real.rpow_add (abs_pos.mpr hx0) _ _
    have hsq : Real.rpow |x| (2 : ℝ) = x ^ 2 := by
      calc
        Real.rpow |x| (2 : ℝ) = |x| ^ (2 : ℕ) := Real.rpow_natCast |x| 2
        _ = x ^ 2 := sq_abs x
    rw [abs_zero, hzeroPow, sub_zero, hpow, hsq, sub_zero]
    field_simp
  exact Filter.Tendsto.congr' heq.symm hlim

private lemma absRpowMulIdDerivAt_zero {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun x : ℝ => Real.rpow |x| p * x) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun x : ℝ => Real.rpow |x| p) 0 := by
    have hpowcont : Continuous (fun x : ℝ => Real.rpow |x| p) :=
      (Real.continuous_rpow_const hp.le).comp continuous_abs
    exact hpowcont.continuousAt
  have hlim : Tendsto (fun x : ℝ => Real.rpow |x| p) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.zero_rpow (ne_of_gt hp)] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have heq : slope (fun x : ℝ => Real.rpow |x| p * x) 0 =ᶠ[𝓝[≠] 0]
      fun x => Real.rpow |x| p := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_def_field]
    have hx0 : x ≠ 0 := hx
    simp only [abs_zero, mul_zero, sub_zero]
    field_simp
  exact Filter.Tendsto.congr' heq.symm hlim

/-- The derivatives of absolute and signed real powers. For every real exponent greater than two,
both the absolute power and the signed absolute power have the stated derivatives, including at the
origin. -/
theorem absPowDerivatives {m u : ℝ} (hm : 2 < m) :
    HasDerivAt (fun x : ℝ => Real.rpow |x| m) (m * Real.rpow |u| (m - 2) * u) u ∧
      HasDerivAt (fun x : ℝ => Real.rpow |x| (m - 2) * x)
        ((m - 1) * Real.rpow |u| (m - 2)) u := by
  constructor
  · by_cases hu : u = 0
    · subst u
      have h := absRpowDerivAt_zero (p := m) (by linarith)
      simpa [Real.zero_rpow (by linarith : m - 2 ≠ 0)] using h
    · exact absRpowDerivAt_ne hu
  · by_cases hu : u = 0
    · subst u
      have h := absRpowMulIdDerivAt_zero (p := m - 2) (by linarith)
      simpa [Real.zero_rpow (by linarith : m - 2 ≠ 0)] using h
    · have h := absRpowMulIdDerivAt_ne (p := m - 2) hu
      convert h using 1
      ring

end GKEK.Internal.Examples.Std

end
