/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundRemainderBounds
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundOscillatoryIntegral
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundLongitudinalIntegrability
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Lower bound for the derivative mass
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace GKEK.Internal.Examples.Defect

private theorem derivativeMass_pointwise {s : ℝ} (hs : 0 < s) :
    (1 / 2 : ℝ) * (s * Real.cos ((s ^ 2)⁻¹) ^ 2) - s ^ 3 ≤
      |deriv GKEK.oscRemainder s| := by
  have hderiv := remainder_bounds.2 s (ne_of_gt hs)
  rw [hderiv]
  let u : ℝ := (s ^ 2)⁻¹
  let a : ℝ := s ^ 3 * Real.sin u
  let b : ℝ := (1 / 2 : ℝ) * s * Real.cos u
  have hsin : |Real.sin u| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos u| ≤ 1 := Real.abs_cos_le_one _
  have hcosSq : Real.cos u ^ 2 ≤ |Real.cos u| := by
    rw [← sq_abs, pow_two]
    exact mul_le_of_le_one_right (abs_nonneg _) hcos
  have ha : |a| ≤ s ^ 3 := by
    dsimp [a]
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ s ^ 3)]
    exact mul_le_of_le_one_right (by positivity : 0 ≤ s ^ 3) hsin
  have hb : (1 / 2 : ℝ) * (s * Real.cos u ^ 2) ≤ |b| := by
    have hbAbs : |b| = (1 / 2 : ℝ) * s * |Real.cos u| := by
      dsimp [b]
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)),
        abs_of_pos hs]
    rw [hbAbs]
    calc
      (1 / 2 : ℝ) * (s * Real.cos u ^ 2) =
          ((1 / 2 : ℝ) * s) * Real.cos u ^ 2 := by ring
      _ ≤ ((1 / 2 : ℝ) * s) * |Real.cos u| :=
        mul_le_mul_of_nonneg_left hcosSq (by positivity)
      _ = (1 / 2 : ℝ) * s * |Real.cos u| := by ring
  have hreverse : |b| - |a| ≤ |a - b| := by
    calc
      |b| - |a| ≤ |b - a| := abs_sub_abs_le_abs_sub b a
      _ = |a - b| := abs_sub_comm _ _
  dsimp [a, b, u] at *
  exact (sub_le_sub hb ha).trans hreverse

private theorem derivativeMass_cube_integrable {L : ℝ} (_hL : 0 < L) :
    IntegrableOn (fun s : ℝ => s ^ 3) (Ioc 0 L) := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    ((continuousOn_id.pow 3).aestronglyMeasurable measurableSet_Ioc) (L ^ 3) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (le_of_lt hs.1) 3)]
  exact pow_le_pow_left₀ (le_of_lt hs.1) hs.2 3

private theorem derivativeMass_cube_integral {L : ℝ} (hL : 0 ≤ L) :
    (∫ s in Ioc 0 L, s ^ 3) = L ^ 4 / 4 := by
  rw [← intervalIntegral.integral_of_le hL, integral_pow]
  norm_num

/-- Section (sec:ek-examples). Combining the cosine-square asymptotic with the integrated derivative
comparison gives an absolute quadratic lower bound for the mass of the derivative near zero. -/
theorem derivative_mass :
    ∃ K c L₀ : ℝ, 0 ≤ K ∧ 0 < c ∧ 0 < L₀ ∧
      ∀ L : ℝ, 0 < L → L < L₀ →
        (∫ s in Set.Ioc 0 L, |deriv GKEK.oscRemainder s|) ≥
            L ^ 2 / 8 - K * L ^ 4 ∧
          L ^ 2 / 8 - K * L ^ 4 ≥ c * L ^ 2 := by
  obtain ⟨Losc, C, hLosc, hC, hOsc⟩ := oscillatory_integral
  let K : ℝ := C / 2 + 1 / 4
  let c : ℝ := 1 / 16
  let L₀ : ℝ := min Losc (1 / (16 * K))
  have hKlower : 1 / 4 ≤ K := by
    dsimp [K]
    linarith
  have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hKlower
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hKlower
  have hL₀ : 0 < L₀ := by
    dsimp [L₀]
    exact lt_min hLosc (by positivity)
  refine ⟨K, c, L₀, hK, by norm_num [c], hL₀, ?_⟩
  intro L hL hLsmall
  have hLsmallOsc : L < Losc := lt_of_lt_of_le hLsmall (min_le_left _ _)
  obtain ⟨hOscInt, hOscBound⟩ := hOsc L hL hLsmallOsc
  obtain ⟨_, hDerivIntegrable, _⟩ := longitudinal_integrability
  have hDerivIcc := hDerivIntegrable 0 L hL.le
  have hDerivInt : IntegrableOn
      (fun s : ℝ => |deriv GKEK.oscRemainder s|) (Ioc 0 L) :=
    hDerivIcc.mono_set (by
      intro s hs
      exact ⟨hs.1.le, hs.2⟩)
  have hCubeInt := derivativeMass_cube_integrable hL
  have hHalfInt : IntegrableOn
      (fun s : ℝ => (1 / 2 : ℝ) * (s * Real.cos ((s ^ 2)⁻¹) ^ 2)) (Ioc 0 L) :=
    hOscInt.const_mul _
  have hComparatorInt : IntegrableOn
      (fun s : ℝ => (1 / 2 : ℝ) * (s * Real.cos ((s ^ 2)⁻¹) ^ 2) - s ^ 3)
      (Ioc 0 L) := hHalfInt.sub hCubeInt
  have hPointwise : ∀ s ∈ Ioc 0 L,
      (1 / 2 : ℝ) * (s * Real.cos ((s ^ 2)⁻¹) ^ 2) - s ^ 3 ≤
        |deriv GKEK.oscRemainder s| := by
    intro s hs
    exact derivativeMass_pointwise hs.1
  have hIntegralLower :=
    setIntegral_mono_on hComparatorInt hDerivInt measurableSet_Ioc hPointwise
  have hCubeValue := derivativeMass_cube_integral hL.le
  have hComparatorValue :
      (∫ s in Ioc 0 L,
        (1 / 2 : ℝ) * (s * Real.cos ((s ^ 2)⁻¹) ^ 2) - s ^ 3) =
        (1 / 2 : ℝ) * (∫ s in Ioc 0 L, s * Real.cos ((s ^ 2)⁻¹) ^ 2) -
          L ^ 4 / 4 := by
    rw [integral_sub hHalfInt.integrable hCubeInt.integrable, integral_const_mul, hCubeValue]
  have hOscLower : L ^ 2 / 4 - C * L ^ 4 ≤
      ∫ s in Ioc 0 L, s * Real.cos ((s ^ 2)⁻¹) ^ 2 := by
    have hAbsLower := (abs_le.mp hOscBound).1
    linarith
  have hHalfLower :=
    mul_le_mul_of_nonneg_left hOscLower (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hComparatorLower : L ^ 2 / 8 - K * L ^ 4 ≤
      ∫ s in Ioc 0 L,
        (1 / 2 : ℝ) * (s * Real.cos ((s ^ 2)⁻¹) ^ 2) - s ^ 3 := by
    rw [hComparatorValue]
    calc
      L ^ 2 / 8 - K * L ^ 4 =
          (1 / 2 : ℝ) * (L ^ 2 / 4 - C * L ^ 4) - L ^ 4 / 4 := by
            dsimp [K]
            ring
      _ ≤ (1 / 2 : ℝ) * (∫ s in Ioc 0 L,
          s * Real.cos ((s ^ 2)⁻¹) ^ 2) - L ^ 4 / 4 :=
            sub_le_sub_right hHalfLower _
  have hDerivativeLower : L ^ 2 / 8 - K * L ^ 4 ≤
      ∫ s in Ioc 0 L, |deriv GKEK.oscRemainder s| :=
    hComparatorLower.trans hIntegralLower
  have hLleOne : L ≤ 1 := by
    have hden : 1 ≤ 16 * K := by linarith [hKlower]
    have hcut : 1 / (16 * K) ≤ 1 := (div_le_one₀ (by positivity)).2 hden
    exact le_trans hLsmall.le (le_trans (min_le_right _ _) hcut)
  have hKL : K * L ≤ 1 / 16 := by
    calc
      K * L ≤ K * (1 / (16 * K)) :=
        mul_le_mul_of_nonneg_left (le_trans hLsmall.le (min_le_right _ _)) hK
      _ = 1 / 16 := by field_simp
  have hKLsq : K * L ^ 2 ≤ 1 / 16 := by
    calc
      K * L ^ 2 = (K * L) * L := by ring
      _ ≤ (1 / 16 : ℝ) * L := mul_le_mul_of_nonneg_right hKL (le_of_lt hL)
      _ ≤ (1 / 16 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hLleOne (by norm_num)
      _ = 1 / 16 := by ring
  have hQuartic : K * L ^ 4 ≤ (1 / 16 : ℝ) * L ^ 2 := by
    calc
      K * L ^ 4 = (K * L ^ 2) * L ^ 2 := by ring
      _ ≤ (1 / 16 : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right hKLsq (sq_nonneg L)
  have hQuadratic : L ^ 2 / 16 ≤ L ^ 2 / 8 - K * L ^ 4 := by
    linarith only [hQuartic]
  constructor
  · exact hDerivativeLower
  · change c * L ^ 2 ≤ L ^ 2 / 8 - K * L ^ 4
    dsimp [c]
    calc
      (1 / 16 : ℝ) * L ^ 2 = L ^ 2 / 16 := by ring
      _ ≤ L ^ 2 / 8 - K * L ^ 4 := hQuadratic

end GKEK.Internal.Examples.Defect

end
