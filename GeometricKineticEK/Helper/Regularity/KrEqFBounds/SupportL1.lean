/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The support (L^1) estimate for localized forcing -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

/-- A step in the proof of the localized forcing bounds; the support Cauchy--Schwarz estimate. -/
theorem integral_norm_le_of_support_measure_le_sq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {K : Set α} {F : α → E} {D : ℝ}
    (hFK : Function.support F ⊆ K) (hF : MemLp F 2 μ) (hD : 0 ≤ D)
    (hvol : μ K ≤ ENNReal.ofReal (D ^ 2)) :
    (∫ z, ‖F z‖ ∂μ) ≤ D * (eLpNorm F 2 μ).toReal := by
  let ν : Measure α := μ.restrict K
  have hFν : MemLp F 2 ν := hF.mono_measure Measure.restrict_le_self
  have hmass : ν Set.univ ≤ ENNReal.ofReal (D ^ 2) := by
    simpa [ν] using hvol
  have hmass_ne_top : ν Set.univ ≠ ∞ := ne_of_lt (lt_of_le_of_lt hmass ENNReal.ofReal_lt_top)
  have hmass_real : (ν Set.univ).toReal ≤ D ^ 2 := by
    calc
      (ν Set.univ).toReal ≤ (ENNReal.ofReal (D ^ 2)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
      _ = D ^ 2 := ENNReal.toReal_ofReal (sq_nonneg D)
  have hmeasure_factor : Real.sqrt ((ν Set.univ).toReal) ≤ D := by
    rw [Real.sqrt_le_iff]
    exact ⟨hD, hmass_real⟩
  have hcompare : eLpNorm F 1 ν ≤ eLpNorm F 2 ν * (ν Set.univ) ^ (1 / 2 : ℝ) := by
    simpa [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num)
        hFν.aestronglyMeasurable)
  have hfactor_ne_top : (ν Set.univ) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hmass_ne_top
  have hproduct_ne_top : eLpNorm F 2 ν * (ν Set.univ) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top hFν.eLpNorm_ne_top hfactor_ne_top
  have hcompare_real : (eLpNorm F 1 ν).toReal ≤
      (eLpNorm F 2 ν).toReal * Real.sqrt ((ν Set.univ).toReal) := by
    calc
      (eLpNorm F 1 ν).toReal ≤
          (eLpNorm F 2 ν * (ν Set.univ) ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hproduct_ne_top hcompare
      _ = (eLpNorm F 2 ν).toReal * Real.sqrt ((ν Set.univ).toReal) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  have hL2 : (eLpNorm F 2 ν).toReal ≤ (eLpNorm F 2 μ).toReal := by
    exact ENNReal.toReal_mono hF.eLpNorm_ne_top
      (eLpNorm_mono_measure F Measure.restrict_le_self)
  have hvanish : ∀ z, z ∉ K → ‖F z‖ = 0 := by
    intro z hz
    have hz_not_support : z ∉ Function.support F := fun hzF => hz (hFK hzF)
    have hFz : F z = 0 := by
      by_contra hFz
      exact hz_not_support (by simpa [Function.support] using hFz)
    simp [hFz]
  have hfull : (∫ z, ‖F z‖ ∂μ) = ∫ z, ‖F z‖ ∂ν := by
    change (∫ z, ‖F z‖ ∂μ) = ∫ z in K, ‖F z‖ ∂μ
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero hvanish).symm
  calc
    (∫ z, ‖F z‖ ∂μ) = (eLpNorm F 1 ν).toReal := by
      rw [hfull, ← lpNorm_one_eq_integral_norm hFν.aestronglyMeasurable]
      rfl
    _ ≤ (eLpNorm F 2 ν).toReal * Real.sqrt ((ν Set.univ).toReal) := hcompare_real
    _ ≤ (eLpNorm F 2 μ).toReal * D :=
      mul_le_mul hL2 hmeasure_factor (by positivity) (by positivity)
    _ = D * (eLpNorm F 2 μ).toReal := by ring

end GKEK.Internal.Regularity
