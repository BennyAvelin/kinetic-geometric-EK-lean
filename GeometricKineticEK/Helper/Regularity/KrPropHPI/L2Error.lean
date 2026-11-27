/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # The L² error estimate for the kinetic Poincaré inequality -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

/-- A step in the proof of the kinetic Poincaré inequality with error; the finite-measure L²-to-L¹
estimate. -/
theorem hpi_integral_norm_le_l2 {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → E) (hf : MemLp f 2 μ) :
    (∫ x, ‖f x‖ ∂μ) ≤ (μ Set.univ).toReal ^ (1 / 2 : ℝ) * (eLpNorm f 2 μ).toReal := by
  have hf1 : MemLp f 1 μ := hf.mono_exponent (by norm_num)
  have hcompare : eLpNorm f 1 μ ≤ eLpNorm f 2 μ * (μ Set.univ) ^ (1 / 2 : ℝ) := by
    simpa [show (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ by norm_num] using
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ
        (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num)
        hf.aestronglyMeasurable)
  have hmass_ne_top : μ Set.univ ≠ ∞ := (measure_lt_top μ Set.univ).ne
  have hfactor_ne_top : (μ Set.univ) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hmass_ne_top
  have hproduct_ne_top : eLpNorm f 2 μ * (μ Set.univ) ^ (1 / 2 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hfactor_ne_top
  have hcompare_real :
      (eLpNorm f 1 μ).toReal ≤ (eLpNorm f 2 μ).toReal * (μ Set.univ).toReal ^ (1 / 2 : ℝ) := by
    calc
      (eLpNorm f 1 μ).toReal ≤ (eLpNorm f 2 μ * (μ Set.univ) ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hproduct_ne_top hcompare
      _ = (eLpNorm f 2 μ).toReal * (μ Set.univ).toReal ^ (1 / 2 : ℝ) := by
        rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]
  calc
    (∫ x, ‖f x‖ ∂μ) = (eLpNorm f 1 μ).toReal := by
      rw [← lpNorm_one_eq_integral_norm hf1.aestronglyMeasurable]
      rfl
    _ ≤ (μ Set.univ).toReal ^ (1 / 2 : ℝ) * (eLpNorm f 2 μ).toReal := by
      calc
        (eLpNorm f 1 μ).toReal ≤ (eLpNorm f 2 μ).toReal * (μ Set.univ).toReal ^ (1 / 2 : ℝ) :=
          hcompare_real
        _ = (μ Set.univ).toReal ^ (1 / 2 : ℝ) * (eLpNorm f 2 μ).toReal := by ring

end GKEK.Internal.Regularity
