/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundOscillatoryTail
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# Oscillatory cosine-square integral
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace GKEK.Internal.Examples.Defect

private theorem oscillatoryIntegral_linear_integrable (L : ℝ) :
    IntegrableOn (fun s : ℝ => s) (Ioc 0 L) volume := by
  refine IntegrableOn.of_bound measure_Ioc_lt_top
    (continuousOn_id.aestronglyMeasurable measurableSet_Ioc) L ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [Real.norm_eq_abs, abs_of_pos hs.1]
  exact hs.2

private theorem oscillatoryIntegral_linear_value {L : ℝ} (hL : 0 ≤ L) :
    (∫ s in Ioc 0 L, s) = L ^ 2 / 2 := by
  rw [← intervalIntegral.integral_of_le hL, integral_id]
  simp

/-- Section (sec:ek-examples). Use `cos² u = (1 + cos (2u))/2`; the first term integrates exactly
and the second is controlled by `oscillatory_tail`. -/
theorem oscillatory_integral :
    ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ L : ℝ, 0 < L → L < L₀ →
      IntegrableOn (fun s : ℝ => s * Real.cos ((s ^ 2)⁻¹) ^ 2) (Ioc 0 L) ∧
        |(∫ s in Ioc 0 L, s * Real.cos ((s ^ 2)⁻¹) ^ 2) - L ^ 2 / 4| ≤ C * L ^ 4 := by
  obtain ⟨Lt, Ct, hLt, hCt, hTail⟩ := oscillatory_tail
  refine ⟨min 1 Lt, Ct / 2, lt_min (by norm_num) hLt, div_nonneg hCt (by norm_num), ?_⟩
  intro L hL hLsmall
  have hLlt : L < Lt := lt_of_lt_of_le hLsmall (min_le_right 1 Lt)
  obtain ⟨hTailInt, hTailBound⟩ := hTail L hL hLlt
  have hLinearInt := oscillatoryIntegral_linear_integrable L
  have hLinearHalf : IntegrableOn (fun s : ℝ => (1 / 2 : ℝ) * s) (Ioc 0 L) :=
    hLinearInt.const_mul _
  have hTailHalf : IntegrableOn
      (fun s : ℝ => (1 / 2 : ℝ) * (s * Real.cos (2 * (s ^ 2)⁻¹))) (Ioc 0 L) :=
    hTailInt.const_mul _
  have hPoint (s : ℝ) :
      s * Real.cos ((s ^ 2)⁻¹) ^ 2 =
        (1 / 2 : ℝ) * s + (1 / 2 : ℝ) * (s * Real.cos (2 * (s ^ 2)⁻¹)) := by
    rw [Real.cos_sq]
    ring
  have hSplitIntegrable : IntegrableOn
      (fun s : ℝ => (1 / 2 : ℝ) * s +
        (1 / 2 : ℝ) * (s * Real.cos (2 * (s ^ 2)⁻¹))) (Ioc 0 L) :=
    hLinearHalf.add hTailHalf
  have hIntegrable : IntegrableOn
      (fun s : ℝ => s * Real.cos ((s ^ 2)⁻¹) ^ 2) (Ioc 0 L) :=
    hSplitIntegrable.congr_fun (by
      intro s hs
      exact (hPoint s).symm) measurableSet_Ioc
  have hSplitValue :
      (∫ s in Ioc 0 L, s * Real.cos ((s ^ 2)⁻¹) ^ 2) =
        (1 / 2 : ℝ) * (∫ s in Ioc 0 L, s) +
          (1 / 2 : ℝ) * (∫ s in Ioc 0 L, s * Real.cos (2 * (s ^ 2)⁻¹)) := by
    calc
      _ = ∫ s in Ioc 0 L,
          ((1 / 2 : ℝ) * s + (1 / 2 : ℝ) * (s * Real.cos (2 * (s ^ 2)⁻¹))) :=
        integral_congr_ae (Filter.Eventually.of_forall hPoint)
      _ = (∫ s in Ioc 0 L, (1 / 2 : ℝ) * s) +
          (∫ s in Ioc 0 L, (1 / 2 : ℝ) * (s * Real.cos (2 * (s ^ 2)⁻¹))) :=
        integral_add hLinearHalf.integrable hTailHalf.integrable
      _ = (1 / 2 : ℝ) * (∫ s in Ioc 0 L, s) +
          (1 / 2 : ℝ) * (∫ s in Ioc 0 L, s * Real.cos (2 * (s ^ 2)⁻¹)) := by
        rw [integral_const_mul, integral_const_mul]
  have hLinearValue : (∫ s in Ioc 0 L, s) = L ^ 2 / 2 :=
    oscillatoryIntegral_linear_value hL.le
  have hValue :
      (∫ s in Ioc 0 L, s * Real.cos ((s ^ 2)⁻¹) ^ 2) =
        L ^ 2 / 4 +
          (1 / 2 : ℝ) * (∫ s in Ioc 0 L, s * Real.cos (2 * (s ^ 2)⁻¹)) := by
    rw [hSplitValue, hLinearValue]
    ring
  refine ⟨hIntegrable, ?_⟩
  rw [hValue]
  have hDiff :
      (L ^ 2 / 4 + (1 / 2 : ℝ) * (∫ s in Ioc 0 L,
        s * Real.cos (2 * (s ^ 2)⁻¹))) - L ^ 2 / 4 =
        (1 / 2 : ℝ) * (∫ s in Ioc 0 L, s * Real.cos (2 * (s ^ 2)⁻¹)) := by ring
  rw [hDiff, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc
    (1 / 2 : ℝ) * |∫ s in Ioc 0 L, s * Real.cos (2 * (s ^ 2)⁻¹)| ≤
        (1 / 2 : ℝ) * (Ct * L ^ 4) := by
          exact mul_le_mul_of_nonneg_left hTailBound (by norm_num)
    _ = Ct / 2 * L ^ 4 := by ring

end GKEK.Internal.Examples.Defect

end
