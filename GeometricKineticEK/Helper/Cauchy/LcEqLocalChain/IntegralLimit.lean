/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Basic

/-! # L¹ convergence and integral limits -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of the localized initial-value chain rule; this is the L¹ limit passage. -/
theorem lionsLocalChainIntegralLimit {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (F : α → ℝ) (Fn : ℕ → α → ℝ) (hF : Integrable F μ)
    (hL1 : Tendsto (fun n => eLpNorm (Fn n - F) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, Fn n x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)) := by
  have hsmall : ∀ᶠ n in atTop, eLpNorm (Fn n - F) 1 μ < 1 :=
    hL1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hDiffMem : ∀ᶠ n in atTop, MemLp (Fn n - F) 1 μ := by
    filter_upwards [hsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hDiffInt : ∀ᶠ n in atTop, Integrable (Fn n - F) μ := by
    filter_upwards [hDiffMem] with n hn
    exact memLp_one_iff_integrable.mp hn
  have hFnInt : ∀ᶠ n in atTop, Integrable (Fn n) μ := by
    filter_upwards [hDiffInt] with n hn
    simpa only [sub_add_cancel] using hn.add hF
  have hReal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL1
  have hError : Tendsto (fun n => ∫ x, ‖Fn n x - F x‖ ∂μ) atTop (𝓝 0) := by
    have hEq : (fun n => (eLpNorm (Fn n - F) 1 μ).toReal) =ᶠ[atTop]
        (fun n => ∫ x, ‖Fn n x - F x‖ ∂μ) := by
      filter_upwards [hDiffMem] with n hn
      change (eLpNorm (Fn n - F) 1 μ).toReal =
        ∫ x, ‖(Fn n - F) x‖ ∂μ
      rw [integral_norm_eq_lintegral_eNorm hn.aestronglyMeasurable,
        ← eLpNorm_one_eq_lintegral_eNorm hn.aestronglyMeasurable]
    exact hReal.congr' hEq
  have hBound : ∀ᶠ n in atTop,
      ‖(∫ x, Fn n x ∂μ) - ∫ x, F x ∂μ‖ ≤ ∫ x, ‖Fn n x - F x‖ ∂μ := by
    filter_upwards [hFnInt] with n hn
    rw [← integral_sub hn hF]
    exact norm_integral_le_integral_norm _
  have hNorm : Tendsto
      (fun n => ‖(∫ x, Fn n x ∂μ) - ∫ x, F x ∂μ‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hError
      (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      hBound
  have hDiff : Tendsto
      (fun n => (∫ x, Fn n x ∂μ) - ∫ x, F x ∂μ) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hNorm
  simpa only [sub_add_cancel, zero_add] using
    hDiff.add (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => ∫ x, F x ∂μ) atTop (𝓝 (∫ x, F x ∂μ)))

end GKEK.Internal.Cauchy
