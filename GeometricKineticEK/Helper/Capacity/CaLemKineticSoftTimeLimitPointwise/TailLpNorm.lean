/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Tail `L²` norm decay on translated tails -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

/-- Helper for the time limit pointwise step in the proof of Lemma (ca:lem:kinetic-soft); the source
argument is. -/
private theorem kineticSoftTailLpNormToReal
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

private theorem kineticSoftTailLpNorm_le_of_integral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : Set X)
    (f : X → ℝ) (hf : MemLp f (2 : ℝ≥0∞) μ) (b : ℝ)
    (hb : 0 < b) (hI : ∫ x, f x ^ 2 ∂μ < b ^ 2) :
    eLpNorm f 2 (μ.restrict K) ≤ ENNReal.ofReal b := by
  have hroot : Real.sqrt (∫ x, f x ^ 2 ∂μ) < b := (Real.sqrt_lt' hb).2 hI
  calc
    eLpNorm f 2 (μ.restrict K) ≤ eLpNorm f 2 μ :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ ENNReal.ofReal b := by
      rw [← ENNReal.ofReal_toReal hf.eLpNorm_ne_top,
        kineticSoftTailLpNormToReal μ f hf]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hroot)

/-- If the squared `L²` norms tend to zero, then their norms are uniformly small on every
sufficiently late translated tail, also after restriction to `K`. The time limit pointwise step in
the proof of Lemma (ca:lem:kinetic-soft). -/
theorem kinetic_soft_tail_lp_norm_small
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (K : Set X)
    (w : ℝ → X → ℝ)
    (hmem : ∀ᶠ t in atTop, MemLp (w t) (2 : ℝ≥0∞) μ)
    (hL2 : Tendsto (fun t => ∫ x, (w t x) ^ 2 ∂μ) atTop (𝓝 0))
    (τ a : ℝ) (ha : 0 < a) :
    ∀ᶠ T in atTop,
      (⨆ t ∈ Ici (T - τ), eLpNorm (w t) 2 (μ.restrict K)) < ⊤ ∧
        (⨆ t ∈ Ici (T - τ), eLpNorm (w t) 2 (μ.restrict K)).toReal < a := by
  have haHalf : 0 < a / 2 := by linarith
  have hsmall :
      ∀ᶠ t in atTop, ∫ x, (w t x) ^ 2 ∂μ < (a / 2) ^ 2 := by
    have hnhds : (Iio ((a / 2) ^ 2) : Set ℝ) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (by positivity)
    filter_upwards [hL2.eventually hnhds] with t ht
    exact ht
  have hgood :
      ∀ᶠ t in atTop,
        MemLp (w t) (2 : ℝ≥0∞) μ ∧
          ∫ x, (w t x) ^ 2 ∂μ < (a / 2) ^ 2 := hmem.and hsmall
  rcases Filter.eventually_atTop.1 hgood with ⟨s, hs⟩
  have htail :
      ∀ᶠ T in atTop, ∀ t ∈ Ici (T - τ),
        eLpNorm (w t) 2 (μ.restrict K) ≤ ENNReal.ofReal (a / 2) := by
    apply Filter.eventually_atTop.mpr
    refine ⟨s + τ, ?_⟩
    intro T hT t ht
    have hTle : s ≤ T - τ := by linarith
    have ht0 : T - τ ≤ t := by simpa using ht
    have hgood_t := hs t (le_trans hTle ht0)
    exact kineticSoftTailLpNorm_le_of_integral μ K (w t) hgood_t.1 (a / 2)
      haHalf hgood_t.2
  filter_upwards [htail] with T htail
  have hsup :
      (⨆ t ∈ Ici (T - τ), eLpNorm (w t) 2 (μ.restrict K)) ≤
        ENNReal.ofReal (a / 2) := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    exact htail t ht
  refine ⟨lt_of_le_of_lt hsup ENNReal.ofReal_lt_top, ?_⟩
  have hreal := ENNReal.toReal_mono
    (a := ⨆ t ∈ Ici (T - τ), eLpNorm (w t) 2 (μ.restrict K))
    (b := ENNReal.ofReal (a / 2)) (ne_of_lt ENNReal.ofReal_lt_top) hsup
  rw [ENNReal.toReal_ofReal (by linarith : 0 ≤ a / 2)] at hreal
  exact lt_of_le_of_lt hreal (by linarith)

end GKEK.Internal.Capacity
