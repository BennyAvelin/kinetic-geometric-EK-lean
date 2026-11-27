/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# A weighted pairing estimate for the kinetic force energy bound
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the weighted pairing
estimate. -/
theorem forceEnergyNonnegativeWeightPairing
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : Measure α) (F G : α → E) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (m : α → ℝ) (hm : AEStronglyMeasurable m μ) (A s : ℝ)
    (hA : 0 ≤ A) (hs : 0 < s)
    (hmb : ∀ᵐ x ∂μ, 0 ≤ m x ∧ m x ≤ A) :
    |∫ x, inner ℝ (F x) (m x • G x) ∂μ| ≤
      (s / 2) * ∫ x, m x * ‖G x‖ ^ 2 ∂μ +
        (A / (2 * s)) * (eLpNorm F 2 μ).toReal ^ 2 := by
  let r : α → ℝ := fun x => Real.sqrt (m x)
  let Fw : α → E := fun x => r x • F x
  let Gw : α → E := fun x => r x • G x
  have hr : AEStronglyMeasurable r μ := Real.continuous_sqrt.comp_aestronglyMeasurable hm
  have hFw : AEStronglyMeasurable Fw μ := hr.smul hF.aestronglyMeasurable
  have hGw : AEStronglyMeasurable Gw μ := hr.smul hG.aestronglyMeasurable
  have hFwBound : ∀ᵐ x ∂μ, ‖Fw x‖ ≤ Real.sqrt A * ‖F x‖ := by
    filter_upwards [hmb] with x hx
    rw [show Fw x = r x • F x by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx.2) (norm_nonneg _)
  have hGwBound : ∀ᵐ x ∂μ, ‖Gw x‖ ≤ Real.sqrt A * ‖G x‖ := by
    filter_upwards [hmb] with x hx
    rw [show Gw x = r x • G x by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hx.2) (norm_nonneg _)
  have hFwMem : MemLp Fw 2 μ := hF.of_le_mul hFw hFwBound
  have hGwMem : MemLp Gw 2 μ := hG.of_le_mul hGw hGwBound
  have hFwENorm : eLpNorm Fw 2 μ ≤ ENNReal.ofReal (Real.sqrt A) * eLpNorm F 2 μ :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hFw hFwBound 2
  have hFwNorm : (eLpNorm Fw 2 μ).toReal ≤ Real.sqrt A * (eLpNorm F 2 μ).toReal := by
    have hfinite : ENNReal.ofReal (Real.sqrt A) * eLpNorm F 2 μ < ∞ := by finiteness
    calc
      (eLpNorm Fw 2 μ).toReal ≤
          (ENNReal.ofReal (Real.sqrt A) * eLpNorm F 2 μ).toReal :=
        ENNReal.toReal_mono hfinite.ne hFwENorm
      _ = Real.sqrt A * (eLpNorm F 2 μ).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
  let Fw₂ : α →₂[μ] E := hFwMem.toLp Fw
  let Gw₂ : α →₂[μ] E := hGwMem.toLp Gw
  have hPair :
      ∫ x, inner ℝ (F x) (m x • G x) ∂μ = inner ℝ Fw₂ Gw₂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hFwMem.coeFn_toLp, hGwMem.coeFn_toLp, hmb] with x hFx hGx hx
    change Fw₂ x = Fw x at hFx
    change Gw₂ x = Gw x at hGx
    rw [hFx, hGx]
    change inner ℝ (F x) (m x • G x) = inner ℝ (r x • F x) (r x • G x)
    calc
      inner ℝ (F x) (m x • G x) = m x * inner ℝ (F x) (G x) := by
        simp [inner_smul_right]
      _ = (r x * r x) * inner ℝ (F x) (G x) := by
        rw [← Real.mul_self_sqrt hx.1]
      _ = inner ℝ (r x • F x) (r x • G x) := by
        simp [inner_smul_left, inner_smul_right, mul_comm, mul_left_comm]
  have hPairBound :
      |∫ x, inner ℝ (F x) (m x • G x) ∂μ| ≤ ‖Fw₂‖ * ‖Gw₂‖ := by
    rw [hPair, ← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  have hEnergy :
      ∫ x, m x * ‖G x‖ ^ 2 ∂μ = (eLpNorm Gw 2 μ).toReal ^ 2 := by
    calc
      ∫ x, m x * ‖G x‖ ^ 2 ∂μ = ∫ x, inner ℝ (Gw x) (Gw x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hmb] with x hx
        rw [real_inner_self_eq_norm_sq]
        simp only [Gw, r, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        rw [mul_pow, Real.sq_sqrt hx.1]
      _ = inner ℝ Gw₂ Gw₂ := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hGwMem.coeFn_toLp] with x hx
        change Gw₂ x = Gw x at hx
        rw [hx]
      _ = ‖Gw₂‖ ^ 2 := real_inner_self_eq_norm_sq _
      _ = (eLpNorm Gw 2 μ).toReal ^ 2 := by simp [Gw₂]
  have hGwNormSq : ‖Gw₂‖ ^ 2 = ∫ x, m x * ‖G x‖ ^ 2 ∂μ := by
    calc
      ‖Gw₂‖ ^ 2 = (eLpNorm Gw 2 μ).toReal ^ 2 := by simp [Gw₂]
      _ = ∫ x, m x * ‖G x‖ ^ 2 ∂μ := hEnergy.symm
  let X : ℝ := Real.sqrt A * (eLpNorm F 2 μ).toReal
  let Y : ℝ := ‖Gw₂‖
  have hX : 0 ≤ X := by
    dsimp [X]
    positivity
  have hY : 0 ≤ Y := norm_nonneg _
  have hYoung : X * Y ≤ (s / 2) * Y ^ 2 + (1 / (2 * s)) * X ^ 2 := by
    have hs' : 0 < 2 * s := by positivity
    have hbasic := two_mul_le_add_sq (s * Y) X
    have hmul : 2 * s * (X * Y) ≤ (s * Y) ^ 2 + X ^ 2 := by nlinarith
    calc
      X * Y = (2 * s * (X * Y)) / (2 * s) := by field_simp
      _ ≤ ((s * Y) ^ 2 + X ^ 2) / (2 * s) :=
        div_le_div_of_nonneg_right hmul (le_of_lt hs')
      _ = (s / 2) * Y ^ 2 + (1 / (2 * s)) * X ^ 2 := by
        field_simp [ne_of_gt hs]
  calc
    |∫ x, inner ℝ (F x) (m x • G x) ∂μ| ≤ ‖Fw₂‖ * ‖Gw₂‖ := hPairBound
    _ ≤ X * Y := by
      dsimp [X, Y, Fw₂]
      exact mul_le_mul_of_nonneg_right (by simpa using hFwNorm) (norm_nonneg _)
    _ ≤ (s / 2) * Y ^ 2 + (1 / (2 * s)) * X ^ 2 := hYoung
    _ = (s / 2) * ∫ x, m x * ‖G x‖ ^ 2 ∂μ +
        (A / (2 * s)) * (eLpNorm F 2 μ).toReal ^ 2 := by
      simp only [Y]
      rw [hGwNormSq]
      dsimp [X]
      rw [mul_pow, Real.sq_sqrt hA]
      ring

end GKEK.Internal.Cauchy
