/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundRemainderBounds

/-!
# Integrability of the longitudinal factor
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace GKEK.Internal.Examples.Defect

private theorem oscRemainder_measurable : Measurable GKEK.oscRemainder := by
  have hpow : Measurable (fun s : ℝ => s ^ 2) := measurable_id.pow_const 2
  have hinv : Measurable (fun s : ℝ => (s ^ 2)⁻¹) := hpow.inv
  have hsin : Measurable (fun s : ℝ => Real.sin ((s ^ 2)⁻¹)) :=
    Real.continuous_sin.measurable.comp hinv
  have hraw : Measurable (fun s : ℝ => s ^ 4 * Real.sin ((s ^ 2)⁻¹) / 4) := by
    exact ((measurable_id.pow_const 4).mul hsin).div_const 4
  change Measurable (fun s : ℝ => if s = 0 then 0 else s ^ 4 * Real.sin (s ^ 2)⁻¹ / 4)
  exact Measurable.ite (measurableSet_singleton 0) measurable_const hraw

private theorem oscRemainder_deriv_abs_le {s B : ℝ} (hs : s ≠ 0)
    (hB : |s| ≤ B) :
    |deriv GKEK.oscRemainder s| ≤ B ^ 3 + B / 2 := by
  have hderiv := remainder_bounds.2 s hs
  have hsin : |Real.sin ((s ^ 2)⁻¹)| ≤ 1 := Real.abs_sin_le_one _
  have hcos : |Real.cos ((s ^ 2)⁻¹)| ≤ 1 := Real.abs_cos_le_one _
  have hterm₁ : |s ^ 3 * Real.sin ((s ^ 2)⁻¹)| ≤ |s| ^ 3 := by
    rw [abs_mul, abs_pow]
    calc
      |s| ^ 3 * |Real.sin ((s ^ 2)⁻¹)| ≤ |s| ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hsin (by positivity)
      _ = |s| ^ 3 := by ring
  have hterm₂ : |(1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹)| ≤ |s| / 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ))]
    calc
      (1 / 2 : ℝ) * |s| * |Real.cos ((s ^ 2)⁻¹)| ≤ (1 / 2 : ℝ) * |s| * 1 := by
        gcongr
      _ = |s| / 2 := by ring
  have htriangle :
      |s ^ 3 * Real.sin ((s ^ 2)⁻¹) - (1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹)| ≤
        |s| ^ 3 + |s| / 2 := by
    calc
      _ ≤ |s ^ 3 * Real.sin ((s ^ 2)⁻¹)| +
          |(1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹)| := by
            calc
              _ ≤ |s ^ 3 * Real.sin ((s ^ 2)⁻¹) - 0| +
                  |0 - (1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹)| :=
                abs_sub_le _ _ _
              _ = _ := by simp
      _ ≤ |s| ^ 3 + |s| / 2 := add_le_add hterm₁ hterm₂
  calc
    |deriv GKEK.oscRemainder s| =
        |s ^ 3 * Real.sin ((s ^ 2)⁻¹) - (1 / 2 : ℝ) * s * Real.cos ((s ^ 2)⁻¹)| := by
          rw [hderiv]
    _ ≤ |s| ^ 3 + |s| / 2 := htriangle
    _ ≤ B ^ 3 + B / 2 := by
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg s) hB 3)
        (div_le_div_of_nonneg_right hB (by norm_num))

private theorem oscRemainder_active_subset_Icc (δ : ℝ) (hδ : 0 < δ) :
    {s : ℝ | valueBoundG s < 2 * δ} ⊆ Set.Icc (-(1 + 2 * δ)) (1 + 2 * δ) := by
  intro s hs
  have hs2 : s ^ 2 < 2 * δ := by simpa [valueBoundG] using hs
  have hBpos : 0 < 1 + 2 * δ := by positivity
  have hBsq : 2 * δ < (1 + 2 * δ) ^ 2 := by
    have hdiff : (1 + 2 * δ) ^ 2 - 2 * δ = 1 + 2 * δ + (2 * δ) ^ 2 := by ring
    rw [← sub_pos, hdiff]
    positivity
  have hsB : |s| < 1 + 2 * δ :=
    abs_lt_of_sq_lt_sq (lt_trans hs2 hBsq) hBpos.le
  exact ⟨(abs_lt.mp hsB).1.le, (abs_lt.mp hsB).2.le⟩

private theorem oscRemainder_weighted_abs_le {s ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hs : valueBoundG s < 2 * δ) (hs0 : s ≠ 0) :
    |Real.exp (-GKEK.oscRemainder s / ε) *
      (|deriv GKEK.oscRemainder s|)| ≤
        Real.exp (((1 + 2 * δ) ^ 4 / 4) / ε) *
          ((1 + 2 * δ) ^ 3 + (1 + 2 * δ) / 2) := by
  have hsB : |s| ≤ 1 + 2 * δ :=
    abs_le.mpr (oscRemainder_active_subset_Icc δ hδ hs)
  have hs4 : s ^ 4 ≤ (1 + 2 * δ) ^ 4 := by
    calc
      s ^ 4 = |s| ^ 4 := by
        calc
          s ^ 4 = |s ^ 4| := (abs_of_nonneg (by positivity : 0 ≤ s ^ 4)).symm
          _ = |s| ^ 4 := abs_pow s 4
      _ ≤ (1 + 2 * δ) ^ 4 := pow_le_pow_left₀ (abs_nonneg s) hsB 4
  have hrbound : |GKEK.oscRemainder s| ≤ (1 + 2 * δ) ^ 4 / 4 := by
    calc
      |GKEK.oscRemainder s| ≤ valueBoundG s ^ 2 / 4 := remainder_bounds.1 s
      _ = s ^ 4 / 4 := by simp [valueBoundG]; ring
      _ ≤ (1 + 2 * δ) ^ 4 / 4 := div_le_div_of_nonneg_right hs4 (by norm_num)
  have harg : -GKEK.oscRemainder s / ε ≤ ((1 + 2 * δ) ^ 4 / 4) / ε := by
    have hnum : -GKEK.oscRemainder s ≤ (1 + 2 * δ) ^ 4 / 4 :=
      (neg_le_abs _).trans hrbound
    exact div_le_div_of_nonneg_right hnum (le_of_lt hε)
  have hderiv : |deriv GKEK.oscRemainder s| ≤
      (1 + 2 * δ) ^ 3 + (1 + 2 * δ) / 2 :=
    oscRemainder_deriv_abs_le hs0 hsB
  calc
    |Real.exp (-GKEK.oscRemainder s / ε) *
        (|deriv GKEK.oscRemainder s|)| =
        Real.exp (-GKEK.oscRemainder s / ε) *
          |deriv GKEK.oscRemainder s| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (abs_nonneg _)]
    _ ≤ Real.exp (-GKEK.oscRemainder s / ε) *
          ((1 + 2 * δ) ^ 3 + (1 + 2 * δ) / 2) :=
            mul_le_mul_of_nonneg_left hderiv (le_of_lt (Real.exp_pos _))
    _ ≤ Real.exp (((1 + 2 * δ) ^ 4 / 4) / ε) *
          ((1 + 2 * δ) ^ 3 + (1 + 2 * δ) / 2) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (by positivity)

/-- Section (sec:ek-examples). The absolute derivative is measurable and integrable on bounded
intervals, and its Gibbs-weighted version is measurable and integrable on every positive active
sublevel. -/
theorem longitudinal_integrability :
    Measurable (fun s : ℝ => |deriv GKEK.oscRemainder s|) ∧
      (∀ a b : ℝ, a ≤ b →
        IntegrableOn (fun s : ℝ => |deriv GKEK.oscRemainder s|) (Set.Icc a b)) ∧
      ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        Measurable (fun s : {s : ℝ // valueBoundG s < 2 * δ} =>
          Real.exp (-GKEK.oscRemainder (s : ℝ) / ε) *
            |deriv GKEK.oscRemainder (s : ℝ)|) ∧
        IntegrableOn (fun s : ℝ =>
          Real.exp (-GKEK.oscRemainder s / ε) *
            |deriv GKEK.oscRemainder s|) {s | valueBoundG s < 2 * δ} := by
  have hmeasDeriv : Measurable (fun s : ℝ => |deriv GKEK.oscRemainder s|) :=
    (measurable_deriv GKEK.oscRemainder).abs
  have hmeasR : Measurable GKEK.oscRemainder := oscRemainder_measurable
  refine ⟨hmeasDeriv, ?_, ?_⟩
  · intro a b hab
    let B : ℝ := max |a| |b|
    have hbound : ∀ s ∈ Icc a b, s ≠ 0 →
        |deriv GKEK.oscRemainder s| ≤ B ^ 3 + B / 2 := by
      intro s hs hs0
      have hsB : |s| ≤ B := by
        apply abs_le.mpr
        constructor
        · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le a).trans hs.1)
        · exact hs.2.trans ((le_abs_self b).trans (le_max_right _ _))
      exact oscRemainder_deriv_abs_le hs0 hsB
    refine IntegrableOn.of_bound measure_Icc_lt_top hmeasDeriv.aestronglyMeasurable
      (B ^ 3 + B / 2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      (volume.restrict (Icc a b)).ae_ne (0 : ℝ)] with s hs hs0
    simpa only [Real.norm_eq_abs, abs_abs] using hbound s hs hs0
  · intro ε δ hε hδ
    have hmeasWeighted : Measurable (fun s : ℝ =>
        Real.exp (-GKEK.oscRemainder s / ε) *
          |deriv GKEK.oscRemainder s|) := by
      exact (Real.continuous_exp.measurable.comp (hmeasR.neg.div_const ε)).mul hmeasDeriv
    refine ⟨hmeasWeighted.comp measurable_subtype_coe, ?_⟩
    let B : ℝ := 1 + 2 * δ
    have hsubset : {s : ℝ | valueBoundG s < 2 * δ} ⊆ Icc (-B) B := by
      intro s hs
      simpa [B] using oscRemainder_active_subset_Icc δ hδ hs
    have hfinite : volume {s : ℝ | valueBoundG s < 2 * δ} < ⊤ := by
      exact (measure_mono hsubset).trans_lt
        (measure_Icc_lt_top (μ := volume) (a := -B) (b := B))
    have hactiveMeas : MeasurableSet {s : ℝ | valueBoundG s < 2 * δ} := by
      change MeasurableSet {s : ℝ | s ^ 2 < 2 * δ}
      exact (isOpen_lt (continuous_id.pow 2) continuous_const).measurableSet
    refine IntegrableOn.of_bound hfinite hmeasWeighted.aestronglyMeasurable
      (Real.exp ((B ^ 4 / 4) / ε) * (B ^ 3 + B / 2)) ?_
    filter_upwards [ae_restrict_mem hactiveMeas,
      (volume.restrict {s : ℝ | valueBoundG s < 2 * δ}).ae_ne (0 : ℝ)] with s hs hs0
    have hbound := oscRemainder_weighted_abs_le hε hδ (by simpa [valueBoundG] using hs) hs0
    simpa only [Real.norm_eq_abs, B] using hbound

end GKEK.Internal.Examples.Defect
