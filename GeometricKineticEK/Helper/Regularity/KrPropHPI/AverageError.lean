/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Error estimate for positive weighted averages

A step in the proof of the kinetic Poincaré inequality with error. -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

/-- A step in the proof of the kinetic Poincaré inequality with error, the stability estimate for
the positive weighted average used in the Poincaré inequality proof. -/
theorem hpi_weighted_positive_average_l1
    {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (v : ℝ) (hv : 0 < v) (ψ f u : α → ℝ)
    (hψ : AEStronglyMeasurable ψ ν)
    (hψrange : ∀ᵐ z ∂ν, 0 ≤ ψ z ∧ ψ z ≤ 1)
    (hfμ : Integrable f μ) (hfν : Integrable f ν)
    (huμ : Integrable u μ) (huν : Integrable u ν) :
    let M : (α → ℝ) → α → ℝ := fun h z =>
      max ((∫ w, (h z - h w) * ψ w ∂ν) / v) 0
    Integrable (M f) μ ∧ Integrable (M u) μ ∧
      |(∫ z, M f z ∂μ) - (∫ z, M u z ∂μ)| ≤
        ((ν Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μ) +
          (μ Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂ν)) / v := by
  let c : ℝ := ∫ w, ψ w ∂ν
  let kf : ℝ := ∫ w, f w * ψ w ∂ν
  let ku : ℝ := ∫ w, u w * ψ w ∂ν
  let M : (α → ℝ) → α → ℝ := fun h z =>
    max ((∫ w, (h z - h w) * ψ w ∂ν) / v) 0
  have hψabs : ∀ᵐ w ∂ν, ‖ψ w‖ ≤ 1 := by
    filter_upwards [hψrange] with w hw
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hψi : Integrable ψ ν := by
    refine (integrable_const (1 : ℝ)).mono' hψ ?_
    filter_upwards [hψabs] with w hw
    simpa only [Real.norm_eq_abs, Real.norm_eq_abs, abs_one] using hw
  have hfψi : Integrable (fun w => f w * ψ w) ν := hfν.mul_bdd hψ hψabs
  have huψi : Integrable (fun w => u w * ψ w) ν := huν.mul_bdd hψ hψabs
  have hinner (h : α → ℝ) (hhν : Integrable h ν)
      (hhψ : Integrable (fun w => h w * ψ w) ν) (z : α) :
      (∫ w, (h z - h w) * ψ w ∂ν) = h z * c - ∫ w, h w * ψ w ∂ν := by
    calc
      _ = ∫ w, (h z * ψ w - h w * ψ w) ∂ν := by
        congr 1
        funext w
        ring
      _ = (h z * ∫ w, ψ w ∂ν) - ∫ w, h w * ψ w ∂ν := by
        rw [integral_sub (hψi.const_mul (h z)) hhψ, integral_const_mul]
  have hreprF : ∀ z, M f z = max ((f z * c - kf) / v) 0 := by
    intro z
    dsimp [M, kf, c]
    rw [hinner f hfν hfψi z]
  have hreprU : ∀ z, M u z = max ((u z * c - ku) / v) 0 := by
    intro z
    dsimp [M, ku, c]
    rw [hinner u huν huψi z]
  have hc_nonneg : 0 ≤ c := by
    change 0 ≤ ∫ w, ψ w ∂ν
    exact integral_nonneg_of_ae (hψrange.mono fun _ hw => hw.1)
  have hc_le : c ≤ (ν Set.univ).toReal := by
    change (∫ w, ψ w ∂ν) ≤ (ν Set.univ).toReal
    calc
      (∫ w, ψ w ∂ν) ≤ ∫ _w : α, (1 : ℝ) ∂ν :=
        integral_mono_ae hψi (integrable_const 1) (hψrange.mono fun _ hw => hw.2)
      _ = (ν Set.univ).toReal := by rw [integral_const, Measure.real_def, smul_eq_mul, mul_one]
  have hdeltaνi : Integrable (fun w => ‖f w - u w‖) ν :=
    (hfν.sub huν).norm
  have hdeltaμi : Integrable (fun z => ‖f z - u z‖) μ :=
    (hfμ.sub huμ).norm
  have hkdiff : kf - ku = ∫ w, (f w - u w) * ψ w ∂ν := by
    dsimp [kf, ku]
    rw [← integral_sub hfψi huψi]
    congr 1
    funext w
    ring
  have hkdiff_bound : |kf - ku| ≤ ∫ w, ‖f w - u w‖ ∂ν := by
    rw [hkdiff]
    calc
      |∫ w, (f w - u w) * ψ w ∂ν| ≤
          ∫ w, |(f w - u w) * ψ w| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ w, ‖f w - u w‖ ∂ν := by
        apply integral_mono_ae
        · exact ((hfν.sub huν).mul_bdd hψ hψabs).norm
        · exact hdeltaνi
        · filter_upwards [hψabs] with w hw
          rw [abs_mul, Real.norm_eq_abs]
          calc
            |f w - u w| * |ψ w| ≤ |f w - u w| * 1 :=
              mul_le_mul_of_nonneg_left hw (abs_nonneg _)
            _ = ‖f w - u w‖ := by rw [mul_one, Real.norm_eq_abs]
  have hpoint (z : α) :
      |M f z - M u z| ≤
        ((ν Set.univ).toReal * ‖f z - u z‖ +
          ∫ w, ‖f w - u w‖ ∂ν) / v := by
    rw [hreprF z, hreprU z]
    calc
      |max ((f z * c - kf) / v) 0 - max ((u z * c - ku) / v) 0|
          ≤ |((f z * c - kf) / v) - ((u z * c - ku) / v)| := by
            simpa using abs_max_sub_max_le_max
              ((f z * c - kf) / v) 0 ((u z * c - ku) / v) 0
      _ = |((f z - u z) * c - (kf - ku)) / v| := by
            congr 1
            ring
      _ = |(f z - u z) * c - (kf - ku)| / v := by rw [abs_div, abs_of_pos hv]
      _ ≤ (‖f z - u z‖ * c + |kf - ku|) / v := by
            apply (div_le_div_of_nonneg_right _ hv.le)
            calc
              |(f z - u z) * c - (kf - ku)| ≤
                  |(f z - u z) * c| + |kf - ku| := abs_sub _ _
              _ = |f z - u z| * |c| + |kf - ku| := by rw [abs_mul]
              _ ≤ ‖f z - u z‖ * c + |kf - ku| := by
                rw [Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
      _ ≤ ((ν Set.univ).toReal * ‖f z - u z‖ +
            ∫ w, ‖f w - u w‖ ∂ν) / v := by
            apply div_le_div_of_nonneg_right _ hv.le
            apply add_le_add _ hkdiff_bound
            calc
              ‖f z - u z‖ * c = c * ‖f z - u z‖ := mul_comm _ _
              _ ≤ (ν Set.univ).toReal * ‖f z - u z‖ :=
                mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
  have hMfi : Integrable (M f) μ := by
    have hrepr : M f = fun z => max ((f z * c - kf) / v) 0 := funext hreprF
    rw [hrepr]
    exact ((hfμ.mul_const c).sub (integrable_const kf)).div_const v |>.pos_part
  have hMui : Integrable (M u) μ := by
    have hrepr : M u = fun z => max ((u z * c - ku) / v) 0 := funext hreprU
    rw [hrepr]
    exact ((huμ.mul_const c).sub (integrable_const ku)).div_const v |>.pos_part
  have hboundIntegrable : Integrable
      (fun z => ((ν Set.univ).toReal * ‖f z - u z‖ +
        ∫ w, ‖f w - u w‖ ∂ν) / v) μ := by
    exact ((hdeltaμi.const_mul (ν Set.univ).toReal).add
      (integrable_const (∫ w, ‖f w - u w‖ ∂ν))).div_const v
  have houter :
      (∫ z, |M f z - M u z| ∂μ) ≤
        ∫ z, ((ν Set.univ).toReal * ‖f z - u z‖ +
          ∫ w, ‖f w - u w‖ ∂ν) / v ∂μ := by
    apply integral_mono_ae
    · exact (hMfi.sub hMui).norm
    · exact hboundIntegrable
    · exact Filter.Eventually.of_forall hpoint
  refine ⟨hMfi, hMui, ?_⟩
  calc
    |(∫ z, M f z ∂μ) - (∫ z, M u z ∂μ)| =
        |∫ z, (M f z - M u z) ∂μ| := by
          rw [integral_sub hMfi hMui]
    _ ≤ ∫ z, |M f z - M u z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ z, ((ν Set.univ).toReal * ‖f z - u z‖ +
          ∫ w, ‖f w - u w‖ ∂ν) / v ∂μ := houter
    _ = ((ν Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂μ) +
          (μ Set.univ).toReal * (∫ z, ‖f z - u z‖ ∂ν)) / v := by
          rw [integral_div]
          rw [integral_add (hdeltaμi.const_mul (ν Set.univ).toReal)
            (integrable_const (∫ w, ‖f w - u w‖ ∂ν))]
          rw [integral_const_mul]
          simp only [integral_const, smul_eq_mul, Measure.real_def]

end GKEK.Internal.Regularity
