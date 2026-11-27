/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropLocGainWholeSpaceApplications
public import GeometricKineticEK.Helper.Regularity.KrEqGainTransl
public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback

/-! # Localized gain of integrability and position translations -/

@[expose] public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology

namespace GKEK.Internal.Regularity

private theorem locGainMapRestrict {d : ℕ}
    (Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (c : ℝ≥0∞) (hΦ : Measurable Φ)
    (hmap : Measure.map Φ volume = c • volume)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E) :
    Measure.map Φ (volume.restrict (Φ ⁻¹' E)) = c • volume.restrict E := by
  apply Measure.ext
  intro F hF
  have hsets : Φ ⁻¹' F ∩ Φ ⁻¹' E = Φ ⁻¹' (E ∩ F) := by
    ext z
    simp [and_comm]
  calc
    Measure.map Φ (volume.restrict (Φ ⁻¹' E)) F =
        volume (Φ ⁻¹' F ∩ Φ ⁻¹' E) := by
          rw [Measure.map_apply hΦ hF, Measure.restrict_apply (hΦ hF)]
    _ = c * volume (E ∩ F) := by
          rw [hsets]
          have hm := congrArg (fun μ : Measure (ℝ × GKEK.Phase d) => μ (E ∩ F)) hmap
          rw [Measure.map_apply hΦ (hE.inter hF), smul_apply, smul_eq_mul] at hm
          exact hm
    _ = (c • volume.restrict E) F := by
          rw [smul_apply, Measure.restrict_apply hF, smul_eq_mul]
          rw [Set.inter_comm E F]

private theorem locGainLpNormPullback {d : ℕ}
    (Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (c : ℝ≥0∞) (hΦ : Measurable Φ)
    (hmap : Measure.map Φ volume = c • volume)
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (F : ℝ × GKEK.Phase d → ℝ) (q : ℝ≥0∞)
    (hq0 : q ≠ 0) (hqtop : q ≠ ∞)
    (hF : AEStronglyMeasurable F (volume.restrict E)) :
    eLpNorm (F ∘ Φ) q (volume.restrict (Φ ⁻¹' E)) =
      c ^ (1 / q).toReal * eLpNorm F q (volume.restrict E) := by
  let hmapR := locGainMapRestrict Φ c hΦ hmap E hE
  have hFmap : AEStronglyMeasurable F
      (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := by
    rw [hmapR]
    exact hF.mono_ac Measure.smul_absolutelyContinuous
  have hnorm := eLpNorm_map_measure (p := q) hFmap hΦ.aemeasurable
  calc
    eLpNorm (F ∘ Φ) q (volume.restrict (Φ ⁻¹' E)) =
        eLpNorm F q (Measure.map Φ (volume.restrict (Φ ⁻¹' E))) := hnorm.symm
    _ = c ^ (1 / q).toReal * eLpNorm F q (volume.restrict E) := by
      rw [hmapR, eLpNorm_smul_measure_of_ne_zero_of_ne_top hq0 hqtop]
      simp only [smul_eq_mul]

private theorem locGainLpNormPullbackToReal {d : ℕ}
    (R : ℝ) (hR : 0 < R) (z₀ : ℝ × GKEK.Phase d)
    (E E₁ : Set (ℝ × GKEK.Phase d))
    (hE : MeasurableSet E)
    (F : ℝ × GKEK.Phase d → ℝ) (p : ℝ) (hp : 0 < p)
    (hF : MemLp F (ENNReal.ofReal p) (volume.restrict E))
    (hpre : (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR z)) ⁻¹' E = E₁) :
    (eLpNorm (fun z => F (GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR z))) (ENNReal.ofReal p)
        (volume.restrict E₁)).toReal =
      R ^ (-((4 * (d : ℝ) + 2) / p)) *
        (eLpNorm F (ENNReal.ofReal p) (volume.restrict E)).toReal := by
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation R hR z)
  let c : ℝ≥0∞ := ENNReal.ofReal (R⁻¹ ^ (4 * d + 2))
  have hΦ : Measurable Φ := by
    change Measurable (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR z))
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap : Measure.map Φ volume = c • volume := by
    simpa [Φ, c] using pullbackMapVolume R hR z₀
  have hnorm := locGainLpNormPullback Φ c hΦ hmap E hE F
    (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.mpr hp) (by simp)
    hF.aestronglyMeasurable
  have hpreΦ : Φ ⁻¹' E = E₁ := by simpa [Φ] using hpre
  have hnorm' : eLpNorm (F ∘ Φ) (ENNReal.ofReal p)
      (volume.restrict E₁) = c ^ (1 / (ENNReal.ofReal p)).toReal *
        eLpNorm F (ENNReal.ofReal p) (volume.restrict E) := by
    simpa [hpreΦ] using hnorm
  have hpcast : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hexp : (1 / (ENNReal.ofReal p)).toReal = 1 / p := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, hpcast]
  have hexp' : (ENNReal.ofReal p).toReal⁻¹ = 1 / p := by
    rw [hpcast, one_div]
  have hfactor : (c ^ (ENNReal.ofReal p).toReal⁻¹).toReal =
      R ^ (-((4 * (d : ℝ) + 2) / p)) := by
    rw [hexp', ← ENNReal.toReal_rpow]
    dsimp only [c]
    rw [ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hR.le) _)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hR.le)]
    rw [← Real.rpow_neg_eq_inv_rpow R _]
    congr 1
    push_cast
    ring
  have hnormReal := congrArg ENNReal.toReal hnorm'
  rw [ENNReal.toReal_mul] at hnormReal
  simpa [Φ, Function.comp_def, hfactor] using hnormReal

private theorem locGainPullbackFactor {d : ℕ} (R : ℝ) (hR : 0 < R)
    (p : ℝ) (hp : 0 < p) :
    (ENNReal.ofReal (R⁻¹ ^ (4 * d + 2))) ^
        (1 / ENNReal.ofReal p).toReal =
      ENNReal.ofReal (R ^ (-((4 * (d : ℝ) + 2) / p))) := by
  have hpcast : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hexp : (1 / ENNReal.ofReal p).toReal = 1 / p := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, hpcast]
  rw [ENNReal.ofReal_rpow_of_nonneg
    (pow_nonneg (inv_nonneg.mpr hR.le) _) (by positivity)]
  congr 1
  rw [hexp, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hR.le),
    ← Real.rpow_neg_eq_inv_rpow R _]
  congr 1
  push_cast
  ring

private noncomputable def locGainCprime (r R : ℝ) : ℝ :=
  (1 + (R - r)⁻¹) *
    (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r))

private theorem locGainScaledCprime {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrR : r < R) :
    max 1 (max R⁻¹ (R ^ 2)) * locGainCprime (r / R) 1 ≤
      2 * max 1 (R ^ 5) * locGainCprime r R := by
  let u : ℝ := r / R
  let δ : ℝ := 1 - u
  let X : ℝ := δ⁻¹ ^ 2 + 1 / (δ * u ^ 2) + 1 / (δ * u)
  have hu : 0 < u ∧ u < 1 := by
    constructor
    · exact div_pos hr hR
    · exact (div_lt_one hR).2 hrR
  have hδ : 0 < δ ∧ δ < 1 := by
    dsimp [δ]
    constructor <;> linarith [hu.1, hu.2]
  have hrEq : r = R * u := by
    dsimp [u]
    field_simp
  have hdiff : R - r = R * δ := by
    dsimp [δ, u]
    field_simp [ne_of_gt hR]
  have hXone : 1 ≤ X := by
    have hinv : 1 ≤ δ⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hδ.1 hδ.2.le
    have hinv2 : 1 ≤ δ⁻¹ ^ 2 := by nlinarith [sq_nonneg (δ⁻¹ - 1)]
    dsimp [X]
    calc
      1 ≤ δ⁻¹ ^ 2 := hinv2
      _ ≤ δ⁻¹ ^ 2 + 1 / (δ * u ^ 2) + 1 / (δ * u) := by
        have hdu2 : 0 < δ * u ^ 2 := mul_pos hδ.1 (sq_pos_of_pos hu.1)
        have hdu : 0 < δ * u := mul_pos hδ.1 hu.1
        have hterm₁ : 0 ≤ 1 / (δ * u ^ 2) := div_nonneg (by norm_num) hdu2.le
        have hterm₂ : 0 ≤ 1 / (δ * u) := div_nonneg (by norm_num) hdu.le
        linarith
  have hunit : locGainCprime (r / R) 1 =
      (1 + δ⁻¹) * (1 + X) := by
    dsimp [locGainCprime, X, δ, u]
    field_simp [ne_of_gt hR, ne_of_gt hr, ne_of_gt hδ.1,
      ne_of_gt hu.1, ne_of_gt hu.2]; ring
  have hscaled : locGainCprime r R =
      (1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X) := by
    dsimp [locGainCprime, X]
    rw [hdiff, hrEq]
    field_simp [ne_of_gt hR, ne_of_gt hr, ne_of_gt hδ.1,
      ne_of_gt hu.1, ne_of_gt (mul_pos hR hδ.1)]; ring
  by_cases hR1 : R ≤ 1
  · have hRinv : 1 ≤ R⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hR hR1
    have hA : 1 + δ⁻¹ ≤ 1 + (R * δ)⁻¹ := by
      have hden : R * δ ≤ δ := by nlinarith [hR1, hδ.1]
      have hinv : δ⁻¹ ≤ (R * δ)⁻¹ := by
        simpa [one_div] using one_div_le_one_div_of_le (mul_pos hR hδ.1) hden
      simpa [add_comm] using add_le_add_left hinv 1
    have hB : 1 + X ≤ 2 * R * (1 + (R⁻¹) ^ 2 * X) := by
      have hX0 : 0 ≤ X := le_trans (by norm_num) hXone
      have hRX : X ≤ R⁻¹ * X := by
        simpa using mul_le_mul_of_nonneg_right hRinv hX0
      have htwice : X + 1 ≤ 2 * X := by linarith [hXone]
      have hprod : 2 * X ≤ 2 * (R⁻¹ * X) := by nlinarith [hRX]
      have hrecip : R * (R⁻¹) ^ 2 = R⁻¹ := by field_simp [ne_of_gt hR]
      have hrecipX : R⁻¹ * X = R * ((R⁻¹) ^ 2 * X) := by
        calc
          R⁻¹ * X = (R * (R⁻¹) ^ 2) * X := by rw [hrecip]
          _ = R * ((R⁻¹) ^ 2 * X) := by ring
      calc
        1 + X ≤ 2 * (R⁻¹ * X) := by linarith [htwice, hprod]
        _ ≤ 2 * R + 2 * (R⁻¹ * X) := by linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hR.le]
        _ = 2 * R * (1 + (R⁻¹) ^ 2 * X) := by
          rw [hrecipX]
          ring
    have hA0 : 0 ≤ 1 + δ⁻¹ := by positivity [hδ.1]
    have hAprime0 : 0 ≤ 1 + (R * δ)⁻¹ := by positivity [mul_pos hR hδ.1]
    have hB0 : 0 ≤ 1 + X := by linarith [hXone]
    have hprod : (1 + δ⁻¹) * (1 + X) ≤
        (1 + (R * δ)⁻¹) * (2 * R * (1 + (R⁻¹) ^ 2 * X)) := by
      calc
        (1 + δ⁻¹) * (1 + X) ≤ (1 + (R * δ)⁻¹) * (1 + X) :=
          mul_le_mul_of_nonneg_right hA hB0
        _ ≤ (1 + (R * δ)⁻¹) * (2 * R * (1 + (R⁻¹) ^ 2 * X)) :=
          mul_le_mul_of_nonneg_left hB hAprime0
    have hmax : max 1 (max R⁻¹ (R ^ 2)) = R⁻¹ := by
      have hR2le : R ^ 2 ≤ R⁻¹ := le_trans (pow_le_one₀ hR.le hR1) hRinv
      calc
        max 1 (max R⁻¹ (R ^ 2)) = max 1 R⁻¹ := by rw [max_eq_left hR2le]
        _ = R⁻¹ := max_eq_right hRinv
    have hmaxR : max 1 (R ^ 5) = 1 := by
      rw [max_eq_left (pow_le_one₀ hR.le hR1)]
    rw [hmax, hmaxR, hunit, hscaled]
    calc
      R⁻¹ * ((1 + δ⁻¹) * (1 + X)) ≤
          R⁻¹ * ((1 + (R * δ)⁻¹) * (2 * R * (1 + (R⁻¹) ^ 2 * X))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 2 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X)) := by
        field_simp [ne_of_gt hR]
      _ ≤ 2 * 1 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X)) := by simp
  · have hR1' : 1 < R := lt_of_not_ge hR1
    have hA : 1 + δ⁻¹ ≤ R * (1 + (R * δ)⁻¹) := by
      have hrecip : R * (R * δ)⁻¹ = δ⁻¹ := by field_simp [ne_of_gt hR, ne_of_gt hδ.1]
      rw [mul_add, hrecip]
      nlinarith [hR1']
    have hB : 1 + X ≤ R ^ 2 * (1 + (R⁻¹) ^ 2 * X) := by
      have hrecip : R ^ 2 * (R⁻¹) ^ 2 = 1 := by field_simp [ne_of_gt hR]
      have hR2ge : 1 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
      calc
        1 + X ≤ R ^ 2 + X := by nlinarith [hR2ge]
        _ = R ^ 2 * (1 + (R⁻¹) ^ 2 * X) := by
          rw [mul_add]
          have hmul : R ^ 2 * ((R⁻¹) ^ 2 * X) = X := by
            calc
              R ^ 2 * ((R⁻¹) ^ 2 * X) = (R ^ 2 * (R⁻¹) ^ 2) * X := by ring
              _ = X := by rw [hrecip, one_mul]
          rw [mul_one, hmul]
    have hB0 : 0 ≤ 1 + X := by linarith [hXone]
    have hA'0 : 0 ≤ R * (1 + (R * δ)⁻¹) := by
      apply mul_nonneg hR.le
      have hRδ : 0 < R * δ := mul_pos hR hδ.1
      positivity
    have hprod : (1 + δ⁻¹) * (1 + X) ≤
        R ^ 3 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X)) := by
      calc
          _ ≤ (R * (1 + (R * δ)⁻¹)) * (R ^ 2 * (1 + (R⁻¹) ^ 2 * X)) :=
          mul_le_mul hA hB hB0 hA'0
        _ = _ := by ring
    have hmax : max 1 (max R⁻¹ (R ^ 2)) = R ^ 2 := by
      have hInvle : R⁻¹ ≤ 1 := by
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hR1'.le
      have hR2ge : 1 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
      calc
        max 1 (max R⁻¹ (R ^ 2)) = max 1 (R ^ 2) := by
          rw [max_eq_right (le_trans hInvle hR2ge)]
        _ = R ^ 2 := max_eq_right hR2ge
    have hmaxR : max 1 (R ^ 5) = R ^ 5 := by
      have hR5ge : 1 ≤ R ^ 5 := by
        calc
          1 = (1 : ℝ) ^ 5 := by norm_num
          _ ≤ R ^ 5 := by gcongr
      rw [max_eq_right hR5ge]
    rw [hmax, hmaxR, hunit, hscaled]
    calc
      R ^ 2 * ((1 + δ⁻¹) * (1 + X)) ≤
          R ^ 2 * (R ^ 3 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X))) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ ≤ 2 * R ^ 5 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X)) := by
        have hT : 0 ≤ (1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X) := by
          have hX0 : 0 ≤ X := le_trans (by norm_num) hXone
          have hδR : 0 < R * δ := mul_pos hR hδ.1
          positivity
        calc
          R ^ 2 * (R ^ 3 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X))) =
              R ^ 5 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X)) := by ring
          _ ≤ 2 * R ^ 5 * ((1 + (R * δ)⁻¹) * (1 + (R⁻¹) ^ 2 * X)) := by
            nlinarith [mul_nonneg (pow_nonneg hR.le 5) hT]

private theorem locGainScaleFactors {d : ℕ} {R p : ℝ} (hR : 0 < R)
    (hd : 0 < d) (hp : 2 ≤ p) (hpp : p < 2 + 1 / (d : ℝ)) :
    R ^ ((4 * (d : ℝ) + 2) / p - (2 * (d : ℝ) + 1)) ≤ max 1 R⁻¹ ∧
      R ^ ((4 * (d : ℝ) + 2) / p + 1 - 2 * (d : ℝ)) ≤ max 1 (R ^ 2) := by
  have hpowLow : 0 < (4 * (d : ℝ) + 2) / p := by positivity
  have hpowHigh : (4 * (d : ℝ) + 2) / p ≤ 2 * (d : ℝ) + 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hp]
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hpowAbove : 2 * (d : ℝ) < (4 * (d : ℝ) + 2) / p := by
    have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
    apply (lt_div_iff₀ hp0).2
    have hmul := mul_lt_mul_of_pos_left hpp (show 0 < 2 * (d : ℝ) by positivity)
    have hden : 2 * (d : ℝ) * (2 + 1 / (d : ℝ)) = 4 * (d : ℝ) + 2 := by
      field_simp [ne_of_gt hd']
      ring
    rw [hden] at hmul
    nlinarith [hmul]
  by_cases hR1 : R ≤ 1
  · have hInv : 1 ≤ R⁻¹ := by
      simpa [one_div] using one_div_le_one_div_of_le hR hR1
    constructor
    · have hexp : -1 ≤ (4 * (d : ℝ) + 2) / p - (2 * (d : ℝ) + 1) := by linarith
      rw [max_eq_right (le_trans (by norm_num) hInv)]
      simpa [Real.rpow_neg_one] using Real.rpow_le_rpow_of_exponent_ge hR hR1 hexp
    · have hexp : 1 ≤ (4 * (d : ℝ) + 2) / p + 1 - 2 * (d : ℝ) := by linarith
      rw [max_eq_left (pow_le_one₀ hR.le hR1)]
      calc
        R ^ ((4 * (d : ℝ) + 2) / p + 1 - 2 * (d : ℝ)) ≤ R ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hR hR1 hexp
        _ ≤ 1 := by simpa [Real.rpow_one] using hR1
  · have hR1' : 1 < R := lt_of_not_ge hR1
    constructor
    · have hexp : (4 * (d : ℝ) + 2) / p - (2 * (d : ℝ) + 1) ≤ 0 := by linarith
      have hInvle : R⁻¹ ≤ 1 := by
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hR1'.le
      rw [max_eq_left hInvle]
      calc
        R ^ ((4 * (d : ℝ) + 2) / p - (2 * (d : ℝ) + 1)) ≤ R ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [hR1']) hexp
        _ = 1 := Real.rpow_zero R
    · have hexp : (4 * (d : ℝ) + 2) / p + 1 - 2 * (d : ℝ) ≤ 2 := by linarith
      have hR2ge : 1 ≤ R ^ 2 := by nlinarith [sq_nonneg (R - 1)]
      rw [max_eq_right hR2ge]
      simpa [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hR1'.le hexp

private theorem locGainCylinderMeasurable {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder r hr z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem locGainTimeZeroNull {d : ℕ} :
    volume {z : ℝ × GKEK.Phase d | z.1 = 0} = 0 := by
  have hset : {z : ℝ × GKEK.Phase d | z.1 = 0} =
      ({0} : Set ℝ) ×ˢ Set.univ := by
    ext z
    simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod]
  simp

private theorem locGainPullbackMeasurable {d : ℕ} (R : ℝ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    Measurable (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR z)) := by
  fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem locGainPullbackMapInjective {d : ℕ} (R : ℝ) (hR : 0 < R)
    (z₀ : ℝ × GKEK.Phase d) :
    Function.Injective (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR z)) := by
  intro x y h
  have h' := congrArg (GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)) h
  have hinv : ∀ z : ℝ × GKEK.Phase d,
      GKEK.kolmogorovMul (GKEK.kolmogorovInv z₀)
          (GKEK.kolmogorovMul z₀ z) = z := by
    intro z
    ext
    · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kolmogorovMul, GKEK.kolmogorovInv,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
      apply Prod.ext
      · module
      · module
  rw [hinv (GKEK.kineticDilation R hR x),
    hinv (GKEK.kineticDilation R hR y)] at h'
  have hδ : GKEK.kineticDilation R hR x =
      GKEK.kineticDilation R hR y := h'
  have hinv := (cylinders R hR z₀).2.1
  have h'' := congrArg (GKEK.kineticDilation R⁻¹ (by positivity)) hδ
  simpa only [(hinv x).2, (hinv y).2] using h''

private theorem locGainPullbackPreimageScale {d : ℕ} (R r : ℝ)
    (hR : 0 < R) (hr : 0 < r) (z₀ : ℝ × GKEK.Phase d) :
    (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR z)) ⁻¹'
        GKEK.kineticCylinder r hr z₀ =
      GKEK.kineticCylinder (r / R) (by positivity)
        (0, GKEK.Phase.mk 0 0) := by
  let s : ℝ := r / R
  have hs : 0 < s := div_pos hr hR
  have hprod : R * s = r := by
    dsimp [s]
    field_simp [ne_of_gt hR]
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  have hδ : ∀ z : ℝ × GKEK.Phase d, GKEK.kineticDilation R hR
      (GKEK.kineticDilation s hs z) = GKEK.kineticDilation r hr z := by
    intro z
    ext
    · simp only [GKEK.kineticDilation]
      calc
        R ^ 2 * (s ^ 2 * z.1) = (R ^ 2 * s ^ 2) * z.1 := by ring
        _ = (R * s) ^ 2 * z.1 := by rw [← mul_pow]
        _ = r ^ 2 * z.1 := by rw [hprod]
    · apply WithLp.ofLp_injective 2
      simp only [GKEK.kineticDilation, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_toLp]
      apply Prod.ext
      · change R ^ 3 • (s ^ 3 • WithLp.fst z.2) = r ^ 3 • WithLp.fst z.2
        rw [smul_smul]
        calc
          (R ^ 3 * s ^ 3) • WithLp.fst z.2 = (R * s) ^ 3 • WithLp.fst z.2 := by
            rw [← mul_pow]
          _ = r ^ 3 • WithLp.fst z.2 := by rw [hprod]
      · change R • (s • WithLp.snd z.2) = r • WithLp.snd z.2
        rw [smul_smul, hprod]
  have hzero : GKEK.kolmogorovLeftTranslate zero = id := by
    funext z
    apply Prod.ext
    · simp [zero, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul]
    · apply WithLp.ofLp_injective 2
      simp only [zero, GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul,
        GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp,
        zero_add, smul_zero, add_zero, Function.id_def]
  have hQs := (cylinders s hs zero).2.2.1
  have hQs' : GKEK.kineticCylinder s hs zero =
      GKEK.kineticDilation s hs ''
        GKEK.kineticCylinder (d := d) 1 (by norm_num) zero := by
    simpa [hzero] using hQs
  have hQr := (cylinders r hr z₀).2.2.1
  have hcomp : (fun x => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR (GKEK.kineticDilation s hs x))) =
      (fun x => GKEK.kolmogorovLeftTranslate z₀
        (GKEK.kineticDilation r hr x)) := by
    funext x
    simp only [GKEK.kolmogorovLeftTranslate, GKEK.kolmogorovMul]
    rw [hδ]
  have himage : (fun z => GKEK.kolmogorovMul z₀
      (GKEK.kineticDilation R hR z)) ''
        GKEK.kineticCylinder s hs zero =
      GKEK.kineticCylinder r hr z₀ := by
    rw [hQs']
    calc
      (fun z => GKEK.kolmogorovMul z₀ (GKEK.kineticDilation R hR z)) ''
          (GKEK.kineticDilation s hs ''
            GKEK.kineticCylinder (d := d) 1 (by norm_num) zero) =
          (fun x => GKEK.kolmogorovMul z₀
            (GKEK.kineticDilation R hR (GKEK.kineticDilation s hs x))) ''
              GKEK.kineticCylinder (d := d) 1 (by norm_num) zero :=
                Set.image_image _ _ _
      _ = (fun x => GKEK.kolmogorovLeftTranslate z₀
            (GKEK.kineticDilation r hr x)) ''
              GKEK.kineticCylinder (d := d) 1 (by norm_num) zero := by rw [hcomp]
      _ = GKEK.kineticCylinder r hr z₀ := by
            rw [hQr]
            exact (Set.image_image _ _ _).symm
  rw [← himage]
  exact Set.preimage_image_eq _ (locGainPullbackMapInjective R hR z₀)

set_option linter.style.haveILetI false in
set_option maxHeartbeats 800000 in
-- This explicit two-conclusion estimate applies two large dependent statements.
/-- **The gain of integrability and translations in cylinders**. Proves the localized integrability
gain and overlap translation estimate, with the shared structural constant fixed before the radius
and data. -/
theorem localizedGain {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (R : ℝ) (_hR : 0 < R),
      ∃ C_R : ℝ, 0 < C_R ∧ (R ≤ 1 → C_R ≤ C₀) ∧
        ∀ (r : ℝ) (hr : 0 < r) (hrR : r < R),
          ∀ z₀ : ℝ × GKEK.Phase d,
            ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
              (B : ℝ × GKEK.Phase d → GKEK.Pos d)
              (S f : ℝ × GKEK.Phase d → ℝ),
              CoefficientClass lam Λ A B S →
              GKEK.IsKineticCylinderH R (lt_trans hr hrR) z₀ f →
              GKEK.IsWeakSubsolution
                (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) A B S f →
              (∀ᵐ z ∂volume.restrict
                (GKEK.kineticCylinder R (lt_trans hr hrR) z₀), 0 ≤ f z) →
              (∀ p : ℝ, 2 ≤ p → p < 2 + 1 / (d : ℝ) →
                let Qr : Set (ℝ × GKEK.Phase d) :=
                  GKEK.kineticCylinder r hr z₀
                let QR : Set (ℝ × GKEK.Phase d) :=
                  GKEK.kineticCylinder R (lt_trans hr hrR) z₀
                let Cprime : ℝ := (1 + (R - r)⁻¹) *
                  (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
                    1 / ((R - r) * r))
                eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr) ≤
                  ENNReal.ofReal (C_R * (2 + 1 / (d : ℝ) - p)⁻¹ * Cprime) *
                    (eLpNorm f 2 (volume.restrict QR) +
                      eLpNorm S 2 (volume.restrict QR))) ∧
              (∀ a : GKEK.Pos d, ‖a‖ ≤ 1 →
                let Qr : Set (ℝ × GKEK.Phase d) :=
                  GKEK.kineticCylinder r hr z₀
                let QR : Set (ℝ × GKEK.Phase d) :=
                  GKEK.kineticCylinder R (lt_trans hr hrR) z₀
                let Qra : Set (ℝ × GKEK.Phase d) :=
                  {z | z ∈ Qr ∧
                    (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) ∈ Qr}
                let Cprime : ℝ := (1 + (R - r)⁻¹) *
                  (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
                    1 / ((R - r) * r))
                ∫ z in Qra,
                    |f (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - f z| ∂volume ≤
                  C_R * ‖a‖ ^ (1 / 3 : ℝ) * R ^ (2 * d + 1) * Cprime *
                    ((eLpNorm f 2 (volume.restrict QR)).toReal +
                      (eLpNorm S 2 (volume.restrict QR)).toReal)) := by
  classical
  obtain ⟨C₀T, hC₀T, hTranslations⟩ :=
    localizedTranslationEstimate (d := d) lam Λ
  let hAppBase := localizedWholeSpaceApplications (d := d) hd lam Λ
  let C₀L : ℝ := Classical.choose hAppBase
  have hAppBaseSpec := Classical.choose_spec hAppBase
  have hC₀L : 0 < C₀L := hAppBaseSpec.1
  have hApplications := hAppBaseSpec.2
  let C₀ : ℝ := max C₀T (max 1 (2 * C₀L ^ 2))
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀, hC₀, ?_⟩
  intro R hR
  obtain ⟨Ctrans, hCtrans, hCtransSmall, hTranslationR⟩ :=
    hTranslations R hR
  by_cases hΛpos : 0 < Λ
  · let Λpull : ℝ := max Λ (R * Λ)
    let hAppPull := localizedWholeSpaceApplications (d := d) hd lam Λpull
    have hΛpullEq : R ≤ 1 → Λpull = Λ := by
      intro hRsmall
      dsimp [Λpull]
      apply max_eq_left
      calc
        R * Λ ≤ 1 * Λ := mul_le_mul_of_nonneg_right hRsmall hΛpos.le
        _ = Λ := one_mul _
    obtain ⟨Cpull₀, hCpull₀, hApplicationsPull⟩ := hAppPull
    obtain ⟨Cpull, hCpull, hCpullSmall, hApplicationsPullUnit⟩ :=
      hApplicationsPull 1 (by norm_num)
    obtain ⟨Cbase, hCbase, hCbaseSmall, hApplicationsBaseUnit⟩ :=
      hApplications 1 (by norm_num)
    let Cunit : ℝ := if R ≤ 1 then Cbase else Cpull
    have hCunit : 0 < Cunit := by
      by_cases hRsmall : R ≤ 1 <;> simp [Cunit, hRsmall, hCbase, hCpull]
    have hCunitSmall : R ≤ 1 → Cunit ≤ C₀L := by
      intro hRsmall
      simpa [Cunit, hRsmall, C₀L] using hCbaseSmall le_rfl
    let Cgain : ℝ := 2 * max 1 (R ^ 5) * Cunit ^ 2
    let C_R : ℝ := max Ctrans Cgain
    have hC_R : 0 < C_R := by dsimp [C_R, Cgain]; positivity
    have hCgainSmall : R ≤ 1 → Cgain ≤ 2 * C₀L ^ 2 := by
      intro hRsmall
      have hbound := hCunitSmall hRsmall
      have hmax : max 1 (R ^ 5) = 1 := by
        rw [max_eq_left (pow_le_one₀ hR.le hRsmall)]
      change 2 * max 1 (R ^ 5) * Cunit ^ 2 ≤ 2 * C₀L ^ 2
      rw [hmax]
      nlinarith [sq_nonneg (C₀L - Cunit), hbound]
    have hC_Rsmall : R ≤ 1 → C_R ≤ C₀ := by
      intro hRsmall
      have htransBound := hCtransSmall hRsmall
      have hgainBound := hCgainSmall hRsmall
      dsimp [C_R, C₀]
      exact max_le (le_trans htransBound (le_max_left _ _))
        (le_trans hgainBound
          (le_trans (le_max_right (1 : ℝ) (2 * C₀L ^ 2))
            (le_max_right C₀T (max 1 (2 * C₀L ^ 2)))))
    refine ⟨C_R, hC_R, hC_Rsmall, ?_⟩
    intro r hr hrR z₀ A B S f hcoef hH hsub hnonneg
    constructor
    · intro p hp hpp
      let QR : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder R (lt_trans hr hrR) z₀
      let Qr : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
      let zc : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
      let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
        GKEK.kolmogorovMul z₀ (GKEK.kineticDilation R hR z)
      let Aρ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d :=
        fun z => A (Φ z)
      let Bρ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => R • B (Φ z)
      let Sρ : ℝ × GKEK.Phase d → ℝ := fun z => R ^ 2 * S (Φ z)
      let fρ : ℝ × GKEK.Phase d → ℝ := fun z => f (Φ z)
      let Q1 : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder (d := d) 1 (by norm_num) zc
      let rρ : ℝ := r / R
      let qr : Set (ℝ × GKEK.Phase d) :=
        GKEK.kineticCylinder rρ (by positivity) zc
      have hrρ : 0 < rρ := by dsimp [rρ]; exact div_pos hr hR
      have hrρ1 : rρ < 1 := by
        dsimp [rρ]
        exact (div_lt_one hR).2 hrR
      have hp0 : 0 < p := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) hp
      have hΛpull : Λpull = max Λ (R * Λ) := rfl
      have hΛpullEq : R ≤ 1 → Λpull = Λ := by
        intro hRsmall
        dsimp [Λpull]
        apply max_eq_left
        calc
          R * Λ ≤ 1 * Λ := mul_le_mul_of_nonneg_right hRsmall hΛpos.le
          _ = Λ := one_mul _
      have hPB := kineticPullback lam Λ R hR z₀ A B S f hcoef hH
      rcases hPB with ⟨hmapPB, _, hcoefρ, hsubIff, _, _, hHρ, hf2, hfρ2,
        hfnormScale, hSinf, hSrhoinf, _, _, hsmall⟩
      have hcoefρ : CoefficientClass lam Λpull Aρ Bρ Sρ := by
        simpa [Λpull, Φ, Aρ, Bρ, Sρ] using hcoefρ
      have hsubρ : GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder (d := d) 1 (by norm_num) zc)
          Aρ Bρ Sρ fρ := by
        simpa [Φ, Aρ, Bρ, Sρ, fρ, zc] using hsubIff.mp hsub
      have hnonnegρ : ∀ᵐ z ∂volume.restrict Q1, 0 ≤ fρ z := by
        rcases hsmall R hR le_rfl with
          ⟨_, _, _, _, _, _, _, hlevels⟩
        have hlevel := (hlevels 0).2 0
        have hn := hlevel.mp hnonneg
        simpa [Q1, Φ, fρ, zc, div_self (ne_of_gt hR)] using hn
      have hQRmeas : MeasurableSet QR := locGainCylinderMeasurable R
        (lt_trans hr hrR) z₀
      have hQ1meas : MeasurableSet Q1 := locGainCylinderMeasurable 1
        (by norm_num) zc
      have hpre : Φ ⁻¹' QR = Q1 := by
        simpa [Φ, QR, Q1, zc] using pullbackCylinderPreimage R hR z₀
      have hpreQr : Φ ⁻¹' Qr = qr := by
        simpa [Φ, Qr, qr, zc] using
          locGainPullbackPreimageScale R r hR hr z₀
      have hQrSubsetQR : Qr ⊆ QR := by
        intro z hz
        rcases hz with ⟨ht, ht0, hq, hpz⟩
        have hr2R2 : r ^ 2 < R ^ 2 := by
          nlinarith [sq_nonneg (R - r)]
        have hr3R3 : r ^ 3 < R ^ 3 := by gcongr
        refine ⟨?_, ht0, ?_, ?_⟩
        · nlinarith
        · exact lt_trans hq hr3R3
        · exact lt_trans hpz (by linarith)
      have hmeasurePackage := hsmall R hR le_rfl
      rcases hmeasurePackage with
        ⟨_, _, _, _, hQRtop, hQ1top, _, hlevels⟩
      letI instQRFinite : IsFiniteMeasure (volume.restrict QR) :=
        ⟨by simpa [QR] using hQRtop⟩
      letI instQ1Finite : IsFiniteMeasure (volume.restrict Q1) :=
        ⟨by simpa [Q1, zc, div_self (ne_of_gt hR)] using hQ1top⟩
      have hS2 : MemLp S 2 (volume.restrict QR) :=
        hSinf.mono_exponent (by norm_num)
      have hSρ2 : MemLp Sρ 2 (volume.restrict Q1) :=
        hSrhoinf.mono_exponent (by norm_num)
      have hΦ : Measurable Φ := by
        simpa [Φ] using locGainPullbackMeasurable R hR z₀
      let c : ℝ≥0∞ := ENNReal.ofReal (R⁻¹ ^ (4 * d + 2))
      have hmap : Measure.map Φ volume = c • volume := by
        simpa [c, Φ] using pullbackMapVolume R hR z₀
      have hnormFp := locGainLpNormPullback Φ c hΦ hmap QR hQRmeas f
        (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        (by simp) hf2.aestronglyMeasurable
      have hnormF2 := locGainLpNormPullback Φ c hΦ hmap QR hQRmeas f
        (2 : ℝ≥0∞) (by norm_num) (by simp) hf2.aestronglyMeasurable
      have hnormS2 := locGainLpNormPullback Φ c hΦ hmap QR hQRmeas S
        (2 : ℝ≥0∞) (by norm_num) (by simp) hS2.aestronglyMeasurable
      have hfactorP := locGainPullbackFactor (d := d) R hR p hp0
      let α : ℝ := (4 * (d : ℝ) + 2) / p
      let gap : ℝ := 2 + 1 / (d : ℝ) - p
      let Cpρ : ℝ := (1 + (1 - rρ)⁻¹) *
        (1 + (1 - rρ)⁻¹ ^ 2 + 1 / ((1 - rρ) * rρ ^ 2) +
          1 / ((1 - rρ) * rρ))
      have hgap : 0 < gap := by dsimp [gap]; linarith
      have hCpρ : 0 ≤ Cpρ := by positivity
      have hNreal : 0 ≤ (eLpNorm fρ 2 (volume.restrict Q1)).toReal +
          (eLpNorm Sρ 2 (volume.restrict Q1)).toReal := by positivity
      let Nρ : ℝ := (eLpNorm fρ 2 (volume.restrict Q1)).toReal +
        (eLpNorm Sρ 2 (volume.restrict Q1)).toReal
      let Kρ : ℝ := Cunit ^ 2 * gap⁻¹ * Cpρ
      have hKρ : 0 ≤ Kρ := by dsimp [Kρ]; positivity
      have hCombine {Capp : ℝ} (hCapp : 0 < Capp)
          {g : ℝ × GKEK.Phase d → ℝ}
          {F₁ : ℝ × GKEK.Phase d → GKEK.Pos d}
          {F₂ : ℝ × GKEK.Phase d → ℝ}
          (hLpBound : (eLpNorm g (ENNReal.ofReal p)
            (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤
              Capp * gap⁻¹ * ((eLpNorm F₁ 2 volume).toReal +
                (eLpNorm F₂ 2 volume).toReal))
          (hL2 : (eLpNorm F₁ 2 volume).toReal +
              (eLpNorm F₂ 2 volume).toReal ≤ Capp * Cpρ * Nρ) :
          (eLpNorm g (ENNReal.ofReal p)
            (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤
              Capp ^ 2 * gap⁻¹ * Cpρ * Nρ := by
        have hmul : 0 ≤ Capp * gap⁻¹ := mul_nonneg hCapp.le (inv_nonneg.mpr hgap.le)
        calc
          _ ≤ Capp * gap⁻¹ * ((eLpNorm F₁ 2 volume).toReal +
              (eLpNorm F₂ 2 volume).toReal) := hLpBound
          _ ≤ Capp * gap⁻¹ * (Capp * Cpρ * Nρ) :=
            mul_le_mul_of_nonneg_left hL2 hmul
          _ = Capp ^ 2 * gap⁻¹ * Cpρ * Nρ := by ring
      have hApprox (n : ℕ) :
          ∃ g : ℝ × GKEK.Phase d → ℝ,
            MemLp g (ENNReal.ofReal p)
              (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) ∧
            (∀ z ∈ qr, z.1 ≤ -2 * ((rρ ^ 2 / 8) *
                (1 / ((n : ℝ) + 1))) → g z = fρ z) ∧
            (eLpNorm g (ENNReal.ofReal p)
              (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤
              Kρ * Nρ := by
        let σ : ℝ := (rρ ^ 2 / 8) * (1 / ((n : ℝ) + 1))
        have hσpos : 0 < σ := by dsimp [σ]; positivity
        have hσsmall : σ < rρ ^ 2 / 4 := by
          dsimp [σ]
          have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
            have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
            linarith
          have hinv : 1 / ((n : ℝ) + 1) ≤ 1 := by
            exact div_le_one_of_le₀ hn (by positivity)
          have hrρsq : 0 < rρ ^ 2 := sq_pos_of_pos hrρ
          calc
            (rρ ^ 2 / 8) * (1 / ((n : ℝ) + 1)) ≤ rρ ^ 2 / 8 := by
              have hscale : 0 ≤ rρ ^ 2 / 8 := by positivity
              simpa using mul_le_mul_of_nonneg_left hinv hscale
            _ < rρ ^ 2 / 4 := by nlinarith
        by_cases hRsmall : R ≤ 1
        · have hcoefρbase : CoefficientClass lam Λ Aρ Bρ Sρ := by
            simpa [hΛpullEq hRsmall] using hcoefρ
          rcases hApplicationsBaseUnit rρ hrρ hrρ1 Aρ Bρ Sρ fρ
              hcoefρbase hHρ hsubρ hnonnegρ σ hσpos hσsmall with
            ⟨g, F₁, F₂, m, hCompactg, hCompactF₁, hCompactF₂,
              hgint, hF₁int, hF₂int, hF₁mem, hF₂mem, hmfinite, hmcompact,
              hsuppg, hsuppF₁, hsuppF₂, hmsupp, htimeg, htimeF₁, htimeF₂,
              htimem, hgnonneg, hagree, hequation, hL2, hL1, hLp, htrans⟩
          have hagree' : ∀ z ∈ qr, z.1 ≤ -2 * σ → g z = fρ z := by
            simpa [qr, σ, rρ, fρ, Φ, zc] using hagree
          rcases hLp p hp hpp with ⟨hgLp, hLpBound⟩
          have hL2' : (eLpNorm F₁ 2 volume).toReal +
                (eLpNorm F₂ 2 volume).toReal ≤ Cbase * Cpρ * Nρ := by
            simpa [Cpρ, Nρ, Q1, zc, rρ, hrρ, hrρ1] using hL2
          have hLpBound' : (eLpNorm g (ENNReal.ofReal p)
              (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤
                Cbase * gap⁻¹ * ((eLpNorm F₁ 2 volume).toReal +
                  (eLpNorm F₂ 2 volume).toReal) := by
            simpa [gap] using hLpBound
          have hrealBound := hCombine hCbase hLpBound' hL2'
          have hrealBound' :
              (eLpNorm g (ENNReal.ofReal p)
                (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤ Kρ * Nρ := by
            simpa [Kρ, Cunit, hRsmall] using hrealBound
          exact ⟨g, hgLp, hagree', hrealBound'⟩
        · rcases hApplicationsPullUnit rρ hrρ hrρ1 Aρ Bρ Sρ fρ
              hcoefρ hHρ hsubρ hnonnegρ σ hσpos hσsmall with
            ⟨g, F₁, F₂, m, hCompactg, hCompactF₁, hCompactF₂,
              hgint, hF₁int, hF₂int, hF₁mem, hF₂mem, hmfinite, hmcompact,
              hsuppg, hsuppF₁, hsuppF₂, hmsupp, htimeg, htimeF₁, htimeF₂,
              htimem, hgnonneg, hagree, hequation, hL2, hL1, hLp, htrans⟩
          have hagree' : ∀ z ∈ qr, z.1 ≤ -2 * σ → g z = fρ z := by
            simpa [qr, σ, rρ, fρ, Φ, zc] using hagree
          rcases hLp p hp hpp with ⟨hgLp, hLpBound⟩
          have hL2' : (eLpNorm F₁ 2 volume).toReal +
                (eLpNorm F₂ 2 volume).toReal ≤ Cpull * Cpρ * Nρ := by
            simpa [Cpρ, Nρ, Q1, zc, rρ, hrρ, hrρ1] using hL2
          have hLpBound' : (eLpNorm g (ENNReal.ofReal p)
              (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤
                Cpull * gap⁻¹ * ((eLpNorm F₁ 2 volume).toReal +
                  (eLpNorm F₂ 2 volume).toReal) := by
            simpa [gap] using hLpBound
          have hrealBound := hCombine hCpull hLpBound' hL2'
          have hrealBound' :
              (eLpNorm g (ENNReal.ofReal p)
                (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤ Kρ * Nρ := by
            simpa [Kρ, Cunit, hRsmall] using hrealBound
          exact ⟨g, hgLp, hagree', hrealBound'⟩
      let gseq : ℕ → ℝ × GKEK.Phase d → ℝ := fun n => Classical.choose (hApprox n)
      have hgseq (n : ℕ) : MemLp (gseq n) (ENNReal.ofReal p)
          (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) :=
        (Classical.choose_spec (hApprox n)).1
      have hagreeSeq (n : ℕ) : ∀ z ∈ qr,
          z.1 ≤ -2 * ((rρ ^ 2 / 8) * (1 / ((n : ℝ) + 1))) →
            gseq n z = fρ z := (Classical.choose_spec (hApprox n)).2.1
      have hseqBound (n : ℕ) :
          (eLpNorm (gseq n) (ENNReal.ofReal p)
            (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0})).toReal ≤ Kρ * Nρ :=
        (Classical.choose_spec (hApprox n)).2.2
      have hqrmeas : MeasurableSet qr := locGainCylinderMeasurable rρ hrρ zc
      have hqrPast : qr ⊆ {z : ℝ × GKEK.Phase d | z.1 ≤ 0} := by
        intro z hz
        exact hz.2.1
      have hqrSubsetQ1 : qr ⊆ Q1 := by
        intro z hz
        rcases hz with ⟨ht, ht0, hq, hpz⟩
        have hrρsq : rρ ^ 2 < 1 := by
          have hleft : 0 < 1 - rρ := sub_pos.mpr hrρ1
          have hright : 0 < 1 + rρ := by positivity
          have hprod := mul_pos hleft hright
          nlinarith [hprod]
        have hrρcube : rρ ^ 3 < 1 :=
          pow_lt_one₀ hrρ.le hrρ1 (by norm_num)
        refine ⟨?_, ht0, ?_, ?_⟩
        · nlinarith
        · simpa using lt_trans hq hrρcube
        · exact lt_trans hpz hrρ1
      let σseq : ℕ → ℝ := fun n => (rρ ^ 2 / 8) * (1 / ((n : ℝ) + 1))
      have hσseq : Tendsto σseq atTop (𝓝 0) := by
        simpa [σseq] using tendsto_const_nhds.mul
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hseqBoundENN (n : ℕ) :
          eLpNorm (gseq n) (ENNReal.ofReal p)
              (volume.restrict {z : ℝ × GKEK.Phase d | z.1 ≤ 0}) ≤
            ENNReal.ofReal (Kρ * Nρ) := by
        have hKN : 0 ≤ Kρ * Nρ := mul_nonneg hKρ (by
          dsimp [Nρ]
          positivity)
        apply (ENNReal.toReal_le_toReal (hgseq n).eLpNorm_ne_top
          ENNReal.ofReal_ne_top).mp
        simpa [ENNReal.toReal_ofReal hKN] using hseqBound n
      have hseqBoundQR (n : ℕ) :
          eLpNorm (gseq n) (ENNReal.ofReal p) (volume.restrict qr) ≤
            ENNReal.ofReal (Kρ * Nρ) := by
        exact (eLpNorm_mono_measure (gseq n)
          (Measure.restrict_mono_set volume hqrPast)).trans (hseqBoundENN n)
      have hseqAEM (n : ℕ) :
          AEStronglyMeasurable (gseq n) (volume.restrict qr) :=
        (hgseq n).aestronglyMeasurable.mono_measure
          (Measure.restrict_mono_set volume hqrPast)
      have hfρAEM : AEStronglyMeasurable fρ (volume.restrict qr) :=
        hfρ2.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono_set volume hqrSubsetQ1)
      have htimeNe : ∀ᵐ z : ℝ × GKEK.Phase d ∂volume, z.1 ≠ 0 := by
        rw [ae_iff]
        simpa using locGainTimeZeroNull (d := d)
      have hseqLimit : ∀ᵐ z ∂volume.restrict qr,
          Tendsto (fun n => gseq n z) atTop (𝓝 (fρ z)) := by
        apply (ae_restrict_iff' hqrmeas).2
        filter_upwards [htimeNe] with z hzne hz
        have htz : z.1 < 0 := by
          have hpast : z.1 ≤ 0 := by simpa using hqrPast hz
          rcases lt_or_eq_of_le hpast with hlt | heq
          · exact hlt
          · exact (hzne heq).elim
        have hevent : ∀ᶠ n in atTop, σseq n < -z.1 / 2 :=
          hσseq.eventually (Iio_mem_nhds (by linarith))
        have heq : ∀ᶠ n in atTop, gseq n z = fρ z := by
          filter_upwards [hevent] with n hn
          apply hagreeSeq n z hz
          dsimp [σseq] at hn
          linarith
        apply tendsto_const_nhds.congr'
        filter_upwards [heq] with n hn
        exact hn.symm
      have hlimit : eLpNorm fρ (ENNReal.ofReal p) (volume.restrict qr) ≤
          ENNReal.ofReal (Kρ * Nρ) := by
        exact Lp.eLpNorm_le_of_ae_tendsto
          (u := (atTop : Filter ℕ)) (f := gseq) (g := fρ)
          (p := ENNReal.ofReal p) (μ := volume.restrict qr)
          (C := ENNReal.ofReal (Kρ * Nρ))
          (Filter.Eventually.of_forall hseqBoundQR) hseqAEM hfρAEM hseqLimit
      have hQrmeas : MeasurableSet Qr :=
        locGainCylinderMeasurable r hr z₀
      have hnormPull := locGainLpNormPullback Φ c hΦ hmap Qr hQrmeas f
        (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        (by simp) (hf2.aestronglyMeasurable.mono_measure
          (Measure.restrict_mono_set volume hQrSubsetQR))
      have hfactorP' : c ^ (1 / ENNReal.ofReal p).toReal =
          ENNReal.ofReal (R ^ (-α)) := by
        simpa only [c, α] using hfactorP
      have hnormPull' :
          eLpNorm fρ (ENNReal.ofReal p) (volume.restrict qr) =
            ENNReal.ofReal (R ^ (-α)) *
              eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr) := by
        have h := hnormPull
        rw [hpreQr] at h
        rw [hfactorP'] at h
        simpa [fρ, Function.comp_def] using h
      have hfactorCancel : R ^ α * R ^ (-α) = 1 := by
        rw [← Real.rpow_add hR]
        simp
      have hfactorCancelENN : ENNReal.ofReal (R ^ α) *
          ENNReal.ofReal (R ^ (-α)) = 1 := by
        rw [← ENNReal.ofReal_mul (by positivity), hfactorCancel]
        norm_num
      have hscaledENN :
          eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr) ≤
            ENNReal.ofReal (R ^ α * (Kρ * Nρ)) := by
        calc
          _ = (ENNReal.ofReal (R ^ α) * ENNReal.ofReal (R ^ (-α))) *
              eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr) := by
                rw [hfactorCancelENN]
                simp
          _ = ENNReal.ofReal (R ^ α) *
              eLpNorm fρ (ENNReal.ofReal p) (volume.restrict qr) := by
                rw [hnormPull']
                ring
          _ ≤ ENNReal.ofReal (R ^ α) * ENNReal.ofReal (Kρ * Nρ) :=
            mul_le_mul_of_nonneg_left hlimit (by positivity)
          _ = ENNReal.ofReal (R ^ α * (Kρ * Nρ)) :=
            (ENNReal.ofReal_mul (by positivity)).symm
      have hScompNorm := locGainLpNormPullbackToReal R hR z₀ QR Q1 hQRmeas
        S 2 (by norm_num) (by simpa using hS2) hpre
      have hScompNorm' :
          (eLpNorm (S ∘ Φ) 2 (volume.restrict Q1)).toReal =
            R ^ (-((4 * (d : ℝ) + 2) / 2)) *
              (eLpNorm S 2 (volume.restrict QR)).toReal := by
        simpa [Function.comp_def, Φ] using hScompNorm
      have hSρsmul : Sρ = (R ^ 2) • (S ∘ Φ) := by
        funext z
        simp [Sρ, Function.comp_def]
      have hSρnorm :
          (eLpNorm Sρ 2 (volume.restrict Q1)).toReal =
            R ^ (1 - 2 * (d : ℝ)) *
              (eLpNorm S 2 (volume.restrict QR)).toReal := by
        rw [hSρsmul, eLpNorm_const_smul, ENNReal.toReal_mul,
          Real.eNorm_eq_ofReal (sq_nonneg R),
          ENNReal.toReal_ofReal (sq_nonneg R), hScompNorm']
        have hpower : (R ^ 2 : ℝ) = R ^ (2 : ℝ) := by simp
        rw [hpower, ← mul_assoc, ← Real.rpow_add hR]
        congr 1
        ring
      let Fnorm : ℝ := (eLpNorm f 2 (volume.restrict QR)).toReal
      let Snorm : ℝ := (eLpNorm S 2 (volume.restrict QR)).toReal
      have hNρ : Nρ = R ^ (-(2 * (d : ℝ) + 1)) * Fnorm +
          R ^ (1 - 2 * (d : ℝ)) * Snorm := by
        dsimp [Nρ, Fnorm, Snorm]
        rw [hfnormScale, hSρnorm]
      have hscale := locGainScaleFactors hR hd hp hpp
      have hCprimeScale := locGainScaledCprime hR hr hrR
      let M : ℝ := max 1 (max R⁻¹ (R ^ 2))
      have hM : 0 ≤ M := by dsimp [M]; positivity
      have hCpρScale : M * Cpρ ≤
          2 * max 1 (R ^ 5) * locGainCprime r R := by
        simpa [M, Cpρ, rρ, locGainCprime] using hCprimeScale
      have hCgainLe : Cgain ≤ C_R := le_max_right Ctrans Cgain
      have hbaseCoef : Cunit ^ 2 * gap⁻¹ * (M * Cpρ) ≤
          C_R * gap⁻¹ * locGainCprime r R := by
        have hleft : 0 ≤ Cunit ^ 2 * gap⁻¹ := by positivity
        have hdiff : 0 < R - r := sub_pos.mpr hrR
        have hright : 0 ≤ gap⁻¹ * locGainCprime r R := by
          apply mul_nonneg (inv_nonneg.mpr hgap.le)
          dsimp [locGainCprime]
          positivity
        calc
          Cunit ^ 2 * gap⁻¹ * (M * Cpρ) ≤
              Cunit ^ 2 * gap⁻¹ *
                (2 * max 1 (R ^ 5) * locGainCprime r R) :=
            mul_le_mul_of_nonneg_left hCpρScale hleft
          _ = (2 * max 1 (R ^ 5) * Cunit ^ 2) *
              (gap⁻¹ * locGainCprime r R) := by ring
          _ ≤ C_R * (gap⁻¹ * locGainCprime r R) := by
            apply mul_le_mul_of_nonneg_right _ hright
            simpa [Cgain] using hCgainLe
          _ = C_R * gap⁻¹ * locGainCprime r R := by ring
      have hFcoef : Cunit ^ 2 * gap⁻¹ *
          (Cpρ * R ^ (α - (2 * (d : ℝ) + 1))) ≤
            C_R * gap⁻¹ * locGainCprime r R := by
        have hpow := hscale.1
        have hCpρnonneg : 0 ≤ Cpρ := hCpρ
        have hcmp := mul_le_mul_of_nonneg_left hpow hCpρnonneg
        have hmax : max 1 R⁻¹ ≤ M := by
          dsimp [M]
          exact max_le_max le_rfl (le_max_left _ _)
        have hcmp' : Cpρ * R ^ (α - (2 * (d : ℝ) + 1)) ≤ M * Cpρ := by
          exact (hcmp.trans
            (mul_le_mul_of_nonneg_left hmax hCpρnonneg)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hcmp' (by positivity)).trans hbaseCoef
      have hScoef : Cunit ^ 2 * gap⁻¹ *
          (Cpρ * R ^ (α + 1 - 2 * (d : ℝ))) ≤
            C_R * gap⁻¹ * locGainCprime r R := by
        have hpow := hscale.2
        have hCpρnonneg : 0 ≤ Cpρ := hCpρ
        have hcmp := mul_le_mul_of_nonneg_left hpow hCpρnonneg
        have hmax : max 1 (R ^ 2) ≤ M := by
          dsimp [M]
          exact max_le_max le_rfl (le_max_right _ _)
        have hcmp' : Cpρ * R ^ (α + 1 - 2 * (d : ℝ)) ≤ M * Cpρ := by
          exact (hcmp.trans
            (mul_le_mul_of_nonneg_left hmax hCpρnonneg)).trans_eq (by ring)
        exact (mul_le_mul_of_nonneg_left hcmp' (by positivity)).trans hbaseCoef
      have hfiniteOrig : eLpNorm f (ENNReal.ofReal p)
          (volume.restrict Qr) ≠ ∞ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top hscaledENN
      have hrealTarget' :
          (eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr)).toReal ≤
            C_R * gap⁻¹ * locGainCprime r R * (Fnorm + Snorm) := by
        have hrealScaled :=
          (ENNReal.toReal_le_toReal hfiniteOrig ENNReal.ofReal_ne_top).mpr hscaledENN
        have hrealScaled' :
            (eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr)).toReal ≤
              R ^ α * (Kρ * Nρ) := by
          rw [ENNReal.toReal_ofReal (by positivity)] at hrealScaled
          exact hrealScaled
        rw [hNρ] at hrealScaled'
        have hexpand : R ^ α *
              (Cunit ^ 2 * gap⁻¹ * Cpρ *
                (R ^ (-(2 * (d : ℝ) + 1)) * Fnorm +
                  R ^ (1 - 2 * (d : ℝ)) * Snorm)) =
            (Cunit ^ 2 * gap⁻¹) *
              (Cpρ * R ^ (α - (2 * (d : ℝ) + 1)) * Fnorm +
                Cpρ * R ^ (α + 1 - 2 * (d : ℝ)) * Snorm) := by
          have hpowF : R ^ α * R ^ (-(2 * (d : ℝ) + 1)) =
              R ^ (α - (2 * (d : ℝ) + 1)) := by
            rw [← Real.rpow_add hR]
            exact congrArg (fun e : ℝ => R ^ e) (by ring)
          have hpowS : R ^ α * R ^ (1 - 2 * (d : ℝ)) =
              R ^ (α + 1 - 2 * (d : ℝ)) := by
            rw [← Real.rpow_add hR]
            exact congrArg (fun e : ℝ => R ^ e) (by ring)
          calc
            _ = (Cunit ^ 2 * gap⁻¹) * Cpρ *
                (R ^ α * (R ^ (-(2 * (d : ℝ) + 1)) * Fnorm) +
                  R ^ α * (R ^ (1 - 2 * (d : ℝ)) * Snorm)) := by ring
            _ = (Cunit ^ 2 * gap⁻¹) *
                (Cpρ * (R ^ α * R ^ (-(2 * (d : ℝ) + 1)) * Fnorm) +
                  Cpρ * (R ^ α * R ^ (1 - 2 * (d : ℝ)) * Snorm)) := by ring
            _ = _ := by rw [hpowF, hpowS]; ring
        have hFnonneg : 0 ≤ Fnorm := by dsimp [Fnorm]; positivity
        have hSnonneg : 0 ≤ Snorm := by dsimp [Snorm]; positivity
        calc
          _ ≤ (Cunit ^ 2 * gap⁻¹) *
              (Cpρ * R ^ (α - (2 * (d : ℝ) + 1)) * Fnorm +
                Cpρ * R ^ (α + 1 - 2 * (d : ℝ)) * Snorm) := by
                  rw [← hexpand]
                  exact hrealScaled'
          _ ≤ C_R * gap⁻¹ * locGainCprime r R * (Fnorm + Snorm) := by
            have hFterm := mul_le_mul_of_nonneg_right hFcoef hFnonneg
            have hSterm := mul_le_mul_of_nonneg_right hScoef hSnonneg
            calc
              _ = (Cunit ^ 2 * gap⁻¹) *
                  (Cpρ * R ^ (α - (2 * (d : ℝ) + 1)) * Fnorm) +
                    (Cunit ^ 2 * gap⁻¹) *
                  (Cpρ * R ^ (α + 1 - 2 * (d : ℝ)) * Snorm) := by ring
              _ ≤ (C_R * gap⁻¹ * locGainCprime r R) * Fnorm +
                    (C_R * gap⁻¹ * locGainCprime r R) * Snorm :=
                      add_le_add (by simpa [mul_assoc] using hFterm)
                        (by simpa [mul_assoc] using hSterm)
              _ = _ := by ring
      have htargetCoeff : 0 ≤ C_R * gap⁻¹ * locGainCprime r R := by
        have hdiff : 0 < R - r := sub_pos.mpr hrR
        have hcp : 0 ≤ locGainCprime r R := by
          dsimp [locGainCprime]
          positivity
        exact mul_nonneg (mul_nonneg hC_R.le (inv_nonneg.mpr hgap.le)) hcp
      have htargetSum :
          eLpNorm f 2 (volume.restrict QR) + eLpNorm S 2 (volume.restrict QR) =
            ENNReal.ofReal (Fnorm + Snorm) := by
        rw [← ENNReal.ofReal_toReal hf2.eLpNorm_ne_top,
          ← ENNReal.ofReal_toReal hS2.eLpNorm_ne_top,
          ENNReal.ofReal_add (by positivity) (by positivity)]
      have htargetEN : eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr) ≤
          ENNReal.ofReal (C_R * gap⁻¹ * locGainCprime r R) *
            (eLpNorm f 2 (volume.restrict QR) + eLpNorm S 2 (volume.restrict QR)) := by
        calc
          _ = ENNReal.ofReal
              (eLpNorm f (ENNReal.ofReal p) (volume.restrict Qr)).toReal :=
                (ENNReal.ofReal_toReal hfiniteOrig).symm
          _ ≤ ENNReal.ofReal (C_R * gap⁻¹ * locGainCprime r R *
                (Fnorm + Snorm)) := ENNReal.ofReal_le_ofReal hrealTarget'
          _ = _ := by rw [htargetSum, ← ENNReal.ofReal_mul htargetCoeff]
      simpa [Qr, QR, gap, locGainCprime] using htargetEN
    · intro a ha
      have htrans := hTranslationR r hr hrR z₀ A B S f hcoef hH hsub hnonneg a ha
      have hfactor : 0 ≤
          ‖a‖ ^ (1 / 3 : ℝ) * R ^ (2 * d + 1) *
            ((1 + (R - r)⁻¹) *
              (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
                1 / ((R - r) * r))) *
              ((eLpNorm f 2 (volume.restrict (GKEK.kineticCylinder R
                  (lt_trans hr hrR) z₀))).toReal +
                (eLpNorm S 2 (volume.restrict (GKEK.kineticCylinder R
                  (lt_trans hr hrR) z₀))).toReal) := by positivity
      calc
        _ ≤ Ctrans * (‖a‖ ^ (1 / 3 : ℝ) * R ^ (2 * d + 1) *
            ((1 + (R - r)⁻¹) *
              (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
                1 / ((R - r) * r))) *
              ((eLpNorm f 2 (volume.restrict (GKEK.kineticCylinder R
                  (lt_trans hr hrR) z₀))).toReal +
                (eLpNorm S 2 (volume.restrict (GKEK.kineticCylinder R
                  (lt_trans hr hrR) z₀))).toReal)) := by
          simpa [mul_assoc] using htrans
        _ ≤ C_R * (‖a‖ ^ (1 / 3 : ℝ) * R ^ (2 * d + 1) *
            ((1 + (R - r)⁻¹) *
              (1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) +
                1 / ((R - r) * r))) *
              ((eLpNorm f 2 (volume.restrict (GKEK.kineticCylinder R
                  (lt_trans hr hrR) z₀))).toReal +
                (eLpNorm S 2 (volume.restrict (GKEK.kineticCylinder R
                  (lt_trans hr hrR) z₀))).toReal)) :=
          mul_le_mul_of_nonneg_right (le_max_left Ctrans _) hfactor
        _ = _ := by ring
  · let C_R : ℝ := max Ctrans 1
    have hC_R : 0 < C_R := by dsimp [C_R]; positivity
    have hC_Rsmall : R ≤ 1 → C_R ≤ C₀ := by
      intro hRsmall
      have htransBound := hCtransSmall hRsmall
      dsimp [C_R, C₀]
      exact max_le
        (le_trans htransBound (le_max_left C₀T (max 1 (2 * C₀L ^ 2))))
        (le_trans (le_max_left (1 : ℝ) (2 * C₀L ^ 2))
          (le_max_right C₀T (max 1 (2 * C₀L ^ 2))))
    refine ⟨C_R, hC_R, hC_Rsmall, ?_⟩
    intro r hr hrR z₀ A B S f hcoef hH hsub hnonneg
    have : 0 < Λ := lt_of_lt_of_le hcoef.1 hcoef.2.1
    exact (hΛpos this).elim

end GKEK.Internal.Regularity

end
