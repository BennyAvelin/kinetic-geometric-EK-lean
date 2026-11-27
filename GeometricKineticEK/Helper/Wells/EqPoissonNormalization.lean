/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import GeometricKineticEK.Frozen.Defs.Phase

/-! # Reciprocal bound for the geometric mean -/

@[expose] public noncomputable section

open MeasureTheory

namespace GKEK.Internal.Wells

/-- **Equation (eq:poisson-normalization)**. The reciprocal geometric mean is bounded by the average
reciprocal, which inherits the exponential estimate for the reciprocal integral. -/
theorem poisson_normalization {d : ℕ}
    (Q : Set (GKEK.Phase d)) (hQvol : 0 < (volume Q).toReal)
    (hQfinite : volume Q < ⊤) (T : GKEK.Phase d → ℝ)
    (hT_nonneg : ∀ x ∈ Q, 0 ≤ T x) (δ : ℝ) (hδ : 0 < δ)
    (ε Δ A : ℝ) (hε : 0 < ε) (hΔ : 0 < Δ) (hA : 0 ≤ A)
    (hrecip_integrable : IntegrableOn (fun x => 1 / (T x + δ)) Q volume)
    (hlog_integrable : IntegrableOn (fun x => Real.log (T x + δ)) Q volume)
    (hrecip_bound : ∫ x in Q, 1 / (T x + δ) ∂volume ≤
      A * ε * Real.exp (-Δ / ε)) :
    let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (T x + δ) ∂volume)
    Mδ⁻¹ ≤ (volume Q).toReal⁻¹ *
        ∫ x in Q, 1 / (T x + δ) ∂volume ∧
      (volume Q).toReal⁻¹ * ∫ x in Q, 1 / (T x + δ) ∂volume ≤
        (A / (volume Q).toReal) * ε * Real.exp (-Δ / ε) ∧
      Mδ⁻¹ ≤ (A / (volume Q).toReal) * ε * Real.exp (-Δ / ε) := by
  have _sourceGuards : 0 < ε ∧ 0 < Δ ∧ 0 ≤ A := ⟨hε, hΔ, hA⟩
  let φ : GKEK.Phase d → ℝ := fun x => -Real.log (T x + δ)
  let r : GKEK.Phase d → ℝ := fun x => 1 / (T x + δ)
  have hmajor : ∀ x, ‖Real.exp (φ x)‖ ≤ ‖r x‖ + 1 := by
    intro x
    dsimp [φ, r]
    by_cases hy : T x + δ = 0
    · simp [hy, Real.log]
    · have he : Real.exp (Real.log (T x + δ)) = |T x + δ| :=
        Real.exp_log_eq_abs hy
      have hexp : Real.exp (-Real.log (T x + δ)) = (|T x + δ|)⁻¹ := by
        rw [Real.exp_neg, he]
      have hnorm : ‖1 / (T x + δ)‖ = (|T x + δ|)⁻¹ := by
        simp [Real.norm_eq_abs]
      calc
        ‖Real.exp (-Real.log (T x + δ))‖ =
            Real.exp (-Real.log (T x + δ)) :=
          Real.norm_of_nonneg (le_of_lt (Real.exp_pos _))
        _ = (|T x + δ|)⁻¹ := hexp
        _ = ‖1 / (T x + δ)‖ := hnorm.symm
        _ ≤ ‖1 / (T x + δ)‖ + 1 := le_add_of_nonneg_right (by norm_num)
  have hmajor_int : IntegrableOn (fun x => ‖r x‖ + 1) Q volume := by
    change Integrable (fun x => ‖r x‖ + 1) (volume.restrict Q)
    have hconst : Integrable (fun _ : GKEK.Phase d => (1 : ℝ)) (volume.restrict Q) :=
      integrableOn_const (ne_of_lt hQfinite)
    convert hrecip_integrable.norm.add hconst using 1
  have hφ_int : IntegrableOn φ Q volume := by
    simpa [φ] using hlog_integrable.neg
  have hexp_ae : AEStronglyMeasurable (fun x => Real.exp (φ x)) (volume.restrict Q) :=
    Real.continuous_exp.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable
  have hexp_int : IntegrableOn (fun x => Real.exp (φ x)) Q volume := by
    change Integrable (fun x => Real.exp (φ x)) (volume.restrict Q)
    exact hmajor_int.integrable.mono' hexp_ae
      (ae_of_all _ fun x => hmajor x)
  have hQne : volume Q ≠ 0 := by
    intro hzero
    simp [hzero] at hQvol
  have hJensen := convexOn_exp.map_set_average_le (μ := volume) (t := Q)
    (f := φ) (s := Set.univ) Real.continuous_exp.continuousOn isClosed_univ hQne
    (ne_of_lt hQfinite) (by filter_upwards [] with x; simp) hφ_int hexp_int
  have hpoint_nonneg : ∀ x ∈ Q, 0 ≤ Real.exp (φ x) := by
    intro x hx
    exact (Real.exp_pos _).le
  have hpoint_le : ∀ x ∈ Q, Real.exp (φ x) ≤ r x := by
    intro x hx
    have hy : 0 < T x + δ := by linarith [hT_nonneg x hx]
    dsimp [φ, r]
    rw [Real.exp_neg, Real.exp_log hy]
    simp [one_div]
  have hIntegral := setIntegral_mono_of_nonneg hpoint_nonneg hpoint_le hrecip_integrable
  have hAverage :
      (⨍ x in Q, Real.exp (φ x) ∂volume) ≤ (⨍ x in Q, r x ∂volume) := by
    rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left hIntegral (inv_nonneg.mpr (measureReal_nonneg))
  have hJensen' :
      Real.exp (⨍ x in Q, φ x ∂volume) ≤ (⨍ x in Q, r x ∂volume) :=
    hJensen.trans hAverage
  have hmean_neg :
      (⨍ x in Q, φ x ∂volume) =
        -((volume Q).toReal⁻¹ * ∫ x in Q, Real.log (T x + δ) ∂volume) := by
    simp [φ, setAverage_eq, measureReal_def, smul_eq_mul]
  have hfirst :
      (Real.exp ((volume Q).toReal⁻¹ *
        ∫ x in Q, Real.log (T x + δ) ∂volume))⁻¹ ≤
        (volume Q).toReal⁻¹ *
          ∫ x in Q, 1 / (T x + δ) ∂volume := by
    calc
      _ = Real.exp (⨍ x in Q, φ x ∂volume) := by
        rw [← Real.exp_neg, ← hmean_neg]
      _ ≤ (⨍ x in Q, r x ∂volume) := hJensen'
      _ = _ := by
        rw [setAverage_eq, measureReal_def, smul_eq_mul]
  have hnorm_bound :
      (volume Q).toReal⁻¹ * ∫ x in Q, 1 / (T x + δ) ∂volume ≤
        (A / (volume Q).toReal) * ε * Real.exp (-Δ / ε) := by
    have hinv_nonneg : 0 ≤ (volume Q).toReal⁻¹ := inv_nonneg.mpr hQvol.le
    calc
      _ ≤ (volume Q).toReal⁻¹ * (A * ε * Real.exp (-Δ / ε)) :=
        mul_le_mul_of_nonneg_left hrecip_bound hinv_nonneg
      _ = (A / (volume Q).toReal) * ε * Real.exp (-Δ / ε) := by ring
  change
    (Real.exp ((volume Q).toReal⁻¹ *
      ∫ x in Q, Real.log (T x + δ) ∂volume))⁻¹ ≤ _ ∧
    _ ≤ _ ∧ _ ≤ _
  exact ⟨hfirst, hnorm_bound, hfirst.trans hnorm_bound⟩

end GKEK.Internal.Wells

end
