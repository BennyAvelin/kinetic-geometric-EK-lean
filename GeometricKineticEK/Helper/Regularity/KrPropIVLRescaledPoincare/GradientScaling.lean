/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropIVLRescaledPoincare.RestrictedMap

/-! # Momentum-gradient scaling for the IVL pullback -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

/-- The rescaled poincare step in the proof of the kinetic intermediate value lemma. The L¹ norm of
the rescaled momentum gradient transforms with the kinetic Jacobian. -/
theorem ivlMomentumL1Pullback {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d) (hG : IntegrableOn G E volume) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
    (eLpNorm (fun z => r • G (Φ z)) 1 (volume.restrict (Φ ⁻¹' E))).toReal =
      Real.rpow r (1 - (4 * (d : ℝ) + 2)) * ∫ z in E, ‖G z‖ ∂volume := by
  dsimp only
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict (Φ ⁻¹' E)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hmap : Measure.map Φ μ =
      ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) • volume.restrict E := by
    simpa only [Φ, μ] using ivlPullbackMapRestrict r hr z₀ E hE
  change Integrable G (volume.restrict E) at hG
  have hGmap : Integrable G (Measure.map Φ μ) := by
    rw [← memLp_one_iff_integrable] at hG ⊢
    rw [hmap]
    exact hG.smul_measure (by simp)
  have hGmapLp : MemLp G 1 (Measure.map Φ μ) :=
    memLp_one_iff_integrable.mpr hGmap
  have hcompLp : MemLp (fun z => G (Φ z)) 1 μ :=
    hGmapLp.comp_of_map hΦ.aemeasurable
  have hscaledLp : MemLp (fun z => r • G (Φ z)) 1 μ := hcompLp.const_smul r
  have hnorm :
      (eLpNorm (fun z => r • G (Φ z)) 1 μ).toReal =
        ∫ z, ‖r • G (Φ z)‖ ∂μ := by
    rw [← lpNorm_one_eq_integral_norm hscaledLp.aestronglyMeasurable]
    rfl
  have hfactor :
      (∫ z, ‖r • G (Φ z)‖ ∂μ) =
        r * ∫ z, ‖G (Φ z)‖ ∂μ := by
    calc
      (∫ z, ‖r • G (Φ z)‖ ∂μ) =
          ∫ z, r * ‖G (Φ z)‖ ∂μ := by
            apply integral_congr_ae
            filter_upwards [] with z
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      _ = r * ∫ z, ‖G (Φ z)‖ ∂μ := integral_const_mul r _
  have hGmapNorm :
      AEStronglyMeasurable (fun y => ‖G y‖) (Measure.map Φ μ) :=
    hGmap.aestronglyMeasurable.norm
  have hintegralMap :
      (∫ y, ‖G y‖ ∂Measure.map Φ μ) = ∫ z, ‖G (Φ z)‖ ∂μ :=
    MeasureTheory.integral_map hΦ.aemeasurable hGmapNorm
  have htoReal : ENNReal.toReal (ENNReal.ofReal (r⁻¹ ^ (4 * d + 2))) =
      r⁻¹ ^ (4 * d + 2) :=
    ENNReal.toReal_ofReal (by positivity)
  have hcast : ((4 * d + 2 : ℕ) : ℝ) = 4 * (d : ℝ) + 2 := by
    norm_num
  have hpow := Real.rpow_sub hr 1 (4 * (d : ℝ) + 2)
  have hpow' : Real.rpow r (1 - (4 * (d : ℝ) + 2)) =
      r / r ^ (4 * d + 2) := by
    simpa only [Real.rpow_eq_pow, Real.rpow_one, ← hcast,
      Real.rpow_natCast] using hpow
  have hscale : r * (r⁻¹ ^ (4 * d + 2)) =
      Real.rpow r (1 - (4 * (d : ℝ) + 2)) := by
    calc
      r * (r⁻¹ ^ (4 * d + 2)) = r / r ^ (4 * d + 2) := by
        rw [inv_pow, ← div_eq_mul_inv]
      _ = Real.rpow r (1 - (4 * (d : ℝ) + 2)) := hpow'.symm
  calc
    (eLpNorm (fun z => r • G (Φ z)) 1 μ).toReal =
        r * ∫ z, ‖G (Φ z)‖ ∂μ := hnorm.trans hfactor
    _ = r * ((ENNReal.ofReal (r⁻¹ ^ (4 * d + 2))).toReal *
          ∫ z in E, ‖G z‖ ∂volume) := by
      rw [← hintegralMap, hmap, integral_smul_measure, smul_eq_mul]
    _ = Real.rpow r (1 - (4 * (d : ℝ) + 2)) *
          ∫ z in E, ‖G z‖ ∂volume := by
      calc
        _ = (r * (ENNReal.ofReal (r⁻¹ ^ (4 * d + 2))).toReal) *
              ∫ z in E, ‖G z‖ ∂volume := by ring
        _ = Real.rpow r (1 - (4 * (d : ℝ) + 2)) *
              ∫ z in E, ‖G z‖ ∂volume := by rw [htoReal, hscale]

end GKEK.Internal.Regularity
