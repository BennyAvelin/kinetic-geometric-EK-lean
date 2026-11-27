/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-! # Measurability and volume bounds for kinetic cylinders -/

@[expose] public section

open MeasureTheory Set Topology

namespace GKEK.Internal.Regularity

private theorem ivlCylinderVolumeBounds_measurable {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z₀ : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.kineticCylinder s hs z₀) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem ivlCylinderVolumeBounds_unit {d : ℕ} :
    0 < volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) ∧
      volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0)) < ⊤ := by
  let Q := GKEK.kineticCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have hsub : Q ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 4 := by
    intro z hz
    have hz' : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
      simpa [Q, GKEK.kineticCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hz
    rcases hz' with ⟨ht, ht0, hq, hp⟩
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    · have hphase : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      have hq2 : ‖z.2.q‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hq) (show 0 < 1 + ‖z.2.q‖ by positivity)]
      have hp2 : ‖z.2.p‖ ^ 2 < 1 := by
        nlinarith [mul_pos (sub_pos.mpr hp) (show 0 < 1 + ‖z.2.p‖ by positivity)]
      have hphase' : ‖z.2‖ < 2 := by
        nlinarith [hphase, hq2, hp2, sq_nonneg (‖z.2‖ - 2)]
      exact hphase'.le.trans (by norm_num)
  have hfinite : volume Q < ⊤ :=
    (measure_mono hsub).trans_lt
      (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 4).measure_lt_top
  let c : ℝ × GKEK.Phase d := (-1 / 2, GKEK.Phase.mk 0 0)
  have hball : Metric.ball c (1 / 4) ⊆ Q := by
    intro z hz
    have hdist : dist z c < (1 / 4 : ℝ) := by simpa using hz
    have hdist' : |z.1 - (-1 / 2)| < (1 / 4 : ℝ) ∧
        ‖z.2 - (GKEK.Phase.mk 0 0 : GKEK.Phase d)‖ < (1 / 4 : ℝ) := by
      simpa [dist_eq_norm, Prod.norm_def, Real.norm_eq_abs, c] using hdist
    rcases hdist' with ⟨ht, hp₀⟩
    have hp : ‖z.2‖ < (1 / 4 : ℝ) := by
      have hzero : (GKEK.Phase.mk 0 0 : GKEK.Phase d) = 0 := by
        apply WithLp.ofLp_injective 2
        simp [GKEK.Phase.mk]
      rw [hzero, sub_zero] at hp₀
      exact hp₀
    have hq : ‖z.2.q‖ < (1 / 4 : ℝ) := lt_of_le_of_lt
      (WithLp.norm_fst_le (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d) z.2) hp
    have hp' : ‖z.2.p‖ < (1 / 4 : ℝ) := lt_of_le_of_lt
      (WithLp.norm_snd_le (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d) z.2) hp
    have ht' : -1 < z.1 ∧ z.1 ≤ 0 := by
      rw [abs_lt] at ht
      exact ⟨by linarith, by linarith⟩
    have hq1 : ‖z.2.q‖ < 1 := lt_trans hq (by norm_num)
    have hp1 : ‖z.2.p‖ < 1 := lt_trans hp' (by norm_num)
    simpa [Q, GKEK.kineticCylinder, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p] using ⟨ht'.1, ht'.2, hq1, hp1⟩
  have hpositive : 0 < volume Q :=
    (Metric.measure_ball_pos volume c (by norm_num)).trans_le (measure_mono hball)
  exact ⟨hpositive, hfinite⟩

/-- The rescaled poincare step in the proof of the kinetic intermediate value lemma, for the
backward cylinders of (used at the rescaled Poincaré estimate): every positive-radius cylinder is
measurable and has positive finite volume. -/
theorem ivlCylinderVolumeBounds {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z₀ : ℝ × GKEK.Phase d) :
    let Q := GKEK.kineticCylinder s hs z₀
    MeasurableSet Q ∧ 0 < (volume Q).toReal ∧ volume Q < ⊤ := by
  let Q := GKEK.kineticCylinder s hs z₀
  have hmeas : MeasurableSet Q := ivlCylinderVolumeBounds_measurable s hs z₀
  have hvolume := (GKEK.Internal.Regularity.cylinders s hs z₀).2.2.2
  have hunit := ivlCylinderVolumeBounds_unit (d := d)
  have hfactorPos : 0 < ENNReal.ofReal (s ^ (4 * d + 2)) :=
    ENNReal.ofReal_pos.mpr (pow_pos hs _)
  have hfactorTop : ENNReal.ofReal (s ^ (4 * d + 2)) < ⊤ := ENNReal.ofReal_lt_top
  have hvolumePos : 0 < volume Q := by
    rw [hvolume]
    exact ENNReal.mul_pos hfactorPos.ne' hunit.1.ne'
  have hvolumeTop : volume Q < ⊤ := by
    rw [hvolume]
    exact ENNReal.mul_lt_top hfactorTop hunit.2
  have hvolumeRealPos : 0 < (volume Q).toReal :=
    ENNReal.toReal_pos hvolumePos.ne' hvolumeTop.ne
  exact ⟨hmeas, hvolumeRealPos, hvolumeTop⟩

end GKEK.Internal.Regularity
