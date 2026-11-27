/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropHPIPosition
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Position-shift error estimate in the kinetic Poincaré argument -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private def hpiShiftErrorShift {d : ℕ} (ε : ℝ) (w : GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p)

private def hpiShiftErrorVector {d : ℕ} (ε : ℝ) (w : GKEK.Pos d) :
    ℝ × GKEK.Phase d := (0, GKEK.Phase.mk (ε • w) 0)

private instance instHpiShiftErrorSpaceTimeAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem hpiShiftErrorShift_eq_add {d : ℕ} (ε : ℝ)
    (w : GKEK.Pos d) (z : ℝ × GKEK.Phase d) :
    hpiShiftErrorShift ε w z = hpiShiftErrorVector ε w + z := by
  change (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) =
    (0 + z.1, GKEK.Phase.mk (ε • w) 0 + z.2)
  apply Prod.ext
  · simp
  apply WithLp.ofLp_injective
  have hz : z.2.ofLp = (z.2.q, z.2.p) := by
    apply Prod.ext <;> rfl
  rw [WithLp.ofLp_add, hz]
  change (z.2.q + ε • w, z.2.p) = (ε • w + z.2.q, 0 + z.2.p)
  exact Prod.ext (add_comm _ _) (by simp)

private theorem hpiShiftErrorShiftMeasurePreserving {d : ℕ} (ε : ℝ)
    (w : GKEK.Pos d) :
    MeasurePreserving (hpiShiftErrorShift ε w) volume volume := by
  convert measurePreserving_add_left volume (hpiShiftErrorVector ε w) using 1
  funext z
  exact hpiShiftErrorShift_eq_add ε w z

private theorem hpiShiftErrorShiftJointContinuous {d : ℕ} (ε : ℝ) :
    Continuous (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      hpiShiftErrorShift ε a.1 a.2) := by
  have hlinear : Continuous (fun w : GKEK.Pos d => ε • w) :=
    (ε • (ContinuousLinearMap.id ℝ (GKEK.Pos d))).continuous
  have hphase : Continuous (fun w : GKEK.Pos d => GKEK.Phase.mk (ε • w) 0) := by
    change Continuous (fun w => WithLp.toLp 2 (ε • w, (0 : GKEK.Pos d)))
    exact (WithLp.prod_continuous_toLp 2 _ _).comp
      (hlinear.prodMk continuous_const)
  have hvector : Continuous (fun w : GKEK.Pos d => hpiShiftErrorVector ε w) :=
    continuous_const.prodMk hphase
  have hadd : Continuous (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      hpiShiftErrorVector ε a.1 + a.2) :=
    (hvector.comp continuous_fst).add continuous_snd
  rw [show (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      hpiShiftErrorShift ε a.1 a.2) = fun a => hpiShiftErrorVector ε a.1 + a.2 by
        funext a
        exact hpiShiftErrorShift_eq_add ε a.1 a.2]
  exact hadd

private def hpiShiftErrorShear {d : ℕ} (ε : ℝ) :
    GKEK.Pos d × (ℝ × GKEK.Phase d) → GKEK.Pos d × (ℝ × GKEK.Phase d) :=
  fun a => (a.1, hpiShiftErrorShift ε a.1 a.2)

private theorem hpiShiftErrorVector_neg {d : ℕ} (ε : ℝ) (w : GKEK.Pos d) :
    hpiShiftErrorVector (-ε) w = -hpiShiftErrorVector ε w := by
  apply Prod.ext
  · simp [hpiShiftErrorVector]
  · apply WithLp.ofLp_injective
    simp [hpiShiftErrorVector, GKEK.Phase.mk, neg_smul]

private theorem hpiShiftErrorShearSurjective {d : ℕ} (ε : ℝ) :
    Function.Surjective (hpiShiftErrorShear (d := d) ε) := by
  rintro ⟨w, z⟩
  refine ⟨(w, hpiShiftErrorShift (-ε) w z), ?_⟩
  change (w, hpiShiftErrorShift ε w (hpiShiftErrorShift (-ε) w z)) = (w, z)
  apply Prod.ext
  · rfl
  · rw [hpiShiftErrorShift_eq_add (ε := ε), hpiShiftErrorShift_eq_add (ε := -ε),
      hpiShiftErrorVector_neg]
    simp

private theorem hpiShiftErrorShearMeasurableEmbedding {d : ℕ} (ε : ℝ) :
    MeasurableEmbedding (hpiShiftErrorShear (d := d) ε) := by
  have hc : Continuous (hpiShiftErrorShear (d := d) ε) :=
    continuous_fst.prodMk (hpiShiftErrorShiftJointContinuous (d := d) ε)
  have hcInv : Continuous (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      (a.1, hpiShiftErrorShift (-ε) a.1 a.2)) :=
    continuous_fst.prodMk (hpiShiftErrorShiftJointContinuous (d := d) (-ε))
  apply MeasurableEmbedding.of_measurable_inverse hc.measurable
  · rw [Set.range_eq_univ.mpr (hpiShiftErrorShearSurjective ε)]
    exact MeasurableSet.univ
  · exact hcInv.measurable
  · intro a
    rcases a with ⟨w, z⟩
    change (w, hpiShiftErrorShift (-ε) w (hpiShiftErrorShift ε w z)) = (w, z)
    apply Prod.ext
    · rfl
    · rw [hpiShiftErrorShift_eq_add (ε := -ε), hpiShiftErrorShift_eq_add (ε := ε),
        hpiShiftErrorVector_neg]
      simp

private theorem hpiShiftErrorShearMeasurePreserving {d : ℕ} (ε : ℝ)
    (B : Set (GKEK.Pos d)) :
    MeasurePreserving (hpiShiftErrorShear ε)
      ((volume.restrict B).prod volume) ((volume.restrict B).prod volume) := by
  apply MeasurePreserving.skew_product (MeasurePreserving.id (volume.restrict B))
  · exact (hpiShiftErrorShiftJointContinuous (d := d) ε).measurable
  · filter_upwards with w
    exact (hpiShiftErrorShiftMeasurePreserving (d := d) ε w).map_eq

private theorem hpiShiftErrorCylinderMeasurable {d : ℕ} :
    MeasurableSet (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hset : GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) =
      {z | -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1} := by
    ext z
    simp [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  rw [hset]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (continuous_norm.measurable.comp hq.measurable)
        measurable_const).inter
        (measurableSet_lt (continuous_norm.measurable.comp hp.measurable)
          measurable_const)))

private theorem hpiShiftErrorVMeasurable {d : ℕ} (η : ℝ) :
    MeasurableSet {z : ℝ × GKEK.Phase d |
      -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4} := by
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.fst z.2)
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous (fun z : ℝ × WithLp 2 (GKEK.Pos d × GKEK.Pos d) => WithLp.snd z.2)
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt (continuous_norm.measurable.comp hq.measurable)
        measurable_const).inter
        (measurableSet_lt (continuous_norm.measurable.comp hp.measurable)
          measurable_const)))

private theorem hpiShiftErrorShiftMapsIntoV {d : ℕ} {ε η : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η)
    {z : ℝ × GKEK.Phase d}
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η})
    {w : GKEK.Pos d} (hw : w ∈ Metric.ball 0 1) :
    hpiShiftErrorShift ε w z ∈
      {z : ℝ × GKEK.Phase d |
        -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4} := by
  change -4 < z.1 ∧ z.1 < -η / 2 ∧
    ‖z.2.q + ε • w‖ < 12 ∧ ‖z.2.p‖ < 4
  have hzcoords : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz.1
  have hwnorm : ‖w‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hw
  have hsmul : ‖ε • w‖ < ε := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    nlinarith
  have hq : ‖z.2.q + ε • w‖ < 2 := by
    calc
      ‖z.2.q + ε • w‖ ≤ ‖z.2.q‖ + ‖ε • w‖ := norm_add_le _ _
      _ < 1 + ε := add_lt_add_of_lt_of_lt hzcoords.2.2.1 hsmul
      _ < 2 := by linarith
  refine ⟨by linarith [hzcoords.1], ?_, by linarith, by linarith⟩
  exact lt_of_le_of_lt hz.2 (by linarith [hη])

private theorem hpiShiftErrorMapsIntoV {d : ℕ} {η : ℝ}
    (hη : 0 < η) {z : ℝ × GKEK.Phase d}
    (hz : z ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) ∩ {z | z.1 ≤ -η}) :
    z ∈ {z : ℝ × GKEK.Phase d |
      -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4} := by
  change -4 < z.1 ∧ z.1 < -η / 2 ∧ ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4
  have hzcoords : -1 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < 1 ∧ ‖z.2.p‖ < 1 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
      GKEK.Phase.mk] using hz.1
  refine ⟨by linarith [hzcoords.1], ?_, by linarith, by linarith⟩
  exact lt_of_le_of_lt hz.2 (by linarith [hη])

set_option linter.style.haveILetI false in
private theorem hpiShiftErrorProductIntegrable {d : ℕ} (ε : ℝ)
    (B : Set (GKEK.Pos d)) (hB : volume B < (∞ : ℝ≥0∞))
    (g : ℝ × GKEK.Phase d → ℝ) (hg : Integrable g volume) :
    Integrable (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      |g (hpiShiftErrorShift ε a.1 a.2) - g a.2|)
        ((volume.restrict B).prod volume) ∧
    Integrable (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
      |g (hpiShiftErrorShift ε a.1 a.2)|) ((volume.restrict B).prod volume) ∧
    Integrable (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) => |g a.2|)
        ((volume.restrict B).prod volume) := by
  let μ : Measure (GKEK.Pos d × (ℝ × GKEK.Phase d)) :=
    (volume.restrict B).prod volume
  letI instHpiShiftErrorBallFinite : IsFiniteMeasure (volume.restrict B) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hB⟩
  have hbase : Integrable (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) => g a.2) μ := by
    exact hg.comp_snd (volume.restrict B)
  have hbase₁ : MemLp (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) => g a.2) 1 μ :=
    memLp_one_iff_integrable.mpr hbase
  have hshift : Integrable
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        g (hpiShiftErrorShift ε a.1 a.2)) μ := by
    have hcomp := hbase₁.comp_measurePreserving
      (hpiShiftErrorShearMeasurePreserving ε B)
    have hcomp' : MemLp
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
          g (hpiShiftErrorShift ε a.1 a.2)) 1 μ := by
      simpa [μ, hpiShiftErrorShear, Function.comp_def] using hcomp
    exact memLp_one_iff_integrable.mp hcomp'
  have hdiff : Integrable
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        |g (hpiShiftErrorShift ε a.1 a.2) - g a.2|) μ := by
    simpa [Real.norm_eq_abs] using (hshift.sub hbase).norm
  have hshiftNorm : Integrable
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        |g (hpiShiftErrorShift ε a.1 a.2)|) μ := by
    simpa [Real.norm_eq_abs] using hshift.norm
  have hbaseNorm : Integrable
      (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) => |g a.2|) μ := by
    simpa [Real.norm_eq_abs] using hbase.norm
  exact ⟨by simpa [μ] using hdiff, by simpa [μ] using hshiftNorm,
    by simpa [μ] using hbaseNorm⟩

private noncomputable def hpiShiftErrorCutDifference {d : ℕ} (ε : ℝ)
    (B : Set (GKEK.Pos d)) (E : Set (ℝ × GKEK.Phase d))
    (g : ℝ × GKEK.Phase d → ℝ)
    (a : GKEK.Pos d × (ℝ × GKEK.Phase d)) : ℝ :=
  (Set.univ ×ˢ E).indicator
    ((B ×ˢ Set.univ).indicator (fun a =>
      |g (hpiShiftErrorShift ε a.1 a.2) - g a.2|)) a

private noncomputable def hpiShiftErrorCutShift {d : ℕ} (ε : ℝ)
    (B : Set (GKEK.Pos d)) (E : Set (ℝ × GKEK.Phase d))
    (g : ℝ × GKEK.Phase d → ℝ)
    (a : GKEK.Pos d × (ℝ × GKEK.Phase d)) : ℝ :=
  (Set.univ ×ˢ E).indicator
    ((B ×ˢ Set.univ).indicator (fun a =>
      |g (hpiShiftErrorShift ε a.1 a.2)|)) a

private noncomputable def hpiShiftErrorCutBase {d : ℕ}
    (B : Set (GKEK.Pos d)) (E : Set (ℝ × GKEK.Phase d))
    (g : ℝ × GKEK.Phase d → ℝ)
    (a : GKEK.Pos d × (ℝ × GKEK.Phase d)) : ℝ :=
  (Set.univ ×ˢ E).indicator
    ((B ×ˢ Set.univ).indicator (fun a => |g a.2|)) a

set_option linter.style.haveILetI false in
private theorem hpiShiftErrorCutIntegrable {d : ℕ} (ε : ℝ)
    (B : Set (GKEK.Pos d)) (hB : volume B < (∞ : ℝ≥0∞))
    (hBm : MeasurableSet B) (E : Set (ℝ × GKEK.Phase d)) (hEm : MeasurableSet E)
    (g : ℝ × GKEK.Phase d → ℝ) (hg : Integrable g volume) :
    Integrable (hpiShiftErrorCutDifference ε B E g)
        ((volume.restrict B).prod volume) ∧
    Integrable (hpiShiftErrorCutShift ε B E g)
        ((volume.restrict B).prod volume) ∧
    Integrable (hpiShiftErrorCutBase B E g)
        ((volume.restrict B).prod volume) := by
  let μ : Measure (GKEK.Pos d × (ℝ × GKEK.Phase d)) :=
    (volume.restrict B).prod volume
  rcases hpiShiftErrorProductIntegrable ε B hB g hg with
    ⟨hrawDiff, hrawShift, hrawBase⟩
  have hbdiff : Integrable
      ((B ×ˢ Set.univ).indicator (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        |g (hpiShiftErrorShift ε a.1 a.2) - g a.2|)) μ := by
    exact Integrable.indicator hrawDiff (hBm.prod MeasurableSet.univ)
  have hbdiffCut : Integrable
      ((Set.univ ×ˢ E).indicator ((B ×ˢ Set.univ).indicator
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
          |g (hpiShiftErrorShift ε a.1 a.2) - g a.2|))) μ := by
    exact Integrable.indicator hbdiff (MeasurableSet.univ.prod hEm)
  have hbshift : Integrable
      ((B ×ˢ Set.univ).indicator (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        |g (hpiShiftErrorShift ε a.1 a.2)|)) μ := by
    exact Integrable.indicator hrawShift (hBm.prod MeasurableSet.univ)
  have hbshiftCut : Integrable
      ((Set.univ ×ˢ E).indicator ((B ×ˢ Set.univ).indicator
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
          |g (hpiShiftErrorShift ε a.1 a.2)|))) μ := by
    exact Integrable.indicator hbshift (MeasurableSet.univ.prod hEm)
  have hbbase : Integrable
      ((B ×ˢ Set.univ).indicator (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
        |g a.2|)) μ := by
    exact Integrable.indicator hrawBase (hBm.prod MeasurableSet.univ)
  have hbbaseCut : Integrable
      ((Set.univ ×ˢ E).indicator ((B ×ˢ Set.univ).indicator
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) => |g a.2|))) μ := by
    exact Integrable.indicator hbbase (MeasurableSet.univ.prod hEm)
  change Integrable (hpiShiftErrorCutDifference ε B E g)
      ((volume.restrict B).prod volume) ∧
    Integrable (hpiShiftErrorCutShift ε B E g) ((volume.restrict B).prod volume) ∧
    Integrable (hpiShiftErrorCutBase B E g) ((volume.restrict B).prod volume)
  refine ⟨?_, ?_, ?_⟩
  · change Integrable
      ((Set.univ ×ˢ E).indicator ((B ×ˢ Set.univ).indicator
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
          |g (hpiShiftErrorShift ε a.1 a.2) - g a.2|))) μ
    exact hbdiffCut
  · change Integrable
      ((Set.univ ×ˢ E).indicator ((B ×ˢ Set.univ).indicator
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) =>
          |g (hpiShiftErrorShift ε a.1 a.2)|))) μ
    exact hbshiftCut
  · change Integrable
      ((Set.univ ×ˢ E).indicator ((B ×ˢ Set.univ).indicator
        (fun a : GKEK.Pos d × (ℝ × GKEK.Phase d) => |g a.2|))) μ
    exact hbbaseCut

/-- A step in the proof of the kinetic Poincaré inequality with error, extracted from the (J_1)
estimate. -/
theorem hpi_position_average_le_add_l1_error {d : ℕ} (ε η : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1) (hη : 0 < η) (hη1 : η < 1)
    (f u : (ℝ × GKEK.Phase d) → ℝ) :
    let E : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder (d := d) 1 (by norm_num) (0, GKEK.Phase.mk 0 0) ∩
        {z | z.1 ≤ -η}
    let V : Set (ℝ × GKEK.Phase d) :=
      {z : ℝ × GKEK.Phase d | -4 < z.1 ∧ z.1 < -η / 2 ∧
        ‖z.2.q‖ < 12 ∧ ‖z.2.p‖ < 4}
    let B₁ : Set (GKEK.Pos d) := Metric.ball 0 1
    let S : ((ℝ × GKEK.Phase d) → ℝ) → ℝ := fun h =>
      ∫ z in E, ∫ w in B₁,
        |h (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - h z| ∂volume ∂volume
    IntegrableOn f V volume → IntegrableOn u V volume →
      S u ≤ S f + 2 * ((volume : Measure (GKEK.Pos d)) B₁).toReal *
        ∫ z in V, ‖u z - f z‖ ∂volume := by
  have _hη1 : η < 1 := hη1
  intro E V B₁ S hf hu
  have hEmeas : MeasurableSet E := by
    dsimp [E]
    exact hpiShiftErrorCylinderMeasurable.inter
      (measurableSet_le measurable_fst measurable_const)
  have hVmeas : MeasurableSet V := by
    simpa [V] using hpiShiftErrorVMeasurable (d := d) η
  have hBmeas : MeasurableSet B₁ := Metric.isOpen_ball.measurableSet
  have hBfinite : volume B₁ < (∞ : ℝ≥0∞) := measure_ball_lt_top
  let μW : Measure (GKEK.Pos d) := volume.restrict B₁
  let μ : Measure (GKEK.Pos d × (ℝ × GKEK.Phase d)) := μW.prod volume
  have hFint : Integrable (V.indicator f) volume := hf.integrable_indicator hVmeas
  have hUint : Integrable (V.indicator u) volume := hu.integrable_indicator hVmeas
  have hdiffOn : IntegrableOn (fun z => u z - f z) V volume := hu.sub hf
  have hGint : Integrable (V.indicator (fun z => u z - f z)) volume :=
    hdiffOn.integrable_indicator hVmeas
  let Ff : ℝ × GKEK.Phase d → ℝ := V.indicator f
  let Fu : ℝ × GKEK.Phase d → ℝ := V.indicator u
  let Fg : ℝ × GKEK.Phase d → ℝ := V.indicator (fun z => u z - f z)
  have hF_agree : ∀ z ∈ V, Ff z = f z := by
    intro z hz
    simp [Ff, hz]
  have hU_agree : ∀ z ∈ V, Fu z = u z := by
    intro z hz
    simp [Fu, hz]
  have hG_agree : ∀ z ∈ V, Fg z = u z - f z := by
    intro z hz
    simp [Fg, hz]
  have hCutF := hpiShiftErrorCutIntegrable ε B₁ hBfinite hBmeas E hEmeas Ff hFint
  have hCutU := hpiShiftErrorCutIntegrable ε B₁ hBfinite hBmeas E hEmeas Fu hUint
  have hCutG := hpiShiftErrorCutIntegrable ε B₁ hBfinite hBmeas E hEmeas Fg hGint
  have hHf : Integrable (hpiShiftErrorCutDifference ε B₁ E Ff) μ := by
    change Integrable (hpiShiftErrorCutDifference ε B₁ E Ff) (μW.prod volume)
    exact hCutF.1
  have hHu : Integrable (hpiShiftErrorCutDifference ε B₁ E Fu) μ := by
    change Integrable (hpiShiftErrorCutDifference ε B₁ E Fu) (μW.prod volume)
    exact hCutU.1
  have hHgShift : Integrable (hpiShiftErrorCutShift ε B₁ E Fg) μ := by
    change Integrable (hpiShiftErrorCutShift ε B₁ E Fg) (μW.prod volume)
    exact hCutG.2.1
  have hHgBase : Integrable (hpiShiftErrorCutBase B₁ E Fg) μ := by
    change Integrable (hpiShiftErrorCutBase B₁ E Fg) (μW.prod volume)
    exact hCutG.2.2
  have hSRepresentation (h F : (ℝ × GKEK.Phase d) → ℝ)
      (hFint : Integrable F volume) (hF_agree : ∀ z ∈ V, F z = h z) :
      S h = ∫ a, hpiShiftErrorCutDifference ε B₁ E F a ∂μ := by
    let D : GKEK.Pos d × (ℝ × GKEK.Phase d) → ℝ := fun a =>
      (B₁ ×ˢ Set.univ).indicator (fun a =>
        |F (hpiShiftErrorShift ε a.1 a.2) - F a.2|) a
    let H : GKEK.Pos d × (ℝ × GKEK.Phase d) → ℝ :=
      (Set.univ ×ˢ E).indicator D
    have hH : Integrable H μ := by
      change Integrable (hpiShiftErrorCutDifference ε B₁ E F) (μW.prod volume)
      exact hpiShiftErrorCutIntegrable ε B₁ hBfinite hBmeas E hEmeas F hFint |>.1
    have hpoint (w : GKEK.Pos d) (z : ℝ × GKEK.Phase d)
        (hw : w ∈ B₁) (hz : z ∈ E) :
        H (w, z) = |h (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - h z| := by
      have hzV := hpiShiftErrorMapsIntoV hη hz
      have hz'V := hpiShiftErrorShiftMapsIntoV hε hε1 hη hz hw
      have hpairE : (w, z) ∈ Set.univ ×ˢ E := ⟨Set.mem_univ _, hz⟩
      have hpairB : (w, z) ∈ B₁ ×ˢ Set.univ := ⟨hw, Set.mem_univ _⟩
      change (Set.univ ×ˢ E).indicator D (w, z) = _
      simp only [Set.indicator_of_mem hpairE, D, Set.indicator_of_mem hpairB]
      rw [hF_agree _ hz'V, hF_agree _ hzV]
      rfl
    have htargetStart :
        S h = ∫ z in E, ∫ w in B₁, H (w, z) ∂volume ∂volume := by
      change (∫ z in E, ∫ w in B₁,
        |h (z.1, GKEK.Phase.mk (z.2.q + ε • w) z.2.p) - h z| ∂volume ∂volume) = _
      apply setIntegral_congr_fun hEmeas
      intro z hz
      apply setIntegral_congr_fun hBmeas
      intro w hw
      exact (hpoint w z hw hz).symm
    have htargetStart' :
        S h = ∫ z in E, ∫ w, H (w, z) ∂μW ∂volume := by
      simpa [μW] using htargetStart
    have hHrepr (w : GKEK.Pos d) (z : ℝ × GKEK.Phase d) :
        H (w, z) = E.indicator (fun z => D (w, z)) z := by
      by_cases hz : z ∈ E <;> simp [H, hz]
    have htargetFull :
        (∫ z in E, ∫ w, H (w, z) ∂μW ∂volume) =
          ∫ z, ∫ w, H (w, z) ∂μW ∂volume := by
      calc
        _ = ∫ z in E, ∫ w, D (w, z) ∂μW ∂volume := by
          apply setIntegral_congr_fun hEmeas
          intro z hz
          apply integral_congr_ae
          filter_upwards with w
          simp [H, hz]
        _ = ∫ z, ∫ w, H (w, z) ∂μW ∂volume := by
          symm
          calc
            ∫ z, ∫ w, H (w, z) ∂μW ∂volume =
                ∫ z, ∫ w, E.indicator (fun z => D (w, z)) z ∂μW ∂volume := by
              apply integral_congr_ae
              filter_upwards with z
              apply integral_congr_ae
              filter_upwards with w
              exact hHrepr w z
            _ = ∫ z in E, ∫ w, D (w, z) ∂μW ∂volume := by
              simpa [Function.uncurry] using
                (integral_integral_indicator (μ := volume) (ν := μW)
                  (f := fun z w => D (w, z)) hEmeas)
    have hswap :
        (∫ w, ∫ z, H (w, z) ∂volume ∂μW) =
          ∫ z, ∫ w, H (w, z) ∂μW ∂volume := by
      simpa [Function.uncurry] using
        (integral_integral_swap (μ := μW) (ν := volume)
          (f := fun w z => H (w, z)) hH)
    calc
      S h = ∫ z in E, ∫ w, H (w, z) ∂μW ∂volume := htargetStart'
      _ = ∫ z, ∫ w, H (w, z) ∂μW ∂volume := htargetFull
      _ = ∫ w, ∫ z, H (w, z) ∂volume ∂μW := hswap.symm
      _ = ∫ a, H a ∂μ := (integral_prod H hH).symm
  have hS_u : S u = ∫ a, hpiShiftErrorCutDifference ε B₁ E Fu a ∂μ :=
    hSRepresentation u Fu hUint hU_agree
  have hS_f : S f = ∫ a, hpiShiftErrorCutDifference ε B₁ E Ff a ∂μ :=
    hSRepresentation f Ff hFint hF_agree
  have htriangle : ∀ a,
      hpiShiftErrorCutDifference ε B₁ E Fu a ≤
        hpiShiftErrorCutDifference ε B₁ E Ff a +
          hpiShiftErrorCutShift ε B₁ E Fg a + hpiShiftErrorCutBase B₁ E Fg a := by
    intro a
    rcases a with ⟨w, z⟩
    by_cases hB : (w, z) ∈ B₁ ×ˢ Set.univ
    · by_cases hE : (w, z) ∈ Set.univ ×ˢ E
      · have hw : w ∈ B₁ := hB.1
        have hz : z ∈ E := hE.2
        have hzV := hpiShiftErrorMapsIntoV hη hz
        have hz'V := hpiShiftErrorShiftMapsIntoV hε hε1 hη hz hw
        have hFz := hF_agree z hzV
        have hFsz := hF_agree (hpiShiftErrorShift ε w z) hz'V
        have hUz := hU_agree z hzV
        have hUsz := hU_agree (hpiShiftErrorShift ε w z) hz'V
        have hGz := hG_agree z hzV
        have hGsz := hG_agree (hpiShiftErrorShift ε w z) hz'V
        have hactual :
            |u (hpiShiftErrorShift ε w z) - u z| ≤
              |f (hpiShiftErrorShift ε w z) - f z| +
                |(u - f) (hpiShiftErrorShift ε w z)| + |(u - f) z| := by
          calc
            _ = |(f (hpiShiftErrorShift ε w z) - f z) +
                ((u - f) (hpiShiftErrorShift ε w z) - (u - f) z)| := by
                  congr 1
                  simp only [Pi.sub_apply]
                  ring
            _ ≤ |f (hpiShiftErrorShift ε w z) - f z| +
                |(u - f) (hpiShiftErrorShift ε w z) - (u - f) z| := by
                  simpa [Real.norm_eq_abs] using
                    (norm_add_le (f (hpiShiftErrorShift ε w z) - f z)
                      ((u - f) (hpiShiftErrorShift ε w z) - (u - f) z))
            _ ≤ |f (hpiShiftErrorShift ε w z) - f z| +
                (|(u - f) (hpiShiftErrorShift ε w z)| + |(u - f) z|) := by
                  have hGnorm :
                      |(u - f) (hpiShiftErrorShift ε w z) - (u - f) z| ≤
                        |(u - f) (hpiShiftErrorShift ε w z)| + |(u - f) z| := by
                    simpa only [abs_neg, sub_zero, zero_sub] using
                      (abs_sub_le ((u - f) (hpiShiftErrorShift ε w z)) (0 : ℝ)
                        ((u - f) z))
                  calc
                    _ = |(u - f) (hpiShiftErrorShift ε w z) - (u - f) z| +
                        |f (hpiShiftErrorShift ε w z) - f z| := by ac_rfl
                    _ ≤ |f (hpiShiftErrorShift ε w z) - f z| +
                        (|(u - f) (hpiShiftErrorShift ε w z)| + |(u - f) z|) :=
                          calc
                            _ ≤ (|(u - f) (hpiShiftErrorShift ε w z)| + |(u - f) z|) +
                                |f (hpiShiftErrorShift ε w z) - f z| :=
                                  add_le_add_left hGnorm _
                            _ = _ := by ac_rfl
                    _ = _ := by ac_rfl
            _ = _ := by ring
        simp only [hpiShiftErrorCutDifference, hpiShiftErrorCutShift,
          hpiShiftErrorCutBase, Set.indicator_of_mem hB, Set.indicator_of_mem hE]
        rw [hFsz, hFz, hUz, hUsz, hGsz, hGz]
        exact hactual
      · have hEpair : (w, z) ∉ Set.univ ×ˢ E := by simpa using hE
        simp only [hpiShiftErrorCutDifference, hpiShiftErrorCutShift,
          hpiShiftErrorCutBase, Set.indicator_of_notMem hEpair,
          add_zero]
        norm_num
    · have hBpair : (w, z) ∉ B₁ ×ˢ Set.univ := by simpa using hB
      by_cases hz : z ∈ E
      · have hEpair : (w, z) ∈ Set.univ ×ˢ E := ⟨Set.mem_univ _, hz⟩
        simp only [hpiShiftErrorCutDifference, hpiShiftErrorCutShift,
          hpiShiftErrorCutBase]
        simp_rw [Set.indicator_of_mem hEpair, Set.indicator_of_notMem hBpair]
        norm_num
      · have hEpair : (w, z) ∉ Set.univ ×ˢ E := by simpa using hz
        simp only [hpiShiftErrorCutDifference, hpiShiftErrorCutShift,
          hpiShiftErrorCutBase]
        simp_rw [Set.indicator_of_notMem hEpair]
        norm_num
  have hsum : Integrable
      (fun a => hpiShiftErrorCutDifference ε B₁ E Ff a +
        hpiShiftErrorCutShift ε B₁ E Fg a + hpiShiftErrorCutBase B₁ E Fg a) μ :=
    (hHf.add hHgShift).add hHgBase
  have hmainIntegral :
      (∫ a, hpiShiftErrorCutDifference ε B₁ E Fu a ∂μ) ≤
        (∫ a, hpiShiftErrorCutDifference ε B₁ E Ff a ∂μ) +
          (∫ a, hpiShiftErrorCutShift ε B₁ E Fg a ∂μ) +
            ∫ a, hpiShiftErrorCutBase B₁ E Fg a ∂μ := by
    calc
      _ ≤ ∫ a, hpiShiftErrorCutDifference ε B₁ E Ff a +
          hpiShiftErrorCutShift ε B₁ E Fg a + hpiShiftErrorCutBase B₁ E Fg a ∂μ :=
            integral_mono_ae hHu hsum (Filter.Eventually.of_forall htriangle)
      _ = _ := by
        rw [show (∫ a, (hpiShiftErrorCutDifference ε B₁ E Ff a +
            hpiShiftErrorCutShift ε B₁ E Fg a) +
              hpiShiftErrorCutBase B₁ E Fg a ∂μ) =
            (∫ a, hpiShiftErrorCutDifference ε B₁ E Ff a +
              hpiShiftErrorCutShift ε B₁ E Fg a ∂μ) +
              ∫ a, hpiShiftErrorCutBase B₁ E Fg a ∂μ from
          integral_add (hHf.add hHgShift) hHgBase]
        rw [integral_add hHf hHgShift]
  rcases hpiShiftErrorProductIntegrable ε B₁ hBfinite Fg hGint with
    ⟨_, hrawShift, hrawBase⟩
  have hcutShiftBound :
      (∫ a, hpiShiftErrorCutShift ε B₁ E Fg a ∂μ) ≤
        ∫ a, |Fg (hpiShiftErrorShift ε a.1 a.2)| ∂μ := by
    apply integral_mono hHgShift hrawShift
    intro a
    by_cases hB : a ∈ B₁ ×ˢ Set.univ <;>
      by_cases hE : a ∈ Set.univ ×ˢ E <;>
      simp [hpiShiftErrorCutShift, hB, hE]
  have hcutBaseBound :
      (∫ a, hpiShiftErrorCutBase B₁ E Fg a ∂μ) ≤
        ∫ a, |Fg a.2| ∂μ := by
    apply integral_mono hHgBase hrawBase
    intro a
    by_cases hB : a ∈ B₁ ×ˢ Set.univ <;>
      by_cases hE : a ∈ Set.univ ×ˢ E <;>
      simp [hpiShiftErrorCutBase, hB, hE]
  have hshiftIntegral :
      (∫ a, |Fg (hpiShiftErrorShift ε a.1 a.2)| ∂μ) = ∫ a, |Fg a.2| ∂μ := by
    have hcomp := (hpiShiftErrorShearMeasurePreserving ε B₁).integral_comp
      (hpiShiftErrorShearMeasurableEmbedding ε) (fun a => |Fg a.2|)
    simpa [μ, μW, hpiShiftErrorShear] using hcomp
  have hbaseIntegral :
      (∫ a, |Fg a.2| ∂μ) =
        ((volume : Measure (GKEK.Pos d)) B₁).toReal * ∫ z, |Fg z| ∂volume := by
    have hmass : μW.real Set.univ = (volume B₁).toReal := by
      simp [μW, Measure.real_def]
    calc
      (∫ a, |Fg a.2| ∂((volume.restrict B₁).prod volume)) =
          ((volume.restrict B₁).real Set.univ) • ∫ z, |Fg z| ∂volume :=
        integral_fun_snd (fun z : ℝ × GKEK.Phase d => |Fg z|)
      _ = (volume B₁).toReal * ∫ z, |Fg z| ∂volume := by
        rw [smul_eq_mul, hmass]
  have hnormError :
      (∫ z, |Fg z| ∂volume) = ∫ z in V, ‖u z - f z‖ ∂volume := by
    have hfun : (fun z => |Fg z|) = V.indicator (fun z => ‖u z - f z‖) := by
      funext z
      by_cases hz : z ∈ V <;> simp [Fg, hz, Real.norm_eq_abs]
    rw [hfun, integral_indicator hVmeas]
  have hshiftBound :
      (∫ a, hpiShiftErrorCutShift ε B₁ E Fg a ∂μ) ≤
        ((volume : Measure (GKEK.Pos d)) B₁).toReal *
          ∫ z in V, ‖u z - f z‖ ∂volume := by
    calc
      _ ≤ ∫ a, |Fg (hpiShiftErrorShift ε a.1 a.2)| ∂μ := hcutShiftBound
      _ = ∫ a, |Fg a.2| ∂μ := hshiftIntegral
      _ = _ := by rw [hbaseIntegral, hnormError]
  have hbaseBound :
      (∫ a, hpiShiftErrorCutBase B₁ E Fg a ∂μ) ≤
        ((volume : Measure (GKEK.Pos d)) B₁).toReal *
          ∫ z in V, ‖u z - f z‖ ∂volume := by
    calc
      _ ≤ ∫ a, |Fg a.2| ∂μ := hcutBaseBound
      _ = _ := by rw [hbaseIntegral, hnormError]
  have hfinalIntegral :
      (∫ a, hpiShiftErrorCutDifference ε B₁ E Fu a ∂μ) ≤
        (∫ a, hpiShiftErrorCutDifference ε B₁ E Ff a ∂μ) +
          2 * ((volume : Measure (GKEK.Pos d)) B₁).toReal *
            ∫ z in V, ‖u z - f z‖ ∂volume := by
    calc
      _ ≤ (∫ a, hpiShiftErrorCutDifference ε B₁ E Ff a ∂μ) +
          (∫ a, hpiShiftErrorCutShift ε B₁ E Fg a ∂μ) +
            ∫ a, hpiShiftErrorCutBase B₁ E Fg a ∂μ := hmainIntegral
      _ ≤ (∫ a, hpiShiftErrorCutDifference ε B₁ E Ff a ∂μ) +
          (((volume : Measure (GKEK.Pos d)) B₁).toReal *
            ∫ z in V, ‖u z - f z‖ ∂volume) +
          ((volume : Measure (GKEK.Pos d)) B₁).toReal *
            ∫ z in V, ‖u z - f z‖ ∂volume := by
            gcongr
      _ = _ := by ring
  change S u ≤ S f + 2 * ((volume : Measure (GKEK.Pos d)) B₁).toReal *
      ∫ z in V, ‖u z - f z‖ ∂volume
  calc
    S u = ∫ a, hpiShiftErrorCutDifference ε B₁ E Fu a ∂μ := hS_u
    _ ≤ _ := hfinalIntegral
    _ = S f + 2 * ((volume : Measure (GKEK.Pos d)) B₁).toReal *
        ∫ z in V, ‖u z - f z‖ ∂volume := by rw [← hS_f]

end GKEK.Internal.Regularity

