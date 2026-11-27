/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemVitaliWeakMaximal
public import GeometricKineticEK.Helper.Std.StdMaximalDensityArgument

/-!
# Almost-everywhere kinetic density
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace GKEK.Internal.Regularity

private abbrev Aux (d : ℕ) := WithLp 2 (ℝ × GKEK.Phase d)
private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin (Module.finrank ℝ (Aux d)))

private noncomputable def coord (d : ℕ) : Euc d ≃ᵐ (ℝ × GKEK.Phase d) :=
  ((stdOrthonormalBasis ℝ (Aux d)).repr.symm.toMeasurableEquiv).trans
    (MeasurableEquiv.toLp 2 (ℝ × GKEK.Phase d)).symm

private theorem coordMP (d : ℕ) :
    MeasurePreserving (coord d) (volume : Measure (Euc d))
      (volume : Measure (ℝ × GKEK.Phase d)) := by
  exact (LinearIsometryEquiv.measurePreserving (stdOrthonormalBasis ℝ (Aux d)).repr.symm).trans
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (GKEK.Phase d))

private noncomputable def coordCL (d : ℕ) : Euc d ≃L[ℝ] (ℝ × GKEK.Phase d) :=
  ((stdOrthonormalBasis ℝ (Aux d)).repr.symm.toContinuousLinearEquiv).trans
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (GKEK.Phase d))

private theorem coord_eq_coordCL (d : ℕ) (x : Euc d) :
    coord d x = coordCL d x := by rfl

private theorem coord_outerMeasure_preimage (d : ℕ) (A : Set (ℝ × GKEK.Phase d)) :
    volume.toOuterMeasure ((coord d) ⁻¹' A) = volume.toOuterMeasure A := by
  change (volume : Measure (Euc d)) ((coord d) ⁻¹' A) =
    (volume : Measure (ℝ × GKEK.Phase d)) A
  calc
    (volume : Measure (Euc d)) ((coord d) ⁻¹' A) =
        Measure.map (coord d) (volume : Measure (Euc d)) A :=
      ((coord d).map_apply (μ := volume) A).symm
    _ = (volume : Measure (ℝ × GKEK.Phase d)) A := by rw [(coordMP d).map_eq]

private theorem coveringCylinder_mem_iff {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z y : ℝ × GKEK.Phase d) :
    y ∈ GKEK.Internal.Regularity.coveringCylinder s hs z ↔
      -2 * s ^ 2 < y.1 - z.1 ∧ y.1 - z.1 ≤ 2 * s ^ 2 ∧
        ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ < (2 * s) ^ 3 ∧
        ‖y.2.p - z.2.p‖ < 2 * s := by
  simp only [GKEK.Internal.Regularity.coveringCylinder, GKEK.kineticCylinder,
    GKEK.kolmogorovMul, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    Set.mem_ofPred_eq, add_zero]
  have htime : z.1 + 2 * s ^ 2 - (2 * s) ^ 2 < y.1 ↔
      -2 * s ^ 2 < y.1 - z.1 := by
    have hr : (2 * s) ^ 2 = 4 * s ^ 2 := by ring
    rw [hr]
    constructor <;> intro h <;> nlinarith
  have htime' : y.1 ≤ z.1 + 2 * s ^ 2 ↔ y.1 - z.1 ≤ 2 * s ^ 2 := by
    constructor <;> intro h <;> linarith
  have hq' : y.2.ofLp.1 - (z.2.ofLp.1 + (2 * s ^ 2) • z.2.ofLp.2) -
        (y.1 - (z.1 + 2 * s ^ 2)) • z.2.ofLp.2 =
      y.2.ofLp.1 - z.2.ofLp.1 - (y.1 - z.1) • z.2.ofLp.2 := by module
  rw [htime, htime']
  constructor
  · rintro ⟨ht, ht', hp, hqmem⟩
    exact ⟨ht, ht', by simpa only [hq'] using hp, hqmem⟩
  · rintro ⟨ht, ht', hp, hqmem⟩
    exact ⟨ht, ht', by simpa only [← hq'] using hp, hqmem⟩

private theorem phase_norm_sub_le {d : ℕ} (x y : GKEK.Phase d) :
    ‖x - y‖ ≤ ‖x.q - y.q‖ + ‖x.p - y.p‖ := by
  have hxy : x - y = GKEK.Phase.mk (x.q - y.q) (x.p - y.p) := by
    apply WithLp.ofLp_injective 2
    change (x.q - y.q, x.p - y.p) = (x.q - y.q, x.p - y.p)
    rfl
  have hsplit : GKEK.Phase.mk (x.q - y.q) (x.p - y.p) =
      GKEK.Phase.mk (x.q - y.q) 0 + GKEK.Phase.mk 0 (x.p - y.p) := by
    apply WithLp.ofLp_injective 2
    simp [GKEK.Phase.mk]
  rw [hxy, hsplit]
  calc
    _ ≤ ‖GKEK.Phase.mk (x.q - y.q) 0‖ +
        ‖GKEK.Phase.mk 0 (x.p - y.p)‖ := norm_add_le _ _
    _ = _ := by simp [GKEK.Phase.mk]

private theorem coveringCylinder_distance_le {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z y : ℝ × GKEK.Phase d)
    (hy : y ∈ GKEK.Internal.Regularity.coveringCylinder s hs z) :
    ‖y - z‖ ≤ (2 * s) ^ 2 + (2 * s) ^ 3 + (2 * s) ^ 2 * ‖z.2.p‖ + 2 * s := by
  have hm := (coveringCylinder_mem_iff s hs z y).mp hy
  let r : ℝ := 2 * s
  let T : ℝ := r ^ 2 + r ^ 3 + r ^ 2 * ‖z.2.p‖ + r
  have htime : |y.1 - z.1| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [hm.1, hm.2.1]
  have hqnorm : ‖y.2.q - z.2.q‖ ≤ r ^ 3 + r ^ 2 * ‖z.2.p‖ := by
    have heq : y.2.q - z.2.q =
        (y.2.q - z.2.q - (y.1 - z.1) • z.2.p) + (y.1 - z.1) • z.2.p := by
      module
    rw [heq]
    calc
      _ ≤ ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ +
          ‖(y.1 - z.1) • z.2.p‖ := norm_add_le _ _
      _ ≤ r ^ 3 + r ^ 2 * ‖z.2.p‖ := by
        have hshear : ‖(y.1 - z.1) • z.2.p‖ =
            |y.1 - z.1| * ‖z.2.p‖ := norm_smul _ _
        rw [hshear]
        exact add_le_add hm.2.2.1.le
          (mul_le_mul_of_nonneg_right htime (norm_nonneg _))
  have hpnorm : ‖y.2.p - z.2.p‖ ≤ r := hm.2.2.2.le
  have hphase : ‖y.2 - z.2‖ ≤ r ^ 3 + r ^ 2 * ‖z.2.p‖ + r := by
    calc
      _ ≤ ‖y.2.q - z.2.q‖ + ‖y.2.p - z.2.p‖ := phase_norm_sub_le _ _
      _ ≤ _ := add_le_add hqnorm hpnorm
  have hr : 0 < r := by dsimp [r]; positivity
  have hrest : 0 ≤ r ^ 3 + r ^ 2 * ‖z.2.p‖ + r := by positivity
  have htimeT : |y.1 - z.1| ≤ T := by
    apply htime.trans
    calc
      r ^ 2 ≤ r ^ 2 + (r ^ 3 + r ^ 2 * ‖z.2.p‖ + r) := le_add_of_nonneg_right hrest
      _ = T := by dsimp [T]; ring
  have hphaseT : ‖y.2 - z.2‖ ≤ T := by
    exact hphase.trans (by dsimp [T]; linarith)
  change ‖y - z‖ ≤ T
  rw [Prod.norm_def]
  apply max_le
  · simpa [Real.norm_eq_abs] using htimeT
  · exact hphaseT

private theorem coveringCylinder_subset_ball {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    GKEK.Internal.Regularity.coveringCylinder s hs z ⊆
      Metric.ball z ((2 * s) ^ 2 + (2 * s) ^ 3 + (2 * s) ^ 2 * ‖z.2.p‖ +
        2 * s + 1) := by
  intro y hy
  rw [Metric.mem_ball, dist_eq_norm]
  have h := coveringCylinder_distance_le s hs z y hy
  change ‖y - z‖ < _
  linarith

private def coveringCylinderOpen {d : ℕ} (s : ℝ) (z : ℝ × GKEK.Phase d) :
    Set (ℝ × GKEK.Phase d) := {y |
      -2 * s ^ 2 < y.1 - z.1 ∧ y.1 - z.1 < 2 * s ^ 2 ∧
        ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ < (2 * s) ^ 3 ∧
        ‖y.2.p - z.2.p‖ < 2 * s}

private theorem coveringCylinderOpen_isOpen {d : ℕ} (s : ℝ)
    (z : ℝ × GKEK.Phase d) : IsOpen (coveringCylinderOpen s z) := by
  have ht : Continuous fun y : ℝ × GKEK.Phase d => y.1 - z.1 :=
    continuous_fst.sub continuous_const
  have hqcoord : Continuous fun y : ℝ × GKEK.Phase d => y.2.q := by
    change Continuous fun y : ℝ × GKEK.Phase d => WithLp.fst y.2
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcoord : Continuous fun y : ℝ × GKEK.Phase d => y.2.p := by
    change Continuous fun y : ℝ × GKEK.Phase d => WithLp.snd y.2
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hq : Continuous fun y : ℝ × GKEK.Phase d =>
      y.2.q - z.2.q - (y.1 - z.1) • z.2.p := by fun_prop
  have hp : Continuous fun y : ℝ × GKEK.Phase d => y.2.p - z.2.p := by fun_prop
  change IsOpen ({y : ℝ × GKEK.Phase d | -2 * s ^ 2 < y.1 - z.1} ∩
    ({y : ℝ × GKEK.Phase d | y.1 - z.1 < 2 * s ^ 2} ∩
      ({y : ℝ × GKEK.Phase d | ‖y.2.q - z.2.q - (y.1 - z.1) • z.2.p‖ < (2 * s) ^ 3} ∩
        {y : ℝ × GKEK.Phase d | ‖y.2.p - z.2.p‖ < 2 * s})))
  exact (isOpen_lt continuous_const ht).inter
    ((isOpen_lt ht continuous_const).inter
      ((isOpen_lt (continuous_norm.comp hq) continuous_const).inter
        (isOpen_lt (continuous_norm.comp hp) continuous_const)))

private theorem coveringCylinderOpen_subset {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    coveringCylinderOpen s z ⊆ GKEK.Internal.Regularity.coveringCylinder s hs z := by
  intro y hy
  apply (coveringCylinder_mem_iff s hs z y).mpr
  exact ⟨hy.1, hy.2.1.le, hy.2.2⟩

private theorem coveringCylinder_measurable {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    MeasurableSet (GKEK.Internal.Regularity.coveringCylinder s hs z) := by
  simp only [GKEK.Internal.Regularity.coveringCylinder, GKEK.kineticCylinder,
    Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem coveringCylinder_volumeFacts {d : ℕ} (s : ℝ) (hs : 0 < s)
    (z : ℝ × GKEK.Phase d) :
    0 < volume (GKEK.Internal.Regularity.coveringCylinder s hs z) ∧
      volume (GKEK.Internal.Regularity.coveringCylinder s hs z) < ∞ := by
  have hopen : IsOpen (coveringCylinderOpen s z) := coveringCylinderOpen_isOpen s z
  have hcenter : z ∈ coveringCylinderOpen s z := by
    simp [coveringCylinderOpen, hs]
  have hpos : 0 < volume (coveringCylinderOpen s z) :=
    hopen.measure_pos volume ⟨z, hcenter⟩
  have hsub := coveringCylinderOpen_subset s hs z
  have hpos' : 0 < volume (GKEK.Internal.Regularity.coveringCylinder s hs z) :=
    lt_of_lt_of_le hpos (measure_mono hsub)
  have hbounded : Bornology.IsBounded
      (GKEK.Internal.Regularity.coveringCylinder s hs z) := by
    exact (Metric.isBounded_iff_subset_ball z).2
      ⟨(2 * s) ^ 2 + (2 * s) ^ 3 + (2 * s) ^ 2 * ‖z.2.p‖ + 2 * s + 1,
        coveringCylinder_subset_ball s hs z⟩
  exact ⟨hpos', hbounded.measure_lt_top⟩

private theorem coveringCylinder_shrinks {d : ℕ} (z : ℝ × GKEK.Phase d)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ > 0, ∀ s (hs : 0 < s), s < δ →
      GKEK.Internal.Regularity.coveringCylinder s hs z ⊆ Metric.ball z ε := by
  let K : ℝ := 14 + 4 * ‖z.2.p‖
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), ?_⟩
  intro s hs hsδ y hy
  have hs1 : s < 1 := (lt_min_iff.mp hsδ).1
  have hsquot : s < ε / K := (lt_min_iff.mp hsδ).2
  have hs2 : s ^ 2 ≤ s := by
    have hs1' : 0 ≤ 1 - s := by linarith
    nlinarith [mul_nonneg (le_of_lt hs) hs1']
  have hs3 : s ^ 3 ≤ s := by
    have hmul := mul_le_mul_of_nonneg_left hs2 (le_of_lt hs)
    nlinarith [hs2, hmul]
  have hrad : (2 * s) ^ 2 + (2 * s) ^ 3 +
      (2 * s) ^ 2 * ‖z.2.p‖ + 2 * s ≤ K * s := by
    dsimp [K]
    nlinarith [mul_le_mul_of_nonneg_right hs2 (norm_nonneg z.2.p), hs3]
  have hKε : K * s < ε := by
    calc
      K * s = s * K := by ring
      _ < ε := (lt_div_iff₀ hK).mp hsquot
  have hdist := coveringCylinder_distance_le s hs z y hy
  rw [Metric.mem_ball, dist_eq_norm]
  change ‖y - z‖ < ε
  exact lt_of_le_of_lt (hdist.trans hrad) hKε

private def euclideanCoveringCylinder {d : ℕ} (z : Euc d) (s : ℝ) : Set (Euc d) :=
  if hs : 0 < s then
    (coord d) ⁻¹' GKEK.Internal.Regularity.coveringCylinder s hs (coord d z)
  else ∅

private theorem euclideanCoveringCylinder_measurable {d : ℕ} (z : Euc d)
    (s : ℝ) (hs : 0 < s) : MeasurableSet (euclideanCoveringCylinder z s) := by
  simp only [euclideanCoveringCylinder, dite_eq_left hs]
  exact (coveringCylinder_measurable s hs (coord d z)).preimage (coord d).measurable

private theorem euclideanCoveringCylinder_volumeFacts {d : ℕ} (z : Euc d)
    (s : ℝ) (hs : 0 < s) :
    0 < volume (euclideanCoveringCylinder z s) ∧
      volume (euclideanCoveringCylinder z s) < ∞ := by
  have hvol := (coordMP d).measure_preimage
    (coveringCylinder_measurable s hs (coord d z)).nullMeasurableSet
  simpa [euclideanCoveringCylinder, dite_eq_left hs] using
    (coveringCylinder_volumeFacts s hs (coord d z)).imp
      (fun h => by rw [hvol]; exact h)
      (fun h => by rw [hvol]; exact h)

private theorem euclideanCoveringCylinder_integral_eq {d : ℕ}
    (g : Euc d → ℝ) (z : Euc d) (s : ℝ) (hs : 0 < s) :
    (∫ x in euclideanCoveringCylinder z s, |g x| ∂volume) =
      ∫ y in GKEK.Internal.Regularity.coveringCylinder s hs (coord d z),
        |g ((coord d).symm y)| ∂volume := by
  simp only [euclideanCoveringCylinder, dite_eq_left hs]
  simpa using (coordMP d).setIntegral_preimage_emb (coord d).measurableEmbedding
    (fun y => |g ((coord d).symm y)|)
    (GKEK.Internal.Regularity.coveringCylinder s hs (coord d z))

private theorem euclideanCoveringCylinder_average_eq {d : ℕ}
    (g : Euc d → ℝ) (z : Euc d) (s : ℝ) (hs : 0 < s) :
    (∫ x in euclideanCoveringCylinder z s, |g x| ∂volume) /
        (volume (euclideanCoveringCylinder z s)).toReal =
      (∫ y in GKEK.Internal.Regularity.coveringCylinder s hs (coord d z),
        |g ((coord d).symm y)| ∂volume) /
        (volume (GKEK.Internal.Regularity.coveringCylinder s hs (coord d z))).toReal := by
  rw [euclideanCoveringCylinder_integral_eq g z s hs]
  have hvol := (coordMP d).measure_preimage
    (coveringCylinder_measurable s hs (coord d z)).nullMeasurableSet
  rw [euclideanCoveringCylinder, dite_eq_left hs, hvol]

private theorem euclideanCoveringCylinder_shrinks {d : ℕ} (z : Euc d)
    (V : Set (Euc d)) (hV : IsOpen V) (hz : z ∈ V) :
    ∃ δ > 0, ∀ s (_hs : 0 < s), s < δ → euclideanCoveringCylinder z s ⊆ V := by
  let W : Set (ℝ × GKEK.Phase d) := {y | (coordCL d).symm y ∈ V}
  have hWopen : IsOpen W := hV.preimage (coordCL d).symm.continuous
  have hcenter : coord d z ∈ W := by
    change (coordCL d).symm (coord d z) ∈ V
    rw [coord_eq_coordCL]
    simpa using hz
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hWopen.mem_nhds hcenter)
  obtain ⟨δ, hδ, hshrink⟩ := coveringCylinder_shrinks (coord d z) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s _hs hsδ y hy
  have hy' : coord d y ∈
      GKEK.Internal.Regularity.coveringCylinder s _hs (coord d z) := by
    simpa [euclideanCoveringCylinder, _hs] using hy
  have hball' := hshrink s _hs hsδ hy'
  have hW : coord d y ∈ W := hball hball'
  change (coordCL d).symm (coord d y) ∈ V at hW
  have hEq : (coordCL d).symm (coord d y) = y := by
    rw [coord_eq_coordCL]
    exact (coordCL d).left_inv y
  simpa [hEq] using hW

private theorem euclideanCoveringCylinder_weakType {d : ℕ} :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Euc d → ℝ, Integrable g volume →
      ∀ B : Set (Euc d), Bornology.IsBounded B → ∀ lam : ℝ, 0 < lam →
        volume.toOuterMeasure {z | z ∈ B ∧ ∃ s ∈ Ioc (0 : ℝ) 1,
          (∫ x in euclideanCoveringCylinder z s, |g x| ∂volume) /
            (volume (euclideanCoveringCylinder z s)).toReal > lam} ≤
          ENNReal.ofReal (C * (∫ x, |g x| ∂volume) / lam) := by
  refine ⟨(5 : ℝ) ^ (4 * d + 2), by positivity, ?_⟩
  intro g hg B hB lam hlam
  let gProd : ℝ × GKEK.Phase d → ℝ := fun y => g ((coord d).symm y)
  have hgProd : Integrable gProd volume := by
    exact ((coordMP d).symm.integrable_comp hg.aestronglyMeasurable).mpr hg
  have hgProdAbs : Integrable (fun y => |gProd y|) volume := by
    simpa [gProd, Real.norm_eq_abs] using hgProd.norm
  have hL1 : (∫ y, |gProd y| ∂volume) = ∫ x, |g x| ∂volume := by
    simpa [gProd] using
      (coordMP d).symm.integral_comp (coord d).symm.measurableEmbedding
        (fun x => |g x|)
  obtain ⟨R, hBR⟩ := (Metric.isBounded_iff_subset_ball (0 : Euc d)).mp hB
  have hballSubset : B ⊆ Metric.closedBall (0 : Euc d) R :=
    hBR.trans Metric.ball_subset_closedBall
  have himageCompact : IsCompact
      ((coordCL d) '' Metric.closedBall (0 : Euc d) R) :=
    (isCompact_closedBall (x := (0 : Euc d)) (r := R)).image (coordCL d).continuous
  have hBProd : Bornology.IsBounded ((coord d) '' B) := by
    apply himageCompact.isBounded.subset
    rintro y ⟨z, hzB, rfl⟩
    exact ⟨z, hballSubset hzB, coord_eq_coordCL d z⟩
  let productBad : Set (ℝ × GKEK.Phase d) := {y |
    y ∈ (coord d) '' B ∧ ∃ s : ℝ, ∃ hs : 0 < s, s ≤ 1 ∧
      lam < (∫ x in GKEK.Internal.Regularity.coveringCylinder s hs y,
        |gProd x| ∂volume) /
        (volume (GKEK.Internal.Regularity.coveringCylinder s hs y)).toReal}
  have hweak := kineticWeakMaximalEstimate gProd hgProdAbs
    ((coord d) '' B) hBProd lam hlam
  have hProductBound : volume.toOuterMeasure productBad ≤
      ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2) *
        (∫ x, |g x| ∂volume) / lam) := by
    simpa [productBad, hL1] using hweak
  let euclideanBad : Set (Euc d) := {z |
    z ∈ B ∧ ∃ s ∈ Ioc (0 : ℝ) 1,
      (∫ x in euclideanCoveringCylinder z s, |g x| ∂volume) /
        (volume (euclideanCoveringCylinder z s)).toReal > lam}
  have hBadPreimage : euclideanBad = (coord d) ⁻¹' productBad := by
    ext z
    constructor
    · rintro ⟨hzB, s, hs, havg⟩
      refine ⟨⟨z, hzB, rfl⟩, s, (Set.mem_Ioc.mp hs).1, (Set.mem_Ioc.mp hs).2, ?_⟩
      rw [euclideanCoveringCylinder_average_eq g z s (Set.mem_Ioc.mp hs).1] at havg
      exact havg
    · rintro ⟨⟨z', hz'B, hzz'⟩, s, hs, hsle, havg⟩
      have hEq : z' = z := (coord d).injective hzz'
      subst z'
      refine ⟨hz'B, s, ⟨hs, hsle⟩, ?_⟩
      rw [euclideanCoveringCylinder_average_eq g z s hs]
      exact havg
  calc
    volume.toOuterMeasure euclideanBad ≤
        volume.toOuterMeasure ((coord d) ⁻¹' productBad) :=
      (volume.toOuterMeasure).mono (by rw [hBadPreimage])
    _ = volume.toOuterMeasure productBad := coord_outerMeasure_preimage d productBad
    _ ≤ ENNReal.ofReal ((5 : ℝ) ^ (4 * d + 2) *
        (∫ x, |g x| ∂volume) / lam) := hProductBound

/-- The kinetic Lebesgue density theorem. Almost every point of a measurable set has kinetic
covering-cylinder density one. -/
theorem kineticCylinderLebesgueDensity {d : ℕ}
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E) :
    ∀ᵐ z ∂volume.restrict E,
      Filter.Tendsto
        (fun s : ℝ => if hs : 0 < s then
          (volume (E ∩ GKEK.Internal.Regularity.coveringCylinder s hs z)).toReal /
            (volume (GKEK.Internal.Regularity.coveringCylinder s hs z)).toReal
          else 0)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  classical
  let A : Set (Euc d) := (coord d) ⁻¹' E
  let h : Euc d → ℝ := A.indicator (fun _ => (1 : ℝ))
  let u : ℝ × GKEK.Phase d → ℝ := E.indicator (fun _ => (1 : ℝ))
  let Cyl : Euc d → ℝ → Set (Euc d) := fun z s => euclideanCoveringCylinder z s
  have hA : MeasurableSet A := hE.preimage (coord d).measurable
  have hCmeas : ∀ z s, 0 < s → MeasurableSet (Cyl z s) := by
    intro z s hs
    exact euclideanCoveringCylinder_measurable z s hs
  have hCvol : ∀ z s, 0 < s →
      0 < volume (Cyl z s) ∧ volume (Cyl z s) < ∞ := by
    intro z s hs
    exact euclideanCoveringCylinder_volumeFacts z s hs
  have hCshrink : ∀ z (V : Set (Euc d)), IsOpen V → z ∈ V →
      ∃ δ > 0, ∀ s, 0 < s → s < δ → Cyl z s ⊆ V := by
    intro z V hV hz
    exact euclideanCoveringCylinder_shrinks z V hV hz
  have hLoc : ∀ K : Set (Euc d), IsCompact K →
      MemLp h 1 (volume.restrict K) := by
    intro K hK
    have hKfin : (volume.restrict K) Set.univ < ∞ := by
      simpa using hK.measure_lt_top
    have hAfinite : (volume.restrict K) A ≠ ∞ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ A)) hKfin)
    exact memLp_indicator_const 1 hA.nullMeasurableSet 1 (Or.inr hAfinite)
  have hmax : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Euc d → ℝ, Integrable g volume →
      ∀ B : Set (Euc d), Bornology.IsBounded B → ∀ lam : ℝ, 0 < lam →
        (volume.toOuterMeasure {z | z ∈ B ∧ ∃ s ∈ Ioc (0 : ℝ) 1,
          (∫ x in Cyl z s, |g x| ∂volume) / (volume (Cyl z s)).toReal > lam}) ≤
          ENNReal.ofReal (C * (∫ x, |g x| ∂volume) / lam) := by
    obtain ⟨C, hC, hbound⟩ := euclideanCoveringCylinder_weakType (d := d)
    refine ⟨C, hC, ?_⟩
    simpa [Cyl] using hbound
  have hdiff := GKEK.Internal.Std.maximalDensityArgument
    (n := Module.finrank ℝ (Aux d)) Cyl hCmeas hCvol hCshrink hmax h hLoc
  have hdiffProd : ∀ᵐ z ∂(volume : Measure (ℝ × GKEK.Phase d)),
      Filter.Tendsto
        (fun s : ℝ =>
          (∫ x in euclideanCoveringCylinder ((coord d).symm z) s,
            |h x - h ((coord d).symm z)| ∂volume) /
              (volume (euclideanCoveringCylinder ((coord d).symm z) s)).toReal)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (coordMP d).symm.quasiMeasurePreserving.ae hdiff
  have hdiffE : ∀ᵐ z ∂(volume.restrict E),
      Filter.Tendsto
        (fun s : ℝ =>
          (∫ x in euclideanCoveringCylinder ((coord d).symm z) s,
            |h x - h ((coord d).symm z)| ∂volume) /
              (volume (euclideanCoveringCylinder ((coord d).symm z) s)).toReal)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    ae_restrict_of_ae hdiffProd
  filter_upwards [hdiffE, ae_restrict_mem hE] with z hdz hzE
  have hcoord (y : ℝ × GKEK.Phase d) : h ((coord d).symm y) = u y := by
    have hc : coord d ((coord d).symm y) = y := (coord d).apply_symm_apply y
    simp [h, u, A, Set.indicator_apply, Set.mem_preimage, hc]
  let eAvg : ℝ → ℝ := fun s =>
    (∫ x in euclideanCoveringCylinder ((coord d).symm z) s,
      |h x - h ((coord d).symm z)| ∂volume) /
        (volume (euclideanCoveringCylinder ((coord d).symm z) s)).toReal
  let pAvg : ℝ → ℝ := fun s => if hs : 0 < s then
    (∫ y in GKEK.Internal.Regularity.coveringCylinder s hs z,
      |u y - u z| ∂volume) /
        (volume (GKEK.Internal.Regularity.coveringCylinder s hs z)).toReal
    else 0
  have hAvgEq (s : ℝ) (hs : 0 < s) : eAvg s = pAvg s := by
    simp only [eAvg, pAvg, dite_eq_left hs]
    rw [euclideanCoveringCylinder_average_eq
      (fun x => h x - h ((coord d).symm z)) ((coord d).symm z) s hs]
    simp [hcoord]
  have hAvg : Filter.Tendsto eAvg (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [eAvg] using hdz
  have hAvgProd : Filter.Tendsto pAvg (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    Filter.Tendsto.congr' (by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hAvgEq s hs) hAvg
  have hTargetEq (s : ℝ) (hs : 0 < s) :
      (volume (E ∩ GKEK.Internal.Regularity.coveringCylinder s hs z)).toReal /
          (volume (GKEK.Internal.Regularity.coveringCylinder s hs z)).toReal =
        1 - pAvg s := by
    let C := GKEK.Internal.Regularity.coveringCylinder s hs z
    have hvol := coveringCylinder_volumeFacts s hs z
    have hfiniteCE : volume (C ∩ E) < ∞ :=
      lt_of_le_of_lt (measure_mono (Set.inter_subset_left)) hvol.2
    have hfiniteCD : volume (C \ E) < ∞ :=
      lt_of_le_of_lt (measure_mono (Set.sdiff_subset)) hvol.2
    have hpart := measure_inter_add_sdiff (μ := volume) C hE
    have hpartReal : (volume (C ∩ E)).toReal + (volume (C \ E)).toReal =
        (volume C).toReal := by
      have h := congrArg ENNReal.toReal hpart
      rw [ENNReal.toReal_add (ne_of_lt hfiniteCE) (ne_of_lt hfiniteCD)] at h
      exact h
    have hden : 0 < (volume C).toReal :=
      ENNReal.toReal_pos (ne_of_gt hvol.1) (ne_of_lt hvol.2)
    have hcompInt :
        (∫ y in C, |u y - u z| ∂volume) = (volume (C \ E)).toReal := by
      have hintegrand : ∀ y, |u y - u z| = Eᶜ.indicator (fun _ => (1 : ℝ)) y := by
        intro y
        by_cases hy : y ∈ E <;> simp [u, hzE, hy]
      rw [show (fun y => |u y - u z|) = Eᶜ.indicator (fun _ => (1 : ℝ)) from
        funext hintegrand]
      rw [setIntegral_indicator hE.compl, setIntegral_const]
      have hset : C ∩ Eᶜ = C \ E := by
        ext y
        simp
      rw [hset]
      simp [Measure.real, smul_eq_mul]
    have hcompRatio :
        (volume (C \ E)).toReal / (volume C).toReal +
          (volume (C ∩ E)).toReal / (volume C).toReal = 1 := by
      calc
        _ = ((volume (C \ E)).toReal + (volume (C ∩ E)).toReal) /
            (volume C).toReal := (add_div _ _ _).symm
        _ = ((volume (C ∩ E)).toReal + (volume (C \ E)).toReal) /
            (volume C).toReal := by rw [add_comm]
        _ = (volume C).toReal / (volume C).toReal := by rw [hpartReal]
        _ = 1 := div_self hden.ne'
    have hpAvg : pAvg s = (volume (C \ E)).toReal / (volume C).toReal := by
      calc
        pAvg s = (∫ y in C, |u y - u z| ∂volume) / (volume C).toReal := by
          simp [pAvg, C, hs]
        _ = _ := by rw [hcompInt]
    have hCE : E ∩ C = C ∩ E := Set.inter_comm E C
    rw [hCE, hpAvg]
    linarith [hcompRatio]
  have hOne : Filter.Tendsto (fun s => 1 - pAvg s)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using tendsto_const_nhds.sub hAvgProd
  apply Filter.Tendsto.congr' ?_ hOne
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hspos : 0 < s := hs
  simpa only [dite_eq_left hspos] using (hTargetEq s hspos).symm

end GKEK.Internal.Regularity
