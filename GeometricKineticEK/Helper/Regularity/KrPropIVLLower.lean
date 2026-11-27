/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropIVLRemoveSource

/-! # Lower averages in the intermediate value lemma

The lower step in the proof of the kinetic intermediate value lemma. -/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem ivlLowerCylinderMeasurable {d : ℕ} (r t₀ : ℝ) (hr : 0 < r) :
    MeasurableSet
      (GKEK.kineticCylinder (d := d) r hr (t₀, GKEK.Phase.mk 0 0)) := by
  simp only [GKEK.kineticCylinder, Set.ofPred_and, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
    sub_zero, smul_zero]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop) measurable_const).inter
        (measurableSet_lt (by fun_prop) measurable_const)))

private theorem ivlLowerPhaseNormCoord {d : ℕ} (x : GKEK.Phase d) :
    ‖x‖ ≤ ‖x.q‖ + ‖x.p‖ := by
  have hsq : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
  nlinarith [sq_nonneg (‖x.q‖ + ‖x.p‖ - ‖x‖),
    mul_nonneg (norm_nonneg x.q) (norm_nonneg x.p), norm_nonneg x,
    norm_nonneg x.q, norm_nonneg x.p]

private theorem ivlLowerCylinderSubsetClosedBall {d : ℕ} (r t₀ : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1 / 20) (ht₀ : |t₀| ≤ 2 * r ^ 2) :
    GKEK.kineticCylinder (d := d) r hr (t₀, GKEK.Phase.mk 0 0) ⊆
      Metric.closedBall (0 : ℝ × GKEK.Phase d) 3 := by
  intro z hz
  have hz' : t₀ - r ^ 2 < z.1 ∧ z.1 ≤ t₀ ∧
      ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, sub_zero,
      smul_zero, add_zero] using hz
  rcases hz' with ⟨ht, ht', hq, hp⟩
  have htime : |z.1 - t₀| ≤ r ^ 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hztime : |z.1| ≤ 3 * r ^ 2 := by
    have htriangle : |(z.1 - t₀) + t₀| ≤ |z.1 - t₀| + |t₀| := by
      calc
        |(z.1 - t₀) + t₀| = ‖(z.1 - t₀) + t₀‖ := by rw [Real.norm_eq_abs]
        _ ≤ ‖z.1 - t₀‖ + ‖t₀‖ := norm_add_le _ _
        _ = |z.1 - t₀| + |t₀| := by rw [Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      |z.1| = |(z.1 - t₀) + t₀| := by congr 1; ring
      _ ≤ |z.1 - t₀| + |t₀| := htriangle
      _ ≤ r ^ 2 + 2 * r ^ 2 := add_le_add htime ht₀
      _ = 3 * r ^ 2 := by ring
  have hrle1 : r ≤ 1 := by linarith
  have hr3le : r ^ 3 ≤ r := by
    have h₁ : 0 ≤ r * (1 - r) := mul_nonneg hr.le (by linarith)
    have h₂ : 0 ≤ r ^ 2 * (1 - r) := mul_nonneg (sq_nonneg r) (by linarith)
    nlinarith
  have hphase : ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := ivlLowerPhaseNormCoord z.2
  have hzphase : ‖z.2‖ ≤ 2 * r := by nlinarith
  have htime3 : |z.1| ≤ 3 := by nlinarith [sq_nonneg r]
  have hphase3 : ‖z.2‖ ≤ 3 := by nlinarith
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  exact max_le htime3 hphase3

private theorem ivlLowerPastBallSubset {d : ℕ} (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1 / 20) :
    Metric.ball (-5 / 2 * r ^ 2, GKEK.Phase.mk 0 0) (r ^ 3 / 4) ⊆
      GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hball : max |z.1 - (-5 / 2 * r ^ 2)| ‖z.2‖ < r ^ 3 / 4 := by
    have hzero : GKEK.Phase.mk 0 0 = (0 : GKEK.Phase d) := by
      apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk]
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs,
      hzero] using hz
  have hrle1 : r ≤ 1 := by linarith
  have hr3le2 : r ^ 3 ≤ r ^ 2 := by
    have h := mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ 1 - r)
    nlinarith
  have hδtime : r ^ 3 / 4 ≤ r ^ 2 / 4 := by nlinarith
  have hδmom : r ^ 3 / 4 ≤ r := by nlinarith [hr3le2]
  have ht : |z.1 + 5 / 2 * r ^ 2| < r ^ 2 / 4 := by
    have := (le_max_left _ _).trans_lt hball
    have habs : |z.1 + 5 / 2 * r ^ 2| < r ^ 3 / 4 := by
      have heq : z.1 - (-5 / 2 * r ^ 2) = z.1 + 5 / 2 * r ^ 2 := by ring
      rw [heq] at this
      exact this
    exact lt_of_lt_of_le habs hδtime
  have hphase : ‖z.2‖ < r ^ 3 / 4 := (le_max_right _ _).trans_lt hball
  have hq : ‖z.2.q‖ < r ^ 3 := by
    have hcoord : ‖z.2.q‖ ≤ ‖z.2‖ := by
      have hsq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      by_contra hnot
      have hlt : ‖z.2‖ < ‖z.2.q‖ := lt_of_not_ge hnot
      have hsum : 0 < ‖z.2.q‖ + ‖z.2‖ := by linarith [norm_nonneg z.2]
      have hprod : 0 < (‖z.2.q‖ - ‖z.2‖) * (‖z.2.q‖ + ‖z.2‖) :=
        mul_pos (sub_pos.mpr hlt) hsum
      nlinarith [hsq, hprod]
    exact lt_of_le_of_lt hcoord (by nlinarith [hphase, hr])
  have hp : ‖z.2.p‖ < r := by
    have hcoord : ‖z.2.p‖ ≤ ‖z.2‖ := by
      have hsq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      by_contra hnot
      have hlt : ‖z.2‖ < ‖z.2.p‖ := lt_of_not_ge hnot
      have hsum : 0 < ‖z.2.p‖ + ‖z.2‖ := by linarith [norm_nonneg z.2]
      have hprod : 0 < (‖z.2.p‖ - ‖z.2‖) * (‖z.2.p‖ + ‖z.2‖) :=
        mul_pos (sub_pos.mpr hlt) hsum
      nlinarith [hsq, hprod]
    exact lt_of_le_of_lt hcoord (by nlinarith [hphase, hr, hrle1])
  simp only [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
    sub_zero, smul_zero]
  rcases abs_lt.mp ht with ⟨htlo, hthi⟩
  refine ⟨?_, ?_, hq, hp⟩ <;> nlinarith [htlo, hthi, hr]

private theorem ivlLowerCurrentBallSubset {d : ℕ} (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1 / 20) :
    Metric.ball (-r ^ 2 / 2, GKEK.Phase.mk 0 0) (r ^ 3 / 4) ⊆
      GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hball : max |z.1 - (-r ^ 2 / 2)| ‖z.2‖ < r ^ 3 / 4 := by
    have hzero : GKEK.Phase.mk 0 0 = (0 : GKEK.Phase d) := by
      apply WithLp.ofLp_injective 2
      simp [GKEK.Phase.mk]
    simpa [Metric.mem_ball, dist_eq_norm, Prod.norm_def, Real.norm_eq_abs,
      hzero] using hz
  have hrle1 : r ≤ 1 := by linarith
  have hr3le2 : r ^ 3 ≤ r ^ 2 := by
    have h := mul_nonneg (sq_nonneg r) (by linarith : 0 ≤ 1 - r)
    nlinarith
  have hδtime : r ^ 3 / 4 ≤ r ^ 2 / 4 := by nlinarith
  have hδmom : r ^ 3 / 4 ≤ r := by nlinarith [hr3le2]
  have ht : |z.1 + r ^ 2 / 2| < r ^ 2 / 4 := by
    have habs : |z.1 - (-r ^ 2 / 2)| < r ^ 3 / 4 :=
      (le_max_left _ _).trans_lt hball
    have heq : z.1 - (-r ^ 2 / 2) = z.1 + r ^ 2 / 2 := by ring
    rw [heq] at habs
    exact lt_of_lt_of_le habs hδtime
  have hphase : ‖z.2‖ < r ^ 3 / 4 := (le_max_right _ _).trans_lt hball
  have hq : ‖z.2.q‖ < r ^ 3 := by
    have hcoord : ‖z.2.q‖ ≤ ‖z.2‖ := by
      have hsq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      by_contra hnot
      have hlt : ‖z.2‖ < ‖z.2.q‖ := lt_of_not_ge hnot
      have hsum : 0 < ‖z.2.q‖ + ‖z.2‖ := by linarith [norm_nonneg z.2]
      have hprod : 0 < (‖z.2.q‖ - ‖z.2‖) * (‖z.2.q‖ + ‖z.2‖) :=
        mul_pos (sub_pos.mpr hlt) hsum
      nlinarith [hsq, hprod]
    exact lt_of_le_of_lt hcoord (by nlinarith [hphase, hr])
  have hp : ‖z.2.p‖ < r := by
    have hcoord : ‖z.2.p‖ ≤ ‖z.2‖ := by
      have hsq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
        simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
      by_contra hnot
      have hlt : ‖z.2‖ < ‖z.2.p‖ := lt_of_not_ge hnot
      have hsum : 0 < ‖z.2.p‖ + ‖z.2‖ := by linarith [norm_nonneg z.2]
      have hprod : 0 < (‖z.2.p‖ - ‖z.2‖) * (‖z.2.p‖ + ‖z.2‖) :=
        mul_pos (sub_pos.mpr hlt) hsum
      nlinarith [hsq, hprod]
    exact lt_of_le_of_lt hcoord (by nlinarith [hphase, hr, hrle1])
  simp only [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
    sub_zero, smul_zero]
  rcases abs_lt.mp ht with ⟨htlo, hthi⟩
  refine ⟨?_, ?_, hq, hp⟩ <;> nlinarith [htlo, hthi, hr]

private theorem ivlLowerPastVolumeBounds {d : ℕ} (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1 / 20) :
    0 < volume (GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ∧
      volume (GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0)) < ⊤ := by
  let Q := GKEK.kineticCylinder (d := d) r hr
    (-2 * r ^ 2, GKEK.Phase.mk 0 0)
  have hQsub : Q ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 3 := by
    apply ivlLowerCylinderSubsetClosedBall r (-2 * r ^ 2) hr hr1
    rw [abs_of_nonpos (by nlinarith [sq_nonneg r] : -2 * r ^ 2 ≤ 0)]
    nlinarith
  have hfinite : volume Q < ⊤ :=
    (measure_mono hQsub).trans_lt (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 3).measure_lt_top
  have hδ : 0 < r ^ 3 / 4 := by positivity
  let center : ℝ × GKEK.Phase d := (-5 / 2 * r ^ 2, GKEK.Phase.mk 0 0)
  have hopen : IsOpen (Metric.ball center (r ^ 3 / 4)) := Metric.isOpen_ball
  have hposBall : 0 < volume (Metric.ball center (r ^ 3 / 4)) :=
    hopen.measure_pos volume ⟨center, Metric.mem_ball_self hδ⟩
  have hpos : 0 < volume Q :=
    hposBall.trans_le (measure_mono (ivlLowerPastBallSubset r hr hr1))
  exact ⟨by simpa [Q] using hpos, by simpa [Q] using hfinite⟩

private theorem ivlLowerCurrentVolumeBounds {d : ℕ} (r : ℝ) (hr : 0 < r)
    (hr1 : r ≤ 1 / 20) :
    0 < volume (GKEK.kineticCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0)) ∧
      volume (GKEK.kineticCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0)) < ⊤ := by
  let Q := GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0)
  have hQsub : Q ⊆ Metric.closedBall (0 : ℝ × GKEK.Phase d) 3 := by
    apply ivlLowerCylinderSubsetClosedBall r 0 hr hr1
    simp only [abs_zero]
    positivity
  have hfinite : volume Q < ⊤ :=
    (measure_mono hQsub).trans_lt (isCompact_closedBall (0 : ℝ × GKEK.Phase d) 3).measure_lt_top
  have hδ : 0 < r ^ 3 / 4 := by positivity
  let center : ℝ × GKEK.Phase d := (-r ^ 2 / 2, GKEK.Phase.mk 0 0)
  have hopen : IsOpen (Metric.ball center (r ^ 3 / 4)) := Metric.isOpen_ball
  have hposBall : 0 < volume (Metric.ball center (r ^ 3 / 4)) :=
    hopen.measure_pos volume ⟨center, Metric.mem_ball_self hδ⟩
  have hpos : 0 < volume Q :=
    hposBall.trans_le (measure_mono (ivlLowerCurrentBallSubset r hr hr1))
  exact ⟨by simpa [Q] using hpos, by simpa [Q] using hfinite⟩

private theorem ivlLowerPastSubsetHalf {d : ℕ} {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1 / 20) :
    GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -2 * r ^ 2 - r ^ 2 < z.1 ∧ z.1 ≤ -2 * r ^ 2 ∧
      ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, sub_zero,
      smul_zero, add_zero] using hz
  rcases hz' with ⟨ht, ht', hq, hp⟩
  have hr2 : r ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := by gcongr
  simp only [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
    sub_zero, smul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · exact lt_of_lt_of_le hq (by norm_num; linarith)
  · exact lt_of_lt_of_le hp (by norm_num; linarith)

private theorem ivlLowerCurrentSubsetHalf {d : ℕ} {r : ℝ} (hr : 0 < r)
    (hr1 : r ≤ 1 / 20) :
    GKEK.kineticCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
      ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, sub_zero,
      smul_zero, add_zero] using hz
  rcases hz' with ⟨ht, ht', hq, hp⟩
  have hr2 : r ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by gcongr
  have hr3 : r ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := by gcongr
  simp only [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd,
    sub_zero, smul_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · exact ht'
  · exact lt_of_lt_of_le hq (by norm_num; linarith)
  · exact lt_of_lt_of_le hp (by norm_num; linarith)

private theorem ivlLowerHalfSubsetOne {d : ℕ} :
    GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder (d := d) 1 (by norm_num)
        (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  have hz' : -(1 / 2 : ℝ) ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
      ‖z.2.q‖ < (1 / 2 : ℝ) ^ 3 ∧ ‖z.2.p‖ < 1 / 2 := by
    simpa [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, sub_zero,
      smul_zero] using hz
  rcases hz' with ⟨ht, ht', hq, hp⟩
  simp only [GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
    GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, zero_sub,
    sub_zero, smul_zero]
  refine ⟨?_, ht', ?_, ?_⟩
  · nlinarith [ht]
  · have hq' : ‖z.2.q‖ < (1 : ℝ) ^ 3 := by
      exact lt_trans hq (by norm_num)
    simpa [GKEK.Phase.q] using hq'
  · have hp' : ‖z.2.p‖ < (1 : ℝ) := by
      exact lt_trans hp (by norm_num)
    simpa [GKEK.Phase.p] using hp'

/-- **The lower step in the proof of the kinetic intermediate value lemma**. The lower and upper
density assumptions bound the past mean and the later positive deviation. -/
theorem intermediateValueLowerAverages {d : ℕ} (δ₁ δ₂ r θ s₀ : ℝ)
    (hδ₁ : 0 < δ₁) (_hδ₁1 : δ₁ < 1) (hδ₂ : 0 < δ₂) (_hδ₂1 : δ₂ < 1)
    (hr : 0 < r) (hr1 : r ≤ 1 / 20) (_hθ : 0 ≤ θ) (hs₀ : 0 ≤ s₀)
    (hsource : 25 * r ^ 2 * s₀ ≤ δ₁ / 2)
    (f : ℝ × GKEK.Phase d → ℝ)
    (hH : GKEK.IsKineticCylinderH 1 (by norm_num) (0, GKEK.Phase.mk 0 0) f)
    (hfUpper : ∀ᵐ z ∂volume.restrict
      (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
        (0, GKEK.Phase.mk 0 0)), f z ≤ 1)
    (hdensity₁ : ENNReal.ofReal δ₁ * volume
      (GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0)) ≤ volume
      ({z | f z ≤ 0} ∩ GKEK.kineticCylinder (d := d) r hr
        (-2 * r ^ 2, GKEK.Phase.mk 0 0)))
    (hdensity₂ : ENNReal.ofReal δ₂ * volume
      (GKEK.kineticCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0)) ≤ volume
      ({z | 1 - θ ≤ f z} ∩ GKEK.kineticCylinder (d := d) r hr
        (0, GKEK.Phase.mk 0 0))) :
    let Qpast : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)
    let Qr : Set (ℝ × GKEK.Phase d) :=
      GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
    let gPos : ℝ × GKEK.Phase d → ℝ :=
      fun z => max (f z - (z.1 + 25 * r ^ 2) * s₀) 0
    let pastAverage : ℝ := (∫ z in Qpast, gPos z ∂volume) / (volume Qpast).toReal
    pastAverage ≤ 1 - δ₁ ∧
      (∫ z in Qr, max (gPos z - pastAverage) 0 ∂volume) / (volume Qr).toReal ≥
        δ₂ * max (δ₁ / 2 - θ) 0 := by
  classical
  let Q₁ : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Qhalf : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder (1 / 2) (by norm_num) (0, GKEK.Phase.mk 0 0)
  let Qpast : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (-2 * r ^ 2, GKEK.Phase.mk 0 0)
  let Qr : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
  let gPos : ℝ × GKEK.Phase d → ℝ :=
    fun z => max (f z - (z.1 + 25 * r ^ 2) * s₀) 0
  let pastAverage : ℝ := (∫ z in Qpast, gPos z ∂volume) / (volume Qpast).toReal
  change pastAverage ≤ 1 - δ₁ ∧
    (∫ z in Qr, max (gPos z - pastAverage) 0 ∂volume) / (volume Qr).toReal ≥
      δ₂ * max (δ₁ / 2 - θ) 0
  have hQpastHalf : Qpast ⊆ Qhalf := ivlLowerPastSubsetHalf hr hr1
  have hQrHalf : Qr ⊆ Qhalf := ivlLowerCurrentSubsetHalf hr hr1
  have hHalfOne : Qhalf ⊆ Q₁ := ivlLowerHalfSubsetOne
  have hQpastOne : Qpast ⊆ Q₁ := hQpastHalf.trans hHalfOne
  have hQrOne : Qr ⊆ Q₁ := hQrHalf.trans hHalfOne
  have hQpastMeas : MeasurableSet Qpast :=
    ivlLowerCylinderMeasurable r (-2 * r ^ 2) hr
  have hQrMeas : MeasurableSet Qr := ivlLowerCylinderMeasurable r 0 hr
  have hQoneMeas : MeasurableSet Q₁ := ivlLowerCylinderMeasurable 1 0 (by norm_num)
  have ⟨hQpastPos, hQpastFin⟩ := ivlLowerPastVolumeBounds (d := d) r hr hr1
  have ⟨hQrPos, hQrFin⟩ := ivlLowerCurrentVolumeBounds (d := d) r hr hr1
  have hQpastRealPos : 0 < (volume Qpast).toReal :=
    ENNReal.toReal_pos hQpastPos.ne' hQpastFin.ne
  have hQrRealPos : 0 < (volume Qr).toReal :=
    ENNReal.toReal_pos hQrPos.ne' hQrFin.ne
  rcases hH with ⟨_, hfMem, _, _⟩
  have hfAEM₁ : AEStronglyMeasurable f (volume.restrict Q₁) := by
    exact hfMem.aestronglyMeasurable
  have hfAEMPast : AEStronglyMeasurable f (volume.restrict Qpast) :=
    hfAEM₁.mono_measure (Measure.restrict_mono_set volume hQpastOne)
  have hfAEMQr : AEStronglyMeasurable f (volume.restrict Qr) :=
    hfAEM₁.mono_measure (Measure.restrict_mono_set volume hQrOne)
  have hfIndicator : AEStronglyMeasurable (Q₁.indicator f) volume :=
    (aestronglyMeasurable_indicator_iff hQoneMeas).2 hfAEM₁
  have hfIndicatorAEM : AEMeasurable (Q₁.indicator f) volume :=
    hfIndicator.aemeasurable
  have hpreLow : NullMeasurableSet
      {z | Q₁.indicator f z ≤ 0} volume := by
    change NullMeasurableSet ((Q₁.indicator f) ⁻¹' Set.Iic (0 : ℝ)) volume
    exact hfIndicatorAEM.nullMeasurableSet_preimage measurableSet_Iic
  have hpreHigh : NullMeasurableSet
      {z | 1 - θ ≤ Q₁.indicator f z} volume := by
    change NullMeasurableSet ((Q₁.indicator f) ⁻¹' Set.Ici (1 - θ)) volume
    exact hfIndicatorAEM.nullMeasurableSet_preimage measurableSet_Ici
  let E₁ : Set (ℝ × GKEK.Phase d) := Qpast ∩ {z | Q₁.indicator f z ≤ 0}
  let E₂ : Set (ℝ × GKEK.Phase d) := Qr ∩ {z | 1 - θ ≤ Q₁.indicator f z}
  have hE₁Null : NullMeasurableSet E₁ volume :=
    hQpastMeas.nullMeasurableSet.inter hpreLow
  have hE₂Null : NullMeasurableSet E₂ volume :=
    hQrMeas.nullMeasurableSet.inter hpreHigh
  have hE₁Eq : E₁ = ({z | f z ≤ 0} ∩ Qpast) := by
    ext z
    constructor
    · rintro ⟨hz, hzf⟩
      refine ⟨?_, hz⟩
      simpa [Q₁, hQpastOne hz] using hzf
    · rintro ⟨hzf, hz⟩
      refine ⟨hz, ?_⟩
      simpa [Q₁, hQpastOne hz] using hzf
  have hE₂Eq : E₂ = ({z | 1 - θ ≤ f z} ∩ Qr) := by
    ext z
    constructor
    · rintro ⟨hz, hzf⟩
      refine ⟨?_, hz⟩
      simpa [Q₁, hQrOne hz] using hzf
    · rintro ⟨hzf, hz⟩
      refine ⟨hz, ?_⟩
      simpa [Q₁, hQrOne hz] using hzf
  have hden₁ : ENNReal.ofReal δ₁ * volume Qpast ≤ volume E₁ := by
    simpa [hE₁Eq, Qpast] using hdensity₁
  have hden₂ : ENNReal.ofReal δ₂ * volume Qr ≤ volume E₂ := by
    simpa [hE₂Eq, Qr] using hdensity₂
  have hE₁Sub : E₁ ⊆ Qpast := inter_subset_left
  have hE₂Sub : E₂ ⊆ Qr := inter_subset_left
  have hE₁Fin : volume E₁ < ⊤ := (measure_mono hE₁Sub).trans_lt hQpastFin
  have hE₂Fin : volume E₂ < ⊤ := (measure_mono hE₂Sub).trans_lt hQrFin
  have hden₁Real : δ₁ * (volume Qpast).toReal ≤ (volume E₁).toReal := by
    have h := ENNReal.toReal_mono hE₁Fin.ne hden₁
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₁.le] using h
  have hden₂Real : δ₂ * (volume Qr).toReal ≤ (volume E₂).toReal := by
    have h := ENNReal.toReal_mono hE₂Fin.ne hden₂
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₂.le] using h
  have hfUpperPast : ∀ᵐ z ∂volume.restrict Qpast, f z ≤ 1 :=
    MeasureTheory.ae_mono (Measure.restrict_mono_set volume hQpastHalf) hfUpper
  have hfUpperQr : ∀ᵐ z ∂volume.restrict Qr, f z ≤ 1 :=
    MeasureTheory.ae_mono (Measure.restrict_mono_set volume hQrHalf) hfUpper
  have hPastCoords : ∀ z ∈ Qpast,
      -3 * r ^ 2 < z.1 ∧ z.1 ≤ -2 * r ^ 2 := by
    intro z hz
    have hz' : -2 * r ^ 2 - r ^ 2 < z.1 ∧ z.1 ≤ -2 * r ^ 2 ∧
        ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
      simpa [Qpast, GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, sub_zero,
        smul_zero] using hz
    rcases hz' with ⟨ht, ht', _, _⟩
    exact ⟨by nlinarith, ht'⟩
  have hQrCoords : ∀ z ∈ Qr,
      -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧ ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
    intro z hz
    simpa [Qr, GKEK.kineticCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, sub_zero,
      smul_zero] using hz
  have hGPosAEMPast : AEStronglyMeasurable gPos (volume.restrict Qpast) := by
    have hshift : AEStronglyMeasurable
        (fun z : ℝ × GKEK.Phase d => (z.1 + 25 * r ^ 2) * s₀)
        (volume.restrict Qpast) := by fun_prop
    have hraw := hfAEMPast.sub hshift
    exact (continuous_id.max continuous_const).comp_aestronglyMeasurable hraw
  have hGPosAEMQr : AEStronglyMeasurable gPos (volume.restrict Qr) := by
    have hshift : AEStronglyMeasurable
        (fun z : ℝ × GKEK.Phase d => (z.1 + 25 * r ^ 2) * s₀)
        (volume.restrict Qr) := by fun_prop
    have hraw := hfAEMQr.sub hshift
    exact (continuous_id.max continuous_const).comp_aestronglyMeasurable hraw
  have hGPosUpperPast : ∀ᵐ z ∂volume.restrict Qpast, gPos z ≤ 1 := by
    filter_upwards [hfUpperPast, ae_restrict_mem hQpastMeas] with z hzf hzQ
    have ht := hPastCoords z hzQ
    have hshift : 0 ≤ (z.1 + 25 * r ^ 2) * s₀ := by
      apply mul_nonneg _ hs₀
      nlinarith [ht.1, sq_nonneg r]
    dsimp [gPos]
    exact max_le (by linarith) (by norm_num)
  have hGPosUpperQr : ∀ᵐ z ∂volume.restrict Qr, gPos z ≤ 1 := by
    filter_upwards [hfUpperQr, ae_restrict_mem hQrMeas] with z hzf hzQ
    have ht := hQrCoords z hzQ
    have hshift : 0 ≤ (z.1 + 25 * r ^ 2) * s₀ := by
      apply mul_nonneg _ hs₀
      nlinarith [ht.1, sq_nonneg r]
    dsimp [gPos]
    exact max_le (by linarith) (by norm_num)
  have hGPosNormPast : ∀ᵐ z ∂volume.restrict Qpast, ‖gPos z‖ ≤ 1 := by
    filter_upwards [hGPosUpperPast] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hz
  have hGPosNormQr : ∀ᵐ z ∂volume.restrict Qr, ‖gPos z‖ ≤ 1 := by
    filter_upwards [hGPosUpperQr] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hz
  have hGPosIntPast : IntegrableOn gPos Qpast volume :=
    IntegrableOn.of_bound hQpastFin hGPosAEMPast 1 hGPosNormPast
  have hGPosIntQr : IntegrableOn gPos Qr volume :=
    IntegrableOn.of_bound hQrFin hGPosAEMQr 1 hGPosNormQr
  have hGPosZeroE₁ : ∫ z in Qpast ∩ E₁, gPos z ∂volume = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro z hz
    have hzf : Q₁.indicator f z ≤ 0 := hz.2.2
    have hzf' : f z ≤ 0 := by simpa [Q₁, hQpastOne hz.1] using hzf
    have ht := hPastCoords z hz.1
    have hshift : 0 ≤ (z.1 + 25 * r ^ 2) * s₀ := by
      apply mul_nonneg _ hs₀
      nlinarith [ht.1, sq_nonneg r]
    dsimp [gPos]
    exact max_eq_right (by linarith)
  have hPastSplit := integral_inter_add_sdiff₀ hE₁Null hGPosIntPast
  have hPastCompEq :
      (∫ z in Qpast, gPos z ∂volume) =
        ∫ z in Qpast \ E₁, gPos z ∂volume := by
    rw [hGPosZeroE₁] at hPastSplit
    linarith
  have hPastDiffFin : volume (Qpast \ E₁) < ⊤ :=
    (measure_mono sdiff_subset).trans_lt hQpastFin
  have hGPosIntPastDiff : IntegrableOn gPos (Qpast \ E₁) volume :=
    hGPosIntPast.mono_set sdiff_subset
  have hOneIntPastDiff : IntegrableOn (fun _ : ℝ × GKEK.Phase d => (1 : ℝ))
      (Qpast \ E₁) volume := integrableOn_const hPastDiffFin.ne
  have hGPosPastDiffLe :
      (∫ z in Qpast \ E₁, gPos z ∂volume) ≤
        ∫ z in Qpast \ E₁, (1 : ℝ) ∂volume := by
    apply integral_mono_ae hGPosIntPastDiff hOneIntPastDiff
    exact MeasureTheory.ae_mono (Measure.restrict_mono_set volume sdiff_subset)
      hGPosUpperPast
  have hOnePastDiff :
      (∫ z in Qpast \ E₁, (1 : ℝ) ∂volume) = (volume (Qpast \ E₁)).toReal := by
    simp [Measure.real_def]
  have hPastMeasureSplit :
      (volume E₁).toReal + (volume (Qpast \ E₁)).toReal = (volume Qpast).toReal := by
    have h := measureReal_inter_add_sdiff₀ hE₁Null hQpastFin.ne
    rw [inter_eq_right.mpr hE₁Sub] at h
    simpa [Measure.real_def, Qpast] using h
  have hPastDiffBound :
      (volume (Qpast \ E₁)).toReal ≤ (1 - δ₁) * (volume Qpast).toReal := by
    nlinarith [hPastMeasureSplit, hden₁Real]
  have hPastIntegralBound :
      (∫ z in Qpast, gPos z ∂volume) ≤ (1 - δ₁) * (volume Qpast).toReal := by
    rw [hPastCompEq]
    calc
      (∫ z in Qpast \ E₁, gPos z ∂volume) ≤
          ∫ z in Qpast \ E₁, (1 : ℝ) ∂volume := hGPosPastDiffLe
      _ = (volume (Qpast \ E₁)).toReal := hOnePastDiff
      _ ≤ (1 - δ₁) * (volume Qpast).toReal := hPastDiffBound
  have hPastAverage : pastAverage ≤ 1 - δ₁ := by
    dsimp [pastAverage]
    exact (div_le_iff₀ hQpastRealPos).2 hPastIntegralBound
  have hPastIntegralNonneg : 0 ≤ ∫ z in Qpast, gPos z ∂volume :=
    integral_nonneg (fun _ => le_max_right _ _)
  have hPastAverageNonneg : 0 ≤ pastAverage := by
    dsimp [pastAverage]
    exact div_nonneg hPastIntegralNonneg (le_of_lt hQpastRealPos)
  let u : ℝ × GKEK.Phase d → ℝ := fun z => max (gPos z - pastAverage) 0
  have huAEMQr : AEStronglyMeasurable u (volume.restrict Qr) := by
    have hsub : AEStronglyMeasurable (fun z => gPos z - pastAverage)
        (volume.restrict Qr) := hGPosAEMQr.sub aestronglyMeasurable_const
    simpa [u] using
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hsub
  have huNormQr : ∀ᵐ z ∂volume.restrict Qr, ‖u z‖ ≤ 1 := by
    filter_upwards [hGPosUpperQr] with z hz
    have hpos : 0 ≤ gPos z := le_max_right _ _
    have hle : gPos z - pastAverage ≤ 1 := by linarith [hPastAverageNonneg]
    have hmax : 0 ≤ max (gPos z - pastAverage) 0 ∧
        max (gPos z - pastAverage) 0 ≤ 1 := by
      exact ⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩
    change ‖max (gPos z - pastAverage) 0‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg hmax.1]
    exact hmax.2
  have huInt : IntegrableOn u Qr volume :=
    IntegrableOn.of_bound hQrFin huAEMQr 1 huNormQr
  have hE₂MeasIntegral :
      ∫ z in E₂, u z ∂volume ≥
        max (δ₁ / 2 - θ) 0 * (volume E₂).toReal := by
    let c : ℝ := max (δ₁ / 2 - θ) 0
    have hc : 0 ≤ c := by simp [c]
    have huOnE₂ : IntegrableOn u E₂ volume := huInt.mono_set hE₂Sub
    have hcInt : IntegrableOn (fun _ : ℝ × GKEK.Phase d => c) E₂ volume := by
      exact integrableOn_const hE₂Fin.ne
    have hpoint : ∀ z ∈ E₂, c ≤ u z := by
      intro z hz
      rcases hz with ⟨hzQr, hzf⟩
      have hcoords := hQrCoords z hzQr
      have hshiftNonneg : 0 ≤ (z.1 + 25 * r ^ 2) * s₀ := by
        apply mul_nonneg _ hs₀
        nlinarith [hcoords.1, sq_nonneg r]
      have hshiftUpper : (z.1 + 25 * r ^ 2) * s₀ ≤ δ₁ / 2 := by
        have ht : z.1 + 25 * r ^ 2 ≤ 25 * r ^ 2 := by linarith [hcoords.2.1]
        calc
          (z.1 + 25 * r ^ 2) * s₀ ≤ 25 * r ^ 2 * s₀ :=
            mul_le_mul_of_nonneg_right ht hs₀
          _ ≤ δ₁ / 2 := hsource
      have hfz : 1 - θ ≤ f z := by
        simpa [Q₁, hQrOne hzQr] using hzf
      have hg : δ₁ / 2 - θ ≤ gPos z - pastAverage := by
        have hraw : f z - (z.1 + 25 * r ^ 2) * s₀ ≤ gPos z := by
          dsimp [gPos]
          exact le_max_left _ _
        linarith [hPastAverage]
      dsimp [c, u]
      exact max_le_max hg le_rfl
    have hpointAE : (fun _ : ℝ × GKEK.Phase d => c) ≤ᵐ[volume.restrict E₂] u := by
      apply (ae_restrict_iff'₀ hE₂Null).2
      filter_upwards [] with z hz
      exact hpoint z hz
    have hmono := integral_mono_ae hcInt huOnE₂ hpointAE
    have hconst :
        (∫ z in E₂, (c : ℝ) ∂volume) = c * (volume E₂).toReal := by
      simp [Measure.real_def, mul_comm]
    simpa [hconst, c, mul_comm] using hmono
  have hmonoMeasure : volume.restrict E₂ ≤ volume.restrict Qr :=
    Measure.restrict_mono_set volume hE₂Sub
  have huNonneg : 0 ≤ᵐ[volume.restrict Qr] u :=
    Filter.Eventually.of_forall fun z => le_max_right _ _
  have hIntegralE₂leQ :
      ∫ z in E₂, u z ∂volume ≤ ∫ z in Qr, u z ∂volume :=
    integral_mono_measure hmonoMeasure huNonneg huInt
  have hCurrentIntegralBound :
      δ₂ * max (δ₁ / 2 - θ) 0 * (volume Qr).toReal ≤
        ∫ z in Qr, u z ∂volume := by
    calc
      δ₂ * max (δ₁ / 2 - θ) 0 * (volume Qr).toReal =
          max (δ₁ / 2 - θ) 0 * (δ₂ * (volume Qr).toReal) := by ring
      _ ≤ max (δ₁ / 2 - θ) 0 * (volume E₂).toReal :=
        mul_le_mul_of_nonneg_left hden₂Real (le_max_right _ _)
      _ ≤ ∫ z in E₂, u z ∂volume := hE₂MeasIntegral
      _ ≤ ∫ z in Qr, u z ∂volume := hIntegralE₂leQ
  refine ⟨hPastAverage, ?_⟩
  exact (le_div_iff₀ hQrRealPos).2 hCurrentIntegralBound

end GKEK.Internal.Regularity

end
