/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmCMargin
public import GeometricKineticEK.Helper.Regularity.KrLemVitali

/-! # Critical-density scales and disjoint selection -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Regularity

private theorem criticalSelection_openCylinder_isOpen {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) : IsOpen (GKEK.kineticOpenCylinder r hr z₀) := by
  have ht₁ : IsOpen {z : ℝ × GKEK.Phase d | z₀.1 - r ^ 2 < z.1} :=
    isOpen_lt continuous_const continuous_fst
  have ht₂ : IsOpen {z : ℝ × GKEK.Phase d | z.1 < z₀.1} :=
    isOpen_lt continuous_fst continuous_const
  have hqcoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.q := by
    change Continuous fun z : ℝ × GKEK.Phase d => WithLp.fst z.2
    exact (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hpcoord : Continuous fun z : ℝ × GKEK.Phase d => z.2.p := by
    change Continuous fun z : ℝ × GKEK.Phase d => WithLp.snd z.2
    exact (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd
  have hq : Continuous fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ := by
    exact continuous_norm.comp
      ((hqcoord.sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const))
  have hp : Continuous fun z : ℝ × GKEK.Phase d => ‖z.2.p - z₀.2.p‖ :=
    continuous_norm.comp (hpcoord.sub continuous_const)
  simpa only [GKEK.kineticOpenCylinder, Set.ofPred_and] using
    ht₁.inter (ht₂.inter ((isOpen_lt hq continuous_const).inter
      (isOpen_lt hp continuous_const)))

private theorem criticalSelection_unitCylinder_pos {d : ℕ} :
    0 < volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  let O := GKEK.kineticOpenCylinder (d := d) 1 (by norm_num)
    (0, GKEK.Phase.mk 0 0)
  have hOopen : IsOpen O := criticalSelection_openCylinder_isOpen 1 (by norm_num) _
  have hOsub : O ⊆ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0) := by
    intro z hz
    exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2⟩
  have hpoint : (-1 / 2, GKEK.Phase.mk 0 0) ∈ O := by
    norm_num [O, GKEK.kineticOpenCylinder, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p]
  exact lt_of_lt_of_le (hOopen.measure_pos volume ⟨_, hpoint⟩) (measure_mono hOsub)

private theorem criticalSelection_unitCylinder_bounded {d : ℕ} :
    Bornology.IsBounded (GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)]
  refine ⟨3, ?_⟩
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, sub_zero, smul_zero] at hz
  rcases hz with ⟨ht, ht0, hq, hp⟩
  have hqnorm : ‖z.2.q‖ < 1 := by simpa [GKEK.Phase.q] using hq
  have hpnorm : ‖z.2.p‖ < 1 := by simpa [GKEK.Phase.p] using hp
  have htNorm : ‖z.1‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hphaseSq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
  have hphaseNorm : ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := by
    nlinarith [mul_nonneg (norm_nonneg z.2.q) (norm_nonneg z.2.p),
      norm_nonneg z.2, norm_nonneg z.2.q, norm_nonneg z.2.p]
  have hzNorm : ‖z‖ ≤ max ‖z.1‖ ‖z.2‖ := by rw [Prod.norm_def]
  have : ‖z‖ ≤ 2 := by
    calc
      ‖z‖ ≤ max ‖z.1‖ ‖z.2‖ := hzNorm
      _ ≤ 2 := max_le (by linarith) (by nlinarith [hphaseNorm])
  simpa [Metric.mem_closedBall, dist_zero_right] using this.trans (by norm_num : (2 : ℝ) ≤ 3)

private theorem criticalSelection_inductionCylinder_bounded {d : ℕ}
    (r t : ℝ) (hr : 0 < r) (hrle : r ≤ 1) (htlo : -1 ≤ t) (hthi : t ≤ 1) :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) r hr (t, GKEK.Phase.mk 0 0)) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ × GKEK.Phase d)]
  refine ⟨3, ?_⟩
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, sub_zero, smul_zero] at hz
  rcases hz with ⟨ht, ht0, hq, hp⟩
  have hrpow : r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r, hrle]
  have hqnorm : ‖z.2.q‖ ≤ 1 := by
    have hq' : ‖z.2.q‖ < r ^ 3 := by simpa [GKEK.Phase.q] using hq
    have hrpow3 : r ^ 3 ≤ 1 := by nlinarith [sq_nonneg r, hrle]
    exact (le_of_lt hq').trans hrpow3
  have hpnorm : ‖z.2.p‖ ≤ 1 := by
    have hp' : ‖z.2.p‖ < r := by simpa [GKEK.Phase.p] using hp
    exact (le_of_lt hp').trans hrle
  have htNorm : ‖z.1‖ ≤ 2 := by
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor
    · have hlower : -2 ≤ t - r ^ 2 := by nlinarith [hrpow, htlo]
      linarith [ht, hlower]
    · linarith
  have hphaseSq : ‖z.2‖ ^ 2 = ‖z.2.q‖ ^ 2 + ‖z.2.p‖ ^ 2 := by
    simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 z.2
  have hphaseNorm : ‖z.2‖ ≤ ‖z.2.q‖ + ‖z.2.p‖ := by
    nlinarith [mul_nonneg (norm_nonneg z.2.q) (norm_nonneg z.2.p),
      norm_nonneg z.2, norm_nonneg z.2.q, norm_nonneg z.2.p]
  have hzNorm : ‖z‖ ≤ max ‖z.1‖ ‖z.2‖ := by rw [Prod.norm_def]
  have : ‖z‖ ≤ 2 := by
    calc
      ‖z‖ ≤ max ‖z.1‖ ‖z.2‖ := hzNorm
      _ ≤ 2 := max_le htNorm (by nlinarith [hphaseNorm])
  simpa [Metric.mem_closedBall, dist_zero_right] using this.trans (by norm_num : (2 : ℝ) ≤ 3)

private theorem criticalSelection_coveringCylinder_center_mem {d : ℕ}
    (s : ℝ) (hs : 0 < s) (z : ℝ × GKEK.Phase d) :
    z ∈ coveringCylinder s hs z := by
  simp only [coveringCylinder, GKEK.kineticCylinder, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_toLp, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [sq_pos_of_pos hs]
  · nlinarith [sq_pos_of_pos hs]
  · have hcancel :
        WithLp.fst z.2 - (WithLp.fst z.2 + (2 * s ^ 2) • WithLp.snd z.2) -
            (z.1 - (z.1 + 2 * s ^ 2)) • WithLp.snd z.2 = 0 := by
      module
    simp only [add_zero]
    rw [hcancel]
    simpa using (show 0 < (2 * s) ^ 3 by positivity)
  · simp [hs]

private theorem criticalSelection_coveringCylinder_measurable {d : ℕ}
    (s : ℝ) (hs : 0 < s) (z : ℝ × GKEK.Phase d) :
    MeasurableSet (coveringCylinder s hs z) := by
  simp only [coveringCylinder, GKEK.kineticCylinder, Set.ofPred_and]
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_le measurable_fst measurable_const).inter
      ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
        (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

private theorem criticalSelection_coveringCylinder_volume_pos {d : ℕ}
    (s : ℝ) (hs : 0 < s) (z : ℝ × GKEK.Phase d) :
    0 < volume (coveringCylinder s hs z) ∧
      volume (coveringCylinder s hs z) < ∞ := by
  have hformula := (GKEK.Internal.Regularity.cylinders (d := d) (2 * s)
    (by positivity) (GKEK.kolmogorovMul z (2 * s ^ 2, GKEK.Phase.mk 0 0))).2.2.2
  have hvolume : volume (coveringCylinder s hs z) =
      ENNReal.ofReal ((2 * s) ^ (4 * d + 2)) *
        volume (GKEK.kineticCylinder (d := d) 1 (by norm_num)
          (0, GKEK.Phase.mk 0 0)) := by
    simpa only [coveringCylinder] using hformula
  constructor
  · rw [hvolume]
    exact ENNReal.mul_pos
      (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos (by positivity) _)))
      (ne_of_gt criticalSelection_unitCylinder_pos)
  · rw [hvolume]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (criticalSelection_unitCylinder_bounded.measure_lt_top)

private theorem criticalSelection_densityRatio_lt {d : ℕ} (δ : ℝ) (hδ : 0 < δ)
    (X C : Set (ℝ × GKEK.Phase d)) (hXC : X ⊆ C)
    (hCpos : 0 < volume C) (hCtop : volume C < ∞)
    (hratio : δ < (volume X).toReal / (volume C).toReal) :
    ENNReal.ofReal δ * volume C < volume X := by
  have hXtop : volume X < ∞ := lt_of_le_of_lt (measure_mono hXC) hCtop
  have hden : 0 < (volume C).toReal :=
    ENNReal.toReal_pos (ne_of_gt hCpos) (ne_of_lt hCtop)
  have hreal : δ * (volume C).toReal < (volume X).toReal :=
    (lt_div_iff₀ hden).mp hratio
  have hXpos : 0 < (volume X).toReal := lt_trans (mul_pos hδ hden) hreal
  calc
    ENNReal.ofReal δ * volume C = ENNReal.ofReal δ * ENNReal.ofReal (volume C).toReal := by
      rw [ENNReal.ofReal_toReal (ne_of_lt hCtop)]
    _ = ENNReal.ofReal (δ * (volume C).toReal) := by
      rw [← ENNReal.ofReal_mul hδ.le]
    _ < ENNReal.ofReal (volume X).toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hXpos).mpr hreal
    _ = volume X := ENNReal.ofReal_toReal (ne_of_lt hXtop)

private theorem criticalSelection_densityRatio_le {d : ℕ} (δ : ℝ) (hδ : 0 ≤ δ)
    (X C : Set (ℝ × GKEK.Phase d)) (hXC : X ⊆ C)
    (hCpos : 0 < volume C) (hCtop : volume C < ∞)
    (hratio : (volume X).toReal / (volume C).toReal ≤ δ) :
    volume X ≤ ENNReal.ofReal δ * volume C := by
  have hXtop : volume X < ∞ := lt_of_le_of_lt (measure_mono hXC) hCtop
  have hden : 0 < (volume C).toReal :=
    ENNReal.toReal_pos (ne_of_gt hCpos) (ne_of_lt hCtop)
  have hreal : (volume X).toReal ≤ δ * (volume C).toReal :=
    (div_le_iff₀ hden).mp hratio
  calc
    volume X = ENNReal.ofReal (volume X).toReal :=
      (ENNReal.ofReal_toReal (ne_of_lt hXtop)).symm
    _ ≤ ENNReal.ofReal (δ * (volume C).toReal) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal δ * ENNReal.ofReal (volume C).toReal := by
      rw [ENNReal.ofReal_mul hδ]
    _ = ENNReal.ofReal δ * volume C := by
      rw [ENNReal.ofReal_toReal (ne_of_lt hCtop)]

/- The scale selection, measurable-envelope transfer, and countable Vitali selection are checked
together because each consumes the precise set and radius choices made by the preceding step. -/
set_option linter.style.longLine false in
set_option linter.style.emptyLine false in
set_option linter.unusedVariables false in
set_option maxHeartbeats 400000 in
-- Density differentiation and the Vitali selection exceed Lean's default heartbeat budget.
/-- The critical selection step in the proof of the weak and strong kinetic Harnack inequalities.
Select critical-density scales, then apply the fivefold Vitali selection to obtain disjoint
threefold cylinders whose fivefold enlargements cover almost all of the next level set. -/
theorem weakHarnackCriticalSelection {d : ℕ} (M : ℝ) (hM : 2 ≤ M) (h : ℝ × GKEK.Phase d → ℝ) (k : ℕ) (hk : 1 ≤ k) (hInd : volume ({z | z ∈ GKEK.kineticCylinder (d := d) (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) (by positivity) (-5 / 2 * (1 / 20 : ℝ) ^ 2 + (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) ^ 2 / 2, GKEK.Phase.mk 0 0) ∧ M ^ k ≤ h z}) ≤ ENNReal.ofReal ((1 / ((60 * 210 : ℝ) ^ (4 * d + 2))) * Real.rpow 210 (-(((4 * d + 2) * k : ℕ) : ℝ))) * volume (GKEK.kineticCylinder (d := d) (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) (by positivity) (-5 / 2 * (1 / 20 : ℝ) ^ 2 + (1 / 20 / 2 + (1 / 20) / (2 * (7 : ℝ) ^ (k - 1))) ^ 2 / 2, GKEK.Phase.mk 0 0))) : let n : ℕ := 4 * d + 2; let r₀ : ℝ := 1 / 20; let α : ℕ → ℝ := fun j => r₀ / (2 * (7 : ℝ) ^ (j - 1)); let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun j => GKEK.kineticCylinder (r₀ / 2 + α j) (by positivity) (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α j) ^ 2 / 2, GKEK.Phase.mk 0 0); let Aₖ : ℕ → Set (ℝ × GKEK.Phase d) := fun j => {z | z ∈ Q j ∧ M ^ j ≤ h z}; let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n); let a : ℝ := α (k + 1); ∃ s : (ℝ × GKEK.Phase d) → ℝ, ∃ J : Set (ℝ × GKEK.Phase d), ∃ hsJ : ∀ z (hzJ : z ∈ J), 0 < s z, J.Countable ∧ (∀ z (hzJ : z ∈ J), z ∈ Aₖ (k + 1) ∧ s z < a / 15 ∧ ENNReal.ofReal δ₀ * volume (GKEK.Internal.Regularity.coveringCylinder (d := d) (s z) (hsJ z hzJ) z) < volume (Aₖ (k + 1) ∩ GKEK.Internal.Regularity.coveringCylinder (d := d) (s z) (hsJ z hzJ) z) ∧ volume (Aₖ (k + 1) ∩ GKEK.Internal.Regularity.coveringCylinder (d := d) (15 * s z) (mul_pos (by norm_num) (hsJ z hzJ)) z) ≤ ENNReal.ofReal δ₀ * volume (GKEK.Internal.Regularity.coveringCylinder (d := d) (15 * s z) (mul_pos (by norm_num) (hsJ z hzJ)) z)) ∧ (∀ z (hzJ : z ∈ J), ∀ w (hwJ : w ∈ J), z ≠ w → Disjoint (GKEK.Internal.Regularity.coveringCylinder (d := d) (3 * s z) (mul_pos (by norm_num) (hsJ z hzJ)) z) (GKEK.Internal.Regularity.coveringCylinder (d := d) (3 * s w) (mul_pos (by norm_num) (hsJ w hwJ)) w)) ∧ ∀ᵐ x ∂volume.restrict (Aₖ (k + 1)), ∃ z, ∃ hzJ : z ∈ J, x ∈ GKEK.Internal.Regularity.coveringCylinder (d := d) (15 * s z) (mul_pos (by norm_num) (hsJ z hzJ)) z := by
  classical
  dsimp only
  let n : ℕ := 4 * d + 2
  let r₀ : ℝ := 1 / 20
  let α : ℕ → ℝ := fun j => r₀ / (2 * (7 : ℝ) ^ (j - 1))
  let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun j =>
    GKEK.kineticCylinder (r₀ / 2 + α j) (by positivity)
      (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α j) ^ 2 / 2, GKEK.Phase.mk 0 0)
  let Aₖ : ℕ → Set (ℝ × GKEK.Phase d) := fun j =>
    {z | z ∈ Q j ∧ M ^ j ≤ h z}
  let δ₀ : ℝ := 1 / ((60 * 210 : ℝ) ^ n)
  let a : ℝ := α (k + 1)
  have hn : 0 < n := by dsimp [n]; omega
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hδ₀one : δ₀ < 1 := by
    have hpow : (1 : ℝ) < (60 * 210 : ℝ) ^ n :=
      one_lt_pow₀ (by norm_num) hn.ne'
    dsimp [δ₀]
    exact (div_lt_one (by positivity)).2 hpow
  have ha : 0 < a := by dsimp [a, α, r₀]; positivity

  have hQradAux : α (k + 1) ≤ r₀ / 2 := by
    dsimp [α]
    have hp : 1 ≤ (7 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hden : 2 ≤ 2 * (7 : ℝ) ^ k := by nlinarith
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (7 : ℝ) ^ k)
      (by norm_num : (0 : ℝ) < 2)]
    dsimp [r₀]
    nlinarith
  have hQrad : r₀ / 2 + α (k + 1) ≤ r₀ := by linarith
  have hQradpos : 0 < r₀ / 2 + α (k + 1) := by positivity
  have hQradle1 : r₀ / 2 + α (k + 1) ≤ 1 := by
    have : r₀ = (1 / 20 : ℝ) := rfl
    rw [this] at hQrad ⊢
    linarith
  have hQtime : -1 ≤ -5 / 2 * r₀ ^ 2 + (r₀ / 2 + α (k + 1)) ^ 2 / 2 ∧
      -5 / 2 * r₀ ^ 2 + (r₀ / 2 + α (k + 1)) ^ 2 / 2 ≤ 1 := by
    have hradnonneg : 0 ≤ r₀ / 2 + α (k + 1) := le_of_lt hQradpos
    constructor <;> dsimp [r₀] <;> nlinarith [sq_nonneg (r₀ / 2 + α (k + 1)), hQrad]
  have hQbounded : Bornology.IsBounded (Q (k + 1)) := by
    apply criticalSelection_inductionCylinder_bounded
      (r₀ / 2 + α (k + 1))
      (-5 / 2 * r₀ ^ 2 + (r₀ / 2 + α (k + 1)) ^ 2 / 2)
      hQradpos hQradle1 hQtime.1 hQtime.2
  have hQmeas : MeasurableSet (Q (k + 1)) := by
    dsimp [Q]
    simp only [GKEK.kineticCylinder, Set.ofPred_and]
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        ((measurableSet_lt (by fun_prop [GKEK.Phase.q]) measurable_const).inter
          (measurableSet_lt (by fun_prop [GKEK.Phase.p]) measurable_const)))

  let A : Set (ℝ × GKEK.Phase d) := Aₖ (k + 1)
  have hAsubQ : A ⊆ Q (k + 1) := by
    intro z hz
    exact hz.1
  have hQtop : volume (Q (k + 1)) < ∞ := hQbounded.measure_lt_top
  have hAtop : volume A < ∞ := lt_of_le_of_lt (measure_mono hAsubQ) hQtop
  let E : Set (ℝ × GKEK.Phase d) := toMeasurable volume A
  have hEmeas : MeasurableSet E := measurableSet_toMeasurable volume A
  have hAsubE : A ⊆ E := subset_toMeasurable volume A
  have hRestEq : volume.restrict A = volume.restrict E :=
    (Measure.restrict_toMeasurable (μ := volume) (ne_of_lt hAtop)).symm

  let density : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z s =>
    if hs : 0 < s then
      (volume (A ∩ coveringCylinder (d := d) s hs z)).toReal /
        (volume (coveringCylinder (d := d) s hs z)).toReal
    else 0
  let densityPoint : (ℝ × GKEK.Phase d) → Prop := fun z =>
    Filter.Tendsto (density z) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
  have hnum (z : ℝ × GKEK.Phase d) (s : ℝ) (hs : 0 < s) :
      volume (A ∩ coveringCylinder (d := d) s hs z) =
        volume (E ∩ coveringCylinder (d := d) s hs z) := by
    have hCmeas := criticalSelection_coveringCylinder_measurable s hs z
    calc
      volume (A ∩ coveringCylinder s hs z) =
          volume (coveringCylinder s hs z ∩ A) := by rw [inter_comm]
      _ = (volume.restrict A) (coveringCylinder s hs z) :=
        (Measure.restrict_apply hCmeas).symm
      _ = (volume.restrict E) (coveringCylinder s hs z) := by rw [hRestEq]
      _ = volume (E ∩ coveringCylinder s hs z) := by
        rw [Measure.restrict_apply hCmeas, inter_comm]
  have hDensityA : ∀ᵐ z ∂volume.restrict A, densityPoint z := by
    have hUnitCenterBound : Bornology.IsBounded
        (Set.range (fun _ : Unit => ((0, GKEK.Phase.mk 0 0) : ℝ × GKEK.Phase d))) := by
      simpa only [Set.range_const] using
        (Bornology.isBounded_singleton
          (x := ((0, GKEK.Phase.mk 0 0) : ℝ × GKEK.Phase d)))
    have hUnitRadiusBound : BddAbove (Set.range (fun _ : Unit => (1 : ℝ))) := by
      refine ⟨1, ?_⟩
      rintro r ⟨_, rfl⟩
      norm_num
    have hDensityPackage := GKEK.Internal.Regularity.kineticVitaliLemma
      (fun _ : Unit => (0, GKEK.Phase.mk 0 0)) (fun _ : Unit => (1 : ℝ))
      (by intro _; norm_num) hUnitCenterBound hUnitRadiusBound E hEmeas
    have hDensityE := hDensityPackage.2
    have hDensityEonA : ∀ᵐ z ∂volume.restrict A,
        Filter.Tendsto
          (fun s : ℝ => if hs : 0 < s then
            (volume (E ∩ coveringCylinder (d := d) s hs z)).toReal /
              (volume (coveringCylinder (d := d) s hs z)).toReal
          else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      rw [hRestEq]
      exact hDensityE
    filter_upwards [hDensityEonA] with z hzE
    dsimp [densityPoint, density]
    apply Filter.Tendsto.congr' ?_ hzE
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s := hs
    simp only [dite_eq_left hspos]
    rw [← hnum z s hspos]

  have hmargin := GKEK.Internal.Regularity.weakHarnackInductionMargin
    M hM h k hk hInd
  dsimp only at hmargin

  have hscale_exists : ∀ z, z ∈ A → densityPoint z →
      ∃ ρ : {s : ℝ // 0 < s}, ρ.1 < a / 15 ∧
        ENNReal.ofReal δ₀ * volume (coveringCylinder (d := d) ρ.1 ρ.2 z) <
          volume (A ∩ coveringCylinder (d := d) ρ.1 ρ.2 z) ∧
        volume (A ∩ coveringCylinder (d := d) (15 * ρ.1) (mul_pos (by norm_num) ρ.2) z) ≤
          ENNReal.ofReal δ₀ * volume
            (coveringCylinder (d := d) (15 * ρ.1) (mul_pos (by norm_num) ρ.2) z) := by
    intro z hzA hdz
    let Radii : Set ℝ := {s | 0 < s ∧ s < a / 15 ∧ δ₀ < density z s}
    have hphiEvent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0),
        δ₀ < density z s := hdz.eventually (Ioi_mem_nhds hδ₀one)
    have hsmallEvent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), s < a / 15 := by
      exact (eventually_lt_nhds (by linarith : (0 : ℝ) < a / 15)).filter_mono
        nhdsWithin_le_nhds
    have hposEvent : ∀ᶠ s : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < s := by
      change Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 (Set.Ioi 0)
      exact self_mem_nhdsWithin
    obtain ⟨s₀, ⟨hs₀pos, hs₀small⟩, hs₀density⟩ :=
      ((hposEvent.and hsmallEvent).and hphiEvent).exists
    have hRadiiNe : Radii.Nonempty := ⟨s₀, hs₀pos, hs₀small, hs₀density⟩
    have hRadiiBdd : BddAbove Radii := ⟨a / 15, fun _ hs => hs.2.1.le⟩
    let sstar : ℝ := sSup Radii
    have hsstar_le : sstar ≤ a / 15 := csSup_le hRadiiNe (fun _ hs => hs.2.1.le)
    have hRadiiNeCopy := hRadiiNe
    obtain ⟨s₁, hs₁⟩ := hRadiiNeCopy
    have hsstar_pos : 0 < sstar := lt_of_lt_of_le hs₁.1 (le_csSup hRadiiBdd hs₁)
    have hsstar_div : sstar / 15 < sstar := by nlinarith [hsstar_pos]
    have hsupWitness : ∃ s ∈ Radii, sstar / 15 < s := by
      have hltSup : sstar / 15 < sSup Radii := by simpa [sstar] using hsstar_div
      exact (lt_csSup_iff (s := Radii) hRadiiBdd hRadiiNe).mp hltSup
    obtain ⟨s, hsR, hsstar_lt⟩ := hsupWitness
    have hs15star : sstar < 15 * s := by nlinarith [hsstar_lt]
    have hspos : 0 < s := hsR.1
    have hssmall : s < a / 15 := hsR.2.1
    have hsDensity : δ₀ < density z s := hsR.2.2
    have hs15pos : 0 < 15 * s := by positivity
    have hs15le : 15 * s ≤ a := by nlinarith [hssmall]
    have hCpos := criticalSelection_coveringCylinder_volume_pos s hspos z
    have hC : A ∩ coveringCylinder (d := d) s hspos z ⊆
        coveringCylinder (d := d) s hspos z := inter_subset_right
    have hratio : δ₀ <
        (volume (A ∩ coveringCylinder (d := d) s hspos z)).toReal /
          (volume (coveringCylinder (d := d) s hspos z)).toReal := by
      simpa [density, hspos] using hsDensity
    have hsmallDensity := criticalSelection_densityRatio_lt δ₀ hδ₀
      (A ∩ coveringCylinder (d := d) s hspos z)
      (coveringCylinder (d := d) s hspos z) hC hCpos.1 hCpos.2 hratio
    have hlargeDensity :
        volume (A ∩ coveringCylinder (d := d) (15 * s) hs15pos z) ≤
          ENNReal.ofReal δ₀ * volume (coveringCylinder (d := d) (15 * s) hs15pos z) := by
      by_cases hthreshold : a / 15 ≤ 15 * s
      · exact (hmargin z hzA.1 (15 * s) hs15pos hs15le).2 hthreshold
      · have hnotR : 15 * s ∉ Radii := by
          intro hR
          exact (not_le_of_gt hs15star) (le_csSup hRadiiBdd hR)
        have hnotDensity : ¬ δ₀ < density z (15 * s) := by
          intro hdensity
          apply hnotR
          exact ⟨hs15pos, lt_of_not_ge hthreshold, hdensity⟩
        have hratio_le :
            (volume (A ∩ coveringCylinder (d := d) (15 * s) hs15pos z)).toReal /
              (volume (coveringCylinder (d := d) (15 * s) hs15pos z)).toReal ≤ δ₀ := by
          simpa [density, hs15pos] using le_of_not_gt hnotDensity
        have hC15pos := criticalSelection_coveringCylinder_volume_pos (15 * s) hs15pos z
        exact criticalSelection_densityRatio_le δ₀ hδ₀.le
          (A ∩ coveringCylinder (d := d) (15 * s) hs15pos z)
          (coveringCylinder (d := d) (15 * s) hs15pos z) inter_subset_right
          hC15pos.1 hC15pos.2 hratio_le
    exact ⟨⟨s, hspos⟩, hssmall, hsmallDensity, hlargeDensity⟩

  let scaleChoice : (ℝ × GKEK.Phase d) → {r : ℝ // 0 < r} := fun z =>
    if hz : z ∈ A ∧ densityPoint z then Classical.choose (hscale_exists z hz.1 hz.2)
    else ⟨1, by norm_num⟩
  let s : (ℝ × GKEK.Phase d) → ℝ := fun z => (scaleChoice z).1
  have hs_spec : ∀ z, z ∈ A → densityPoint z →
      ∃ hs : 0 < s z, s z < a / 15 ∧
        ENNReal.ofReal δ₀ * volume (coveringCylinder (d := d) (s z) hs z) <
          volume (A ∩ coveringCylinder (d := d) (s z) hs z) ∧
        volume (A ∩ coveringCylinder (d := d) (15 * s z) (mul_pos (by norm_num) hs) z) ≤
          ENNReal.ofReal δ₀ * volume
            (coveringCylinder (d := d) (15 * s z) (mul_pos (by norm_num) hs) z) := by
    intro z hz hdz
    have hx := hscale_exists z hz hdz
    have hchoice : scaleChoice z = Classical.choose hx := by
      simp [scaleChoice, hz, hdz]
    refine ⟨(scaleChoice z).2, ?_⟩
    simpa only [s, hchoice] using Classical.choose_spec hx

  let I := {z : ℝ × GKEK.Phase d // z ∈ A ∧ densityPoint z}
  let radius : I → ℝ := fun i => 3 * s i.1
  have hradius : ∀ i : I, 0 < radius i := by
    intro i
    obtain ⟨hsi, _⟩ := hs_spec i.1 i.2.1 i.2.2
    dsimp [radius]
    exact mul_pos (by norm_num : (0 : ℝ) < 3) hsi
  have hcentersBounded : Bornology.IsBounded (Set.range (fun i : I => i.1)) := by
    apply hQbounded.subset
    rintro z ⟨i, rfl⟩
    exact i.2.1.1
  have hradiusBounded : BddAbove (Set.range radius) := by
    refine ⟨a, ?_⟩
    rintro r ⟨i, rfl⟩
    obtain ⟨_, hi⟩ := hs_spec i.1 i.2.1 i.2.2
    dsimp [radius]
    have hlt : 3 * s i.1 < a := by nlinarith [hi.1, ha]
    exact le_of_lt hlt
  have hVitaliPackage := GKEK.Internal.Regularity.kineticVitaliLemma
    (fun i : I => i.1) radius hradius hcentersBounded hradiusBounded E hEmeas
  obtain ⟨hVitaliSelection, _⟩ := hVitaliPackage
  obtain ⟨K, hKcount, hKdisjoint, hKcover⟩ := hVitaliSelection
  let J : Set (ℝ × GKEK.Phase d) := Subtype.val '' K
  have hJcount : J.Countable := Set.Countable.image hKcount Subtype.val
  have hsJ : ∀ z, z ∈ J → 0 < s z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := (Set.mem_image Subtype.val K z).mp hz
    obtain ⟨hsi, _⟩ := hs_spec i.1 i.2.1 i.2.2
    exact hsi
  refine ⟨s, J, hsJ, hJcount, ?_, ?_, ?_⟩
  · intro z hzJ
    obtain ⟨i, hi, rfl⟩ := (Set.mem_image Subtype.val K z).mp hzJ
    obtain ⟨_, hprops⟩ := hs_spec i.1 i.2.1 i.2.2
    exact ⟨i.2.1, hprops.1, hprops.2.1, hprops.2.2⟩
  · intro z hzJ w hwJ hzw
    obtain ⟨i, hi, rfl⟩ := (Set.mem_image Subtype.val K z).mp hzJ
    obtain ⟨j, hj, rfl⟩ := (Set.mem_image Subtype.val K w).mp hwJ
    have hij : i ≠ j := by
      intro h
      exact hzw (congrArg Subtype.val h)
    simpa [radius] using hKdisjoint i hi j hj hij
  · let Ksub := {j : I // j ∈ K}
    letI instCriticalSelectionCountable : Countable Ksub := hKcount.to_subtype
    let U : Set (ℝ × GKEK.Phase d) := ⋃ j : Ksub,
      coveringCylinder (d := d) (15 * s j.1.1)
        (mul_pos (by norm_num)
          (Classical.choose (hs_spec j.1.1 j.1.2.1 j.1.2.2))) j.1.1
    have hUmeas : MeasurableSet U := by
      apply MeasurableSet.iUnion
      intro j
      exact criticalSelection_coveringCylinder_measurable _ _ _
    have hAgoodsubU : {x | x ∈ A ∧ densityPoint x} ⊆ U := by
      intro x hx
      let i : I := ⟨x, hx.1, hx.2⟩
      obtain ⟨j, hj, hsub⟩ := hKcover i
      have hxself : x ∈ coveringCylinder (radius i) (hradius i) x :=
        criticalSelection_coveringCylinder_center_mem (radius i) (hradius i) x
      have hxlarge := hsub hxself
      have hxlarge' : x ∈ coveringCylinder (d := d) (15 * s j.1)
          (mul_pos (by norm_num) (Classical.choose (hs_spec j.1 j.2.1 j.2.2))) j.1 := by
        have hradEq : 5 * radius j = 15 * s j.1 := by
          dsimp [radius]
          ring
        simpa only [hradEq] using hxlarge
      exact Set.mem_iUnion.mpr ⟨⟨j, hj⟩, hxlarge'⟩
    have hbadZero : (volume.restrict A) {x | ¬ densityPoint x} = 0 := ae_iff.mp hDensityA
    obtain ⟨N, hbadSubN, hNmeas, hNzero⟩ :=
      exists_measurable_superset_of_null hbadZero
    have hAbadZero : volume (A ∩ {x | ¬ densityPoint x}) = 0 := by
      apply le_antisymm
      · calc
          volume (A ∩ {x | ¬ densityPoint x}) ≤ volume (A ∩ N) :=
            measure_mono (inter_subset_inter Subset.rfl hbadSubN)
          _ = (volume.restrict A) N := by
            rw [Measure.restrict_apply hNmeas, inter_comm]
          _ = 0 := hNzero
      · exact bot_le
    have hAoutsideU : A ∩ Uᶜ ⊆ A ∩ {x | ¬ densityPoint x} := by
      rintro x ⟨hxA, hxU⟩
      refine ⟨hxA, ?_⟩
      intro hdx
      exact hxU (hAgoodsubU ⟨hxA, hdx⟩)
    have hAoutsideUzero : volume (A ∩ Uᶜ) = 0 := measure_mono_null hAoutsideU hAbadZero
    have hUzero : (volume.restrict A) Uᶜ = 0 := by
      rw [Measure.restrict_apply hUmeas.compl, inter_comm]
      exact hAoutsideUzero
    have hcoverAE : ∀ᵐ x ∂volume.restrict A, x ∈ U := by
      rw [ae_iff]
      change (volume.restrict A) Uᶜ = 0
      exact hUzero
    filter_upwards [hcoverAE] with x hxU
    obtain ⟨j, hjx⟩ := Set.mem_iUnion.mp hxU
    refine ⟨j.1.1, ⟨j.1, j.2, rfl⟩, ?_⟩
    simpa using hjx

end GKEK.Internal.Regularity

end
