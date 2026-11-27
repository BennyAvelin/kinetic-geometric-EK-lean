/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmAPowerGain
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! # Moser iteration at exponent two -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Regularity

private theorem moserCylinder_mono {d : ℕ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hrr : r ≤ R) :
    GKEK.kineticCylinder (d := d) r hr (0, GKEK.Phase.mk 0 0) ⊆
      GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) := by
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz ⊢
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, htop, ?_, ?_⟩
  · have hr2 : r ^ 2 ≤ R ^ 2 := by gcongr
    nlinarith
  · have hr3 : r ^ 3 ≤ R ^ 3 := by gcongr
    exact hq.trans_le hr3
  · exact hp.trans_le hrr

private theorem moserCylinder_bounded {d : ℕ} (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) :
    Bornology.IsBounded
      (GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) := by
  have hball : Bornology.IsBounded
      (Metric.closedBall (0 : ℝ × GKEK.Phase d) 3) := Metric.isBounded_closedBall
  apply hball.subset
  intro z hz
  simp only [GKEK.kineticCylinder, GKEK.Phase.q, GKEK.Phase.p,
    GKEK.Phase.mk, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  have hq' : ‖z.2.q‖ ≤ R ^ 3 := by
    simpa [GKEK.Phase.q] using hq.le
  have hp' : ‖z.2.p‖ ≤ R := by
    simpa [GKEK.Phase.p] using hp.le
  change dist z (0 : ℝ × GKEK.Phase d) ≤ 3
  rw [dist_zero_right]
  change ‖z‖ ≤ 3
  rw [norm_prod_le_iff]
  constructor
  · change |z.1| ≤ 3
    have hR2 : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg (R - 1)]
    rw [abs_le]
    constructor <;> linarith
  · have hadd : GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p =
        GKEK.Phase.mk z.2.q z.2.p := by
      change WithLp.toLp 2 (z.2.q, 0) + WithLp.toLp 2 (0, z.2.p) =
        WithLp.toLp 2 (z.2.q, z.2.p)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    have hphase : z.2 = GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p := by
      rw [hadd]
      change z.2 = WithLp.toLp 2 (WithLp.ofLp z.2)
      exact (WithLp.toLp_ofLp 2 z.2).symm
    rw [hphase]
    calc
      ‖GKEK.Phase.mk z.2.q 0 + GKEK.Phase.mk 0 z.2.p‖ ≤
          ‖GKEK.Phase.mk z.2.q 0‖ + ‖GKEK.Phase.mk 0 z.2.p‖ := norm_add_le _ _
      _ = ‖z.2.q‖ + ‖z.2.p‖ := by simp [GKEK.Phase.mk]
      _ ≤ 3 := by
        have hR3 : R ^ 3 ≤ 1 := pow_le_one₀ hR.le hR1
        linarith [hq', hp', hR1, hR3]

private theorem moserCylinder_measure_lt_top {d : ℕ} (R : ℝ) (hR : 0 < R)
    (hR1 : R ≤ 1) :
    volume (GKEK.kineticCylinder (d := d) R hR (0, GKEK.Phase.mk 0 0)) < ⊤ :=
  (moserCylinder_bounded R hR hR1).measure_lt_top

private theorem moser_ae_bound_of_eLpNorm_bounds {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ) (q M : ℝ) (hq : 1 < q) (hM : 0 < M)
    (hu : MemLp u 2 μ)
    (hbound : ∀ n : ℕ, eLpNorm u (ENNReal.ofReal (2 * q ^ n)) μ ≤ ENNReal.ofReal M) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ M := by
  let v : α → ℝ := M⁻¹ • u
  let g : ℕ → α → ℝ := fun n x => ‖v x‖ ^ (2 * q ^ n)
  have hv : MemLp v 2 μ := by
    exact hu.const_smul M⁻¹
  have hqpow : Tendsto (fun n : ℕ => q ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hq
  have hP : Tendsto (fun n : ℕ => 2 * q ^ n) atTop atTop := by
    simpa [mul_comm] using hqpow.atTop_mul_const (by norm_num : 0 < (2 : ℝ))
  have hscale (n : ℕ) :
      eLpNorm v (ENNReal.ofReal (2 * q ^ n)) μ ≤ 1 := by
    have hscaleEq : eLpNorm v (ENNReal.ofReal (2 * q ^ n)) μ =
        (ENNReal.ofReal M)⁻¹ * eLpNorm u (ENNReal.ofReal (2 * q ^ n)) μ := by
      calc
        eLpNorm v (ENNReal.ofReal (2 * q ^ n)) μ =
            ‖M⁻¹‖ₑ * eLpNorm u (ENNReal.ofReal (2 * q ^ n)) μ := by
          simpa [v] using eLpNorm_const_smul (M⁻¹) u (ENNReal.ofReal (2 * q ^ n)) μ
        _ = (ENNReal.ofReal M)⁻¹ * eLpNorm u (ENNReal.ofReal (2 * q ^ n)) μ := by
          rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hM), ENNReal.ofReal_inv_of_pos hM]
    rw [hscaleEq]
    exact (ENNReal.inv_mul_le_iff (ENNReal.ofReal_ne_zero_iff.mpr hM)
      ENNReal.ofReal_ne_top).2 (by simpa using hbound n)
  have hgmeas (n : ℕ) : AEStronglyMeasurable (g n) μ := by
    change AEStronglyMeasurable (fun x => ‖v x‖ ^ (2 * q ^ n)) μ
    have hvmeas : AEStronglyMeasurable v μ := hv.aestronglyMeasurable
    fun_prop
  have hgBound (n : ℕ) : eLpNorm (g n) 1 μ ≤ 1 := by
    rw [eLpNorm_norm_rpow v hv.aestronglyMeasurable (by positivity)]
    simpa only [one_mul] using ENNReal.rpow_le_one (hscale n) (by positivity)
  have hsup : (⨆ n : ℕ, eLpNorm (g n) 1 μ) < ⊤ := by
    refine lt_of_le_of_lt (iSup_le fun n => hgBound n) ?_
    exact ENNReal.one_lt_top
  have hlim := ae_bdd_liminf_atTop_of_eLpNorm_bdd (μ := μ) (p := (1 : ℝ≥0∞))
    (by norm_num) (f := g) hsup
  filter_upwards [hlim] with x hx
  by_contra hbad
  have hratio : 1 < ‖v x‖ := by
    rw [show ‖v x‖ = ‖u x‖ / M by
      calc
        ‖v x‖ = ‖u x‖ * M⁻¹ := by
          change ‖M⁻¹ • u x‖ = ‖u x‖ * M⁻¹
          rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hM)]
          ring
        _ = ‖u x‖ / M := by rw [div_eq_mul_inv]]
    exact (lt_div_iff₀ hM).2 (by simpa using lt_of_not_ge hbad)
  have hreal : Tendsto (fun n : ℕ => ‖v x‖ ^ (2 * q ^ n)) atTop atTop :=
    (tendsto_rpow_atTop_of_base_gt_one _ hratio).comp hP
  have henn : Tendsto (fun n : ℕ => ‖g n x‖ₑ) atTop (𝓝 ⊤) := by
    have h' := (ENNReal.tendsto_ofReal_nhds_top).2 hreal
    have heq : (fun n : ℕ => ‖g n x‖ₑ) =
        (fun n : ℕ => ENNReal.ofReal (‖v x‖ ^ (2 * q ^ n))) := by
      funext n
      simp [g, Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rw [heq]
    exact h'
  have htop : atTop.liminf (fun n : ℕ => ‖g n x‖ₑ) = ⊤ := henn.liminf_eq
  simp [htop] at hx

private theorem moser_product_le (q K D m N : ℝ)
    (hKD : 1 ≤ K * D) (hb : 1 ≤ 64 * q) (n : ℕ)
    (hm : ∑ j ∈ Finset.range n, (q⁻¹) ^ j ≤ m)
    (hN : ∑ j ∈ Finset.range n, (j : ℝ) * (q⁻¹) ^ j ≤ N) :
    ∏ j ∈ Finset.range n,
        (Real.rpow (K * D) ((q⁻¹) ^ j) *
          Real.rpow (64 * q) ((j : ℝ) * (q⁻¹) ^ j)) ≤
      Real.rpow (K * D) m * Real.rpow (64 * q) N := by
  have hKDpos : 0 < K * D := lt_of_lt_of_le (by norm_num) hKD
  have hbpos : 0 < 64 * q := lt_of_lt_of_le (by norm_num) hb
  have hprodKD := Real.rpow_sum_of_pos hKDpos (fun j : ℕ => (q⁻¹) ^ j)
    (Finset.range n)
  have hprodB := Real.rpow_sum_of_pos hbpos
    (fun j : ℕ => (j : ℝ) * (q⁻¹) ^ j) (Finset.range n)
  calc
    _ = (∏ j ∈ Finset.range n, Real.rpow (K * D) ((q⁻¹) ^ j)) *
        (∏ j ∈ Finset.range n, Real.rpow (64 * q) ((j : ℝ) * (q⁻¹) ^ j)) := by
          rw [Finset.prod_mul_distrib]
    _ = Real.rpow (K * D) (∑ j ∈ Finset.range n, (q⁻¹) ^ j) *
        Real.rpow (64 * q) (∑ j ∈ Finset.range n, (j : ℝ) * (q⁻¹) ^ j) := by
          exact congrArg₂ (· * ·) hprodKD.symm hprodB.symm
    _ ≤ Real.rpow (K * D) m * Real.rpow (64 * q) N := by
          exact mul_le_mul
            (Real.rpow_le_rpow_of_exponent_le hKD hm)
            (Real.rpow_le_rpow_of_exponent_le hb hN)
            (Real.rpow_nonneg (le_of_lt hbpos) _)
            (Real.rpow_nonneg (le_of_lt hKDpos) m)

private theorem moser_const_l2_toReal {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (_hμ : μ Set.univ < ⊤) (a : ℝ) :
    (eLpNorm (fun _ : α => a) 2 μ).toReal = |a| * Real.sqrt (μ Set.univ).toReal := by
  rw [eLpNorm_const' a (by norm_num) (by norm_num), ENNReal.toReal_mul]
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg a),
    ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
  norm_num

private theorem moser_weight_sum_bounds {d : ℕ} (hd : 0 < d) (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 + 1 / (4 * (d : ℝ)))⁻¹ ^ j) ≤ 4 * (d : ℝ) + 1 ∧
      (∑ j ∈ Finset.range n, (j : ℝ) * (1 + 1 / (4 * (d : ℝ)))⁻¹ ^ j) ≤
        16 * (d : ℝ) ^ 2 + 4 * (d : ℝ) := by
  let q : ℝ := 1 + 1 / (4 * (d : ℝ))
  let x : ℝ := q⁻¹
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq : 1 < q := by
    dsimp [q]
    have hpos : 0 < 1 / (4 * (d : ℝ)) := by positivity
    linarith
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hxlt : x < 1 := by
    dsimp [x]
    exact (inv_lt_one₀ (by linarith : 0 < q)).2 hq
  have hgeom : Summable (fun j : ℕ => x ^ j) :=
    summable_geometric_of_lt_one hxpos.le hxlt
  have hgeomSum := hgeom.sum_le_tsum (Finset.range n) (by intro j hj; positivity)
  rw [tsum_geometric_of_lt_one hxpos.le hxlt] at hgeomSum
  have hgeomVal : (1 - x)⁻¹ = 4 * (d : ℝ) + 1 := by
    dsimp [x, q]
    field_simp
    ring
  have hweighted : Summable (fun j : ℕ => (j : ℝ) * x ^ j) := by
    have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hxpos] using hxlt
    exact (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
  have hnorm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_pos hxpos] using hxlt
  have hweightedSum := hweighted.sum_le_tsum (Finset.range n) (by intro j hj; positivity)
  rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm] at hweightedSum
  have hweightedVal : x / (1 - x) ^ 2 = 16 * (d : ℝ) ^ 2 + 4 * (d : ℝ) := by
    dsimp [x, q]
    field_simp
    ring
  constructor <;> linarith

private theorem moser_Cprime_bound {outer inner gap r : ℝ}
    (hgap : 0 < gap) (hgap1 : gap ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1)
    (hinner : r ≤ inner) (houter : 0 ≤ outer) (houter1 : outer ≤ 1) :
    (1 + gap⁻¹) * (1 + gap⁻¹ ^ 2 + outer / (gap * inner ^ 2) +
      1 / (gap * inner)) ≤ 8 * gap⁻¹ ^ 3 * r⁻¹ ^ 2 := by
  have hgi : 1 ≤ gap⁻¹ := (one_le_inv₀ hgap).2 hgap1
  have hri : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  have hgi2 : 1 ≤ gap⁻¹ ^ 2 := by nlinarith [sq_nonneg (gap⁻¹ - 1)]
  have hri2 : 1 ≤ r⁻¹ ^ 2 := by nlinarith [sq_nonneg (r⁻¹ - 1)]
  have hbase : 1 ≤ gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
    calc
      1 ≤ gap⁻¹ ^ 2 := hgi2
      _ ≤ gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg (gap⁻¹)) (sub_nonneg.mpr hri2)]
  have hterm1 : gap⁻¹ ^ 2 ≤ gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (gap⁻¹)) (sub_nonneg.mpr hri2)]
  have hterm2 : outer / (gap * inner ^ 2) ≤ gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
    have hden : gap * r ^ 2 ≤ gap * inner ^ 2 := by
      gcongr
    calc
      outer / (gap * inner ^ 2) ≤ 1 / (gap * r ^ 2) := by
        gcongr
      _ = gap⁻¹ * r⁻¹ ^ 2 := by
        rw [one_div, mul_inv, inv_pow]
      _ ≤ gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
        have hgi' : gap⁻¹ ≤ gap⁻¹ ^ 2 := by
          nlinarith [sq_nonneg (gap⁻¹ - 1)]
        gcongr
  have hterm3 : 1 / (gap * inner) ≤ gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
    have hden : gap * r ≤ gap * inner := by gcongr
    calc
      1 / (gap * inner) ≤ 1 / (gap * r) := by
        exact one_div_le_one_div_of_le (mul_pos hgap hr) hden
      _ = gap⁻¹ * r⁻¹ := by rw [one_div, mul_inv]
      _ ≤ gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
        have hgi' : gap⁻¹ ≤ gap⁻¹ ^ 2 := by nlinarith [sq_nonneg (gap⁻¹ - 1)]
        have hri' : r⁻¹ ≤ r⁻¹ ^ 2 := by nlinarith [sq_nonneg (r⁻¹ - 1)]
        gcongr
  have hins : 1 + gap⁻¹ ^ 2 + outer / (gap * inner ^ 2) +
      1 / (gap * inner) ≤ 4 * gap⁻¹ ^ 2 * r⁻¹ ^ 2 := by
    nlinarith [hbase, hterm1, hterm2, hterm3]
  have hout : 1 + gap⁻¹ ≤ 2 * gap⁻¹ := by linarith
  have hinnerPos : 0 < inner := lt_of_lt_of_le hr hinner
  have hterm2_nonneg : 0 ≤ outer / (gap * inner ^ 2) :=
    div_nonneg houter (le_of_lt (mul_pos hgap (pow_pos hinnerPos 2)))
  have hterm3_nonneg : 0 ≤ 1 / (gap * inner) :=
    div_nonneg (by norm_num) (le_of_lt (mul_pos hgap hinnerPos))
  have hins_nonneg : 0 ≤ 1 + gap⁻¹ ^ 2 + outer / (gap * inner ^ 2) +
      1 / (gap * inner) := by nlinarith [sq_nonneg (gap⁻¹)]
  have hout_nonneg : 0 ≤ 2 * gap⁻¹ := by positivity
  calc
    _ ≤ (2 * gap⁻¹) * (4 * gap⁻¹ ^ 2 * r⁻¹ ^ 2) :=
      mul_le_mul hout hins hins_nonneg hout_nonneg
    _ = 8 * gap⁻¹ ^ 3 * r⁻¹ ^ 2 := by ring

private theorem moser_gap_bound {Δ r : ℝ} (hΔ : 0 < Δ) (hr : 0 < r)
    (n : ℕ) :
    8 * (Δ / (2 : ℝ) ^ (n + 1))⁻¹ ^ 3 * r⁻¹ ^ 2 ≤
      64 * (64 : ℝ) ^ n * (Δ⁻¹ ^ 3 * r⁻¹ ^ 2) := by
  have hden : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by rw [pow_succ]
  have hpowid : ((2 : ℝ) ^ (n + 1)) ^ 3 = 8 * 8 ^ n := by
    calc
      ((2 : ℝ) ^ (n + 1)) ^ 3 = ((2 : ℝ) ^ n * 2) ^ 3 := by rw [hden]
      _ = ((2 : ℝ) ^ n) ^ 3 * 2 ^ 3 := by rw [mul_pow]
      _ = (2 : ℝ) ^ (3 * n) * 8 := by
        rw [← pow_mul, Nat.mul_comm n 3]
        norm_num
      _ = 8 * 8 ^ n := by
        rw [pow_mul]
        norm_num [mul_comm]
  have hpow : ((2 : ℝ) ^ (n + 1)) ^ 3 ≤ 8 * (64 : ℝ) ^ n := by
    rw [hpowid]
    gcongr
    norm_num
  have hΔne : Δ ≠ 0 := ne_of_gt hΔ
  have hrne : r ≠ 0 := ne_of_gt hr
  rw [inv_div, div_pow]
  field_simp [hΔne, hrne]
  nlinarith [hpow]

set_option maxHeartbeats 400000 in
-- The full countable iteration proof has enough nested measure and exponent
-- elaboration to exceed Lean's default heartbeat budget; 400000 suffices.
/-- **The moser step in the proof of the local upper bound for kinetic subsolutions**. The
positive-dimensional local upper bound obtained by iterating `moserPowerGain`. -/
theorem moserLocalBound {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R r : ℝ, (hR : 0 < R) → R ≤ 1 → (hr : 0 < r) → r < R →
      ∀ (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
        (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ),
        GKEK.Internal.Regularity.CoefficientClass lam Λ A B S →
        GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f →
        GKEK.IsWeakSubsolution
          (GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0)) A B S f →
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)), 0 ≤ f z) →
        let QR : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
        let Qr : Set (ℝ × GKEK.Phase d) :=
          GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
        ∀ᵐ z ∂volume.restrict Qr,
          f z ≤ C * Real.rpow ((R - r)⁻¹ ^ 3 * r⁻¹ ^ 2) (4 * (d : ℝ) + 1) *
            ((eLpNorm f 2 (volume.restrict QR)).toReal +
              (eLpNorm S ⊤ (volume.restrict QR)).toReal) := by
  obtain ⟨Cgain, hCgain, hPower⟩ := moserPowerGain (d := d) hd lam Λ
  let q : ℝ := (2 + 1 / (2 * (d : ℝ))) / 2
  let m : ℝ := 4 * (d : ℝ) + 1
  let N : ℝ := 16 * (d : ℝ) ^ 2 + 4 * (d : ℝ)
  let K : ℝ := max 1 (128 * Cgain)
  let Qunit : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder 1 (by norm_num) (0, GKEK.Phase.mk 0 0)
  let V : ℝ := max 1 (Real.sqrt (volume Qunit).toReal)
  let C : ℝ := Real.rpow K m * Real.rpow (64 * q) N * V
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hq : 1 < q := by
    dsimp [q]
    have hpos : 0 < 1 / (2 * (d : ℝ)) := by positivity
    linarith
  have hqeq : q = 1 + 1 / (4 * (d : ℝ)) := by
    dsimp [q]
    field_simp
    ; ring
  have hqpos : 0 < q := by linarith
  have hK : 1 ≤ K := le_max_left _ _
  have hKpos : 0 < K := lt_of_lt_of_le (by norm_num) hK
  have hb : 1 ≤ 64 * q := by nlinarith [hq]
  have hbpos : 0 < 64 * q := lt_of_lt_of_le (by norm_num) hb
  have hmpos : 0 < m := by dsimp [m]; positivity
  have hNnonneg : 0 ≤ N := by dsimp [N]; positivity
  have hV : 1 ≤ V := le_max_left _ _
  have hVpos : 0 < V := lt_of_lt_of_le (by norm_num) hV
  have hCpos : 0 < C := by
    dsimp [C]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hKpos m)
      (Real.rpow_pos_of_pos hbpos N)) hVpos
  refine ⟨C, hCpos, ?_⟩
  intro R r hR hR1 hr hrr A B S f hcoef hH hweak hfNonneg
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0)
  let Qr : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder r hr (0, GKEK.Phase.mk 0 0)
  let Δ : ℝ := R - r
  let D : ℝ := Δ⁻¹ ^ 3 * r⁻¹ ^ 2
  have hΔ : 0 < Δ := sub_pos.mpr hrr
  have hΔ1 : Δ ≤ 1 := by dsimp [Δ]; linarith
  have hr1 : r ≤ 1 := le_trans (le_of_lt hrr) hR1
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hΔinv : 1 ≤ Δ⁻¹ := (one_le_inv₀ hΔ).2 (by linarith)
  have hrInv : 1 ≤ r⁻¹ := (one_le_inv₀ hr).2 hr1
  have hDge : 1 ≤ D := by
    dsimp [D]
    have hD1 : 1 ≤ Δ⁻¹ ^ 3 := one_le_pow₀ hΔinv
    have hr2 : 1 ≤ r⁻¹ ^ 2 := one_le_pow₀ hrInv
    calc
      1 ≤ Δ⁻¹ ^ 3 := hD1
      _ ≤ Δ⁻¹ ^ 3 * r⁻¹ ^ 2 := by
        nlinarith [mul_nonneg (pow_nonneg (inv_nonneg.mpr hΔ.le) 3)
          (sub_nonneg.mpr hr2)]
  have hQRQunit : QR ⊆ Qunit := by
    exact moserCylinder_mono hR (by norm_num) hR1
  have hQrQR : Qr ⊆ QR := moserCylinder_mono hr hR (le_of_lt hrr)
  have hQunitFinite : volume Qunit < ⊤ := by
    simpa [Qunit] using moserCylinder_measure_lt_top (d := d) 1 (by norm_num) (by norm_num)
  have hQRfinite : volume QR < ⊤ := by
    exact lt_of_le_of_lt (measure_mono hQRQunit) hQunitFinite
  have hQRmeasure : volume QR ≤ volume Qunit := measure_mono hQRQunit
  have hQRmeasureReal : (volume QR).toReal ≤ (volume Qunit).toReal :=
    ENNReal.toReal_mono hQunitFinite.ne hQRmeasure
  have hrootBound : Real.sqrt (volume QR).toReal ≤ V := by
    exact (Real.sqrt_le_sqrt hQRmeasureReal).trans (le_max_right _ _)
  rcases hcoef with ⟨hlam, hlamΛ, hAmeas, hBmeas, hSameas, hell, hS⟩
  have hSglobal : MemLp S ⊤ volume := by
    change MemLp S ⊤ (volume.restrict Set.univ) at hS
    simpa using hS
  have hSClass : GKEK.EssentiallyBoundedOn volume Set.univ S := by
    change MemLp S ⊤ (volume.restrict Set.univ)
    simpa using hSglobal
  have hcoefReady : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S :=
    ⟨hlam, hlamΛ, hAmeas, hBmeas, hSameas, hell, hSClass⟩
  have hSQR : MemLp S ⊤ (volume.restrict QR) :=
    hSglobal.mono_measure (Measure.restrict_le_self)
  let L : ℝ := (eLpNorm S ⊤ (volume.restrict QR)).toReal
  have hL : 0 ≤ L := ENNReal.toReal_nonneg
  rcases hH with ⟨G, hfMem, hGMem, hgrad⟩
  have hHReady : GKEK.IsKineticCylinderH R hR (0, GKEK.Phase.mk 0 0) f :=
    ⟨G, hfMem, hGMem, hgrad⟩
  have hfMemQR : MemLp f 2 (volume.restrict QR) := by
    simpa [QR] using hfMem
  have hmuQR : (volume.restrict QR) Set.univ < ⊤ := by
    simpa using hQRfinite
  have hconstMem (a : ℝ) :
      MemLp (fun _ : ℝ × GKEK.Phase d => a) 2 (volume.restrict QR) := by
    rw [memLp_iff, eLpNorm_const' a (by norm_num) (by norm_num)]
    finiteness
  have hsourceNorm : 0 ≤ (eLpNorm S ⊤ (volume.restrict QR)).toReal := hL
  have hnormF : 0 ≤ (eLpNorm f 2 (volume.restrict QR)).toReal := ENNReal.toReal_nonneg
  have hinit (κ : ℝ) (hκ : 0 < κ) :
      MemLp (fun z => f z + L + κ) 2 (volume.restrict QR) ∧
        (eLpNorm (fun z => f z + L + κ) 2 (volume.restrict QR)).toReal ≤
          V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ) := by
    let a : ℝ := L + κ
    have hconst := hconstMem a
    have huMem : MemLp (fun z => f z + L + κ) 2 (volume.restrict QR) := by
      have hsum := hfMem.add hconst
      have heq : (fun z => f z + L + κ) = f + (fun _ => a) := by
        funext z
        dsimp [a]
        ring
      rw [heq]
      exact hsum
    have heq : (fun z => f z + L + κ) = f + (fun _ => a) := by
      funext z
      dsimp [a]
      ring
    have htriangle :
        eLpNorm (fun z => f z + L + κ) 2 (volume.restrict QR) ≤
          eLpNorm f 2 (volume.restrict QR) +
            eLpNorm (fun _ : ℝ × GKEK.Phase d => a) 2 (volume.restrict QR) := by
      rw [heq]
      exact eLpNorm_add_le (by norm_num)
    have hconstReal := moser_const_l2_toReal (volume.restrict QR) hmuQR a
    have hconstFinite :
        eLpNorm (fun _ : ℝ × GKEK.Phase d => a) 2 (volume.restrict QR) < ⊤ :=
      hconst.eLpNorm_lt_top
    have hinitReal :
        (eLpNorm (fun z => f z + L + κ) 2 (volume.restrict QR)).toReal ≤
          (eLpNorm f 2 (volume.restrict QR)).toReal + |a| *
            Real.sqrt (volume QR).toReal := by
      calc
        _ ≤ (eLpNorm f 2 (volume.restrict QR) +
            eLpNorm (fun _ : ℝ × GKEK.Phase d => a) 2 (volume.restrict QR)).toReal :=
          ENNReal.toReal_mono
            (ENNReal.add_lt_top.mpr ⟨hfMemQR.eLpNorm_lt_top, hconstFinite⟩).ne htriangle
        _ = (eLpNorm f 2 (volume.restrict QR)).toReal + |a| *
            Real.sqrt (volume QR).toReal := by
          rw [ENNReal.toReal_add hfMemQR.eLpNorm_lt_top.ne hconstFinite.ne, hconstReal]
          simp only [Measure.restrict_apply_univ]
    have ha : 0 ≤ a := by dsimp [a]; linarith
    refine ⟨huMem, ?_⟩
    have hroot := hrootBound
    have hmul : |a| * Real.sqrt (volume QR).toReal ≤ |a| * V :=
      mul_le_mul_of_nonneg_left hroot (abs_nonneg a)
    have hfactor :
        (eLpNorm f 2 (volume.restrict QR)).toReal + |a| * V ≤
          V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ) := by
      rw [abs_of_nonneg ha]
      dsimp [a]
      nlinarith [mul_nonneg (sub_nonneg.mpr hV) hnormF]
    calc
      _ ≤ (eLpNorm f 2 (volume.restrict QR)).toReal + |a| * Real.sqrt (volume QR).toReal :=
        hinitReal
      _ ≤ (eLpNorm f 2 (volume.restrict QR)).toReal + |a| * V := by
        nlinarith [hmul]
      _ ≤ V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ) := hfactor
  let s : ℕ → ℝ := fun n => r + Δ / (2 : ℝ) ^ n
  let Q : ℕ → Set (ℝ × GKEK.Phase d) := fun n =>
    GKEK.kineticCylinder (s n) (by positivity) (0, GKEK.Phase.mk 0 0)
  let w : ℕ → ℝ := fun n => (q⁻¹) ^ n
  let Cprime : ℕ → ℝ := fun n =>
    (1 + (s n - s (n + 1))⁻¹) *
      (1 + (s n - s (n + 1))⁻¹ ^ 2 +
        s n / ((s n - s (n + 1)) * (s (n + 1)) ^ 2) +
        1 / ((s n - s (n + 1)) * s (n + 1)))
  let factor : ℕ → ℝ := fun n =>
    Real.rpow (K * D) (w n) * Real.rpow (64 * q) ((n : ℝ) * w n)
  let prod : ℕ → ℝ := fun n => ∏ j ∈ Finset.range n, factor j
  have hspos (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hsr (n : ℕ) : r ≤ s n := by
    have hnonneg : 0 ≤ Δ / (2 : ℝ) ^ n := div_nonneg hΔ.le (by positivity)
    dsimp [s]
    linarith
  have hsR (n : ℕ) : s n ≤ R := by
    dsimp [s, Δ]
    have hpow : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hfrac : (R - r) / (2 : ℝ) ^ n ≤ R - r := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show 0 ≤ R - r by linarith))
        (sub_nonneg.mpr hpow)]
    linarith
  have hs1 (n : ℕ) : s n ≤ 1 := (hsR n).trans hR1
  have hs0 : s 0 = R := by
    dsimp [s, Δ]
    rw [pow_zero]
    simp
  have hgap (n : ℕ) : s n - s (n + 1) = Δ / (2 : ℝ) ^ (n + 1) := by
    dsimp [s]
    rw [pow_succ]
    field_simp
    ; ring
  have hgapPos (n : ℕ) : 0 < s n - s (n + 1) := by
    rw [hgap]
    exact div_pos hΔ (pow_pos (by norm_num) _)
  have hgap1 (n : ℕ) : s n - s (n + 1) ≤ 1 := by
    rw [hgap]
    have hden : 1 ≤ (2 : ℝ) ^ (n + 1) := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ (pow_pos (by norm_num) _)]
    nlinarith
  have hstepR (n : ℕ) : s (n + 1) < s n := by
    rw [← sub_pos, hgap]
    exact div_pos hΔ (pow_pos (by norm_num) _)
  have hqpow (n : ℕ) : 1 ≤ q ^ n := one_le_pow₀ hq.le
  have hCprime (n : ℕ) : Cprime n ≤ 64 * (64 : ℝ) ^ n * D := by
    have hc := moser_Cprime_bound (outer := s n) (inner := s (n + 1))
      (gap := s n - s (n + 1)) (hgapPos n) (hgap1 n) hr hr1
      (hsr (n + 1)) (by positivity) (hs1 n)
    calc
      Cprime n ≤ 8 * (s n - s (n + 1))⁻¹ ^ 3 * r⁻¹ ^ 2 := by
        simpa [Cprime] using hc
      _ ≤ 64 * (64 : ℝ) ^ n * D := by
        rw [hgap]
        simpa [D] using moser_gap_bound hΔ hr n
  have hsumW (n : ℕ) : ∑ j ∈ Finset.range n, w j ≤ m := by
    have h := (moser_weight_sum_bounds hd n).1
    simpa [w, q, m, hqeq] using h
  have hsumNW (n : ℕ) : ∑ j ∈ Finset.range n, (j : ℝ) * w j ≤ N := by
    have h := (moser_weight_sum_bounds hd n).2
    simpa [w, q, N, hqeq] using h
  have hprodBound (n : ℕ) : prod n ≤ Real.rpow K m * Real.rpow (64 * q) N *
      Real.rpow D m := by
    have hKD : 1 ≤ K * D := by
      exact one_le_mul_of_one_le_of_one_le hK hDge
    have hprod := moser_product_le q K D m N hKD hb n (hsumW n) (hsumNW n)
    calc
      prod n ≤ Real.rpow (K * D) m * Real.rpow (64 * q) N := by
        simpa [prod, factor, w] using hprod
      _ = Real.rpow K m * Real.rpow (64 * q) N * Real.rpow D m := by
        have hmul : Real.rpow (K * D) m = Real.rpow K m * Real.rpow D m :=
          Real.mul_rpow hKpos.le hDpos.le
        calc
          _ = (Real.rpow K m * Real.rpow D m) * Real.rpow (64 * q) N :=
            congrArg (fun x => x * Real.rpow (64 * q) N) hmul
          _ = _ := by ring
  have hQrSub (n : ℕ) : Qr ⊆ Q n := by
    exact moserCylinder_mono hr (hspos n) (hsr n)
  have hQrMem (κ : ℝ) (hκ : 0 < κ) :
      MemLp (fun z => f z + L + κ) 2 (volume.restrict Qr) := by
    exact (hinit κ hκ).1.mono_measure (Measure.restrict_mono_set volume hQrQR)
  have haeκ (κ : ℝ) (hκ : 0 < κ) :
      ∀ᵐ z ∂volume.restrict Qr,
        f z ≤ C * Real.rpow D m *
          ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ) := by
    let u : ℝ × GKEK.Phase d → ℝ := fun z => f z + L + κ
    have huMem := (hinit κ hκ).1
    let E0 : ℝ≥0∞ := eLpNorm u 2 (volume.restrict QR)
    have hE0 : E0 < ⊤ := by
      exact (hinit κ hκ).1.eLpNorm_lt_top
    have hbaseM : 0 < C * Real.rpow D m *
        ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ) := by
      have hsumnonneg : 0 ≤ (eLpNorm f 2 (volume.restrict QR)).toReal + L + κ := by
        positivity
      have hsump : 0 < (eLpNorm f 2 (volume.restrict QR)).toReal + L + κ := by linarith
      exact mul_pos (mul_pos hCpos (Real.rpow_pos_of_pos hDpos m)) hsump
    have hiter : ∀ n : ℕ,
        MemLp u (ENNReal.ofReal (2 * q ^ n)) (volume.restrict (Q n)) ∧
          eLpNorm u (ENNReal.ofReal (2 * q ^ n)) (volume.restrict (Q n)) ≤
            ENNReal.ofReal (prod n) * E0 := by
      intro n
      induction n with
      | zero =>
          have hmem0 : MemLp u 2 (volume.restrict QR) := by
            simpa [u] using huMem
          constructor
          · simpa [Q, hs0] using hmem0
          · simp [Q, QR, hs0, E0, prod, factor]
      | succ n ih =>
          have hgain := hPower R (s (n + 1)) (s n) hR hR1 (hspos (n + 1))
            (hstepR n) (hsR n) A B S f hcoefReady hHReady hweak hfNonneg
          have hgain' := hgain κ hκ (q ^ n) (by exact hqpow n) ih.1
          have hstepExact : eLpNorm u (ENNReal.ofReal (2 * q * q ^ n))
              (volume.restrict (Q (n + 1))) ≤
            ENNReal.ofReal (Real.rpow (Cgain * (1 + q ^ n) * Cprime n)
              ((q ^ n)⁻¹)) * eLpNorm u (ENNReal.ofReal (2 * q ^ n))
                (volume.restrict (Q n)) := by
            simpa [u, Q, q, Cprime, one_div] using hgain'
          have hexp : 2 * q * q ^ n = 2 * q ^ (n + 1) := by
            rw [pow_succ]
            ring
          have hstep : eLpNorm u (ENNReal.ofReal (2 * q ^ (n + 1)))
              (volume.restrict (Q (n + 1))) ≤
            ENNReal.ofReal (Real.rpow (Cgain * (1 + q ^ n) * Cprime n)
              ((q ^ n)⁻¹)) * eLpNorm u (ENNReal.ofReal (2 * q ^ n))
                (volume.restrict (Q n)) := by
            simpa [hexp] using hstepExact
          have hCpnonneg : 0 ≤ Cprime n := by
            have hgn := hgapPos n
            have hsn := hspos n
            have hsn1 := hspos (n + 1)
            dsimp [Cprime]
            positivity
          have hbase : Cgain * (1 + q ^ n) * Cprime n ≤
              K * D * (64 * q) ^ n := by
            have hpplus : 1 + q ^ n ≤ 2 * q ^ n := by linarith [hqpow n]
            calc
              Cgain * (1 + q ^ n) * Cprime n ≤
                  Cgain * (2 * q ^ n) * (64 * (64 : ℝ) ^ n * D) := by
                    calc
                      _ ≤ (Cgain * (2 * q ^ n)) * Cprime n := by
                        exact mul_le_mul_of_nonneg_right
                          (mul_le_mul_of_nonneg_left hpplus hCgain.le) hCpnonneg
                      _ ≤ (Cgain * (2 * q ^ n)) * (64 * (64 : ℝ) ^ n * D) :=
                        mul_le_mul_of_nonneg_left (hCprime n)
                          (mul_nonneg hCgain.le (by positivity))
              _ = 128 * Cgain * D * (64 * q) ^ n := by
                    calc
                      _ = 128 * Cgain * D * ((q ^ n) * (64 : ℝ) ^ n) := by ring
                      _ = 128 * Cgain * D * (q * 64) ^ n := by rw [← mul_pow]
                      _ = 128 * Cgain * D * (64 * q) ^ n := by rw [mul_comm q 64]
              _ ≤ K * D * (64 * q) ^ n := by
                    calc
                      _ = (128 * Cgain) * (D * (64 * q) ^ n) := by ring
                      _ ≤ K * (D * (64 * q) ^ n) :=
                        mul_le_mul_of_nonneg_right (le_max_right 1 (128 * Cgain))
                          (mul_nonneg hDpos.le (pow_nonneg hbpos.le n))
                      _ = _ := by ring
          have hfactor :
              Real.rpow (Cgain * (1 + q ^ n) * Cprime n) ((q ^ n)⁻¹) ≤ factor n := by
            have hw : 0 ≤ (q ^ n)⁻¹ := by positivity
            calc
              _ ≤ Real.rpow (K * D * (64 * q) ^ n) ((q ^ n)⁻¹) :=
                Real.rpow_le_rpow
                  (mul_nonneg (mul_nonneg hCgain.le (by positivity)) hCpnonneg)
                  hbase hw
              _ = factor n := by
                have hwEq : (q ^ n)⁻¹ = w n := by simp [w, inv_pow]
                have hpower : Real.rpow ((64 * q) ^ n) ((q ^ n)⁻¹) =
                    Real.rpow (64 * q) ((n : ℝ) * w n) := by
                  calc
                    _ = Real.rpow (Real.rpow (64 * q) (n : ℝ)) ((q ^ n)⁻¹) := by
                      exact congrArg (fun x : ℝ => Real.rpow x ((q ^ n)⁻¹))
                        (Real.rpow_natCast (64 * q) n).symm
                    _ = Real.rpow (64 * q) ((n : ℝ) * ((q ^ n)⁻¹)) :=
                      (Real.rpow_mul hbpos.le (n : ℝ) ((q ^ n)⁻¹)).symm
                    _ = _ := by congr 1; rw [hwEq]
                calc
                  _ = Real.rpow (K * D) ((q ^ n)⁻¹) *
                      Real.rpow ((64 * q) ^ n) ((q ^ n)⁻¹) :=
                    Real.mul_rpow (mul_nonneg hKpos.le hDpos.le)
                      (pow_nonneg hbpos.le n)
                  _ = factor n := by rw [hpower, hwEq]
          have hstepBound :
              eLpNorm u (ENNReal.ofReal (2 * q ^ (n + 1)))
                (volume.restrict (Q (n + 1))) ≤
              ENNReal.ofReal (factor n) *
                eLpNorm u (ENNReal.ofReal (2 * q ^ n)) (volume.restrict (Q n)) := by
            exact (hstep.trans (mul_le_mul (ENNReal.ofReal_le_ofReal hfactor) le_rfl
              (by positivity) (by positivity)))
          have hboundNext :
              eLpNorm u (ENNReal.ofReal (2 * q ^ (n + 1)))
                (volume.restrict (Q (n + 1))) ≤ ENNReal.ofReal (prod (n + 1)) * E0 := by
            calc
              _ ≤ ENNReal.ofReal (factor n) *
                  eLpNorm u (ENNReal.ofReal (2 * q ^ n)) (volume.restrict (Q n)) := hstepBound
              _ ≤ ENNReal.ofReal (factor n) * (ENNReal.ofReal (prod n) * E0) :=
                mul_le_mul_of_nonneg_left ih.2 (by positivity)
              _ = ENNReal.ofReal (prod (n + 1)) * E0 := by
                have hprodSucc : prod (n + 1) = prod n * factor n := by
                  dsimp [prod]
                  exact Finset.prod_range_succ factor n
                have hprodNonneg : 0 ≤ prod n := by
                  dsimp [prod, factor]
                  positivity
                rw [hprodSucc, ENNReal.ofReal_mul hprodNonneg]
                ac_rfl
          have hmemNext :
              MemLp u (ENNReal.ofReal (2 * q ^ (n + 1)))
                (volume.restrict (Q (n + 1))) := by
            rw [memLp_iff]
            exact lt_of_le_of_lt hboundNext
              (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE0)
          exact ⟨hmemNext, hboundNext⟩
    have hLpBound (n : ℕ) :
        eLpNorm u (ENNReal.ofReal (2 * q ^ n)) (volume.restrict Qr) ≤
          ENNReal.ofReal (C * Real.rpow D m *
            ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) := by
      have hnorm := (eLpNorm_mono_measure u (Measure.restrict_mono_set volume (hQrSub n))).trans
        (hiter n).2
      have hinitBound : E0 ≤ ENNReal.ofReal
          (V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) := by
        have hinitRealBound : E0.toReal ≤
            V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ) :=
          (hinit κ hκ).2
        calc
          E0 = ENNReal.ofReal E0.toReal := (ENNReal.ofReal_toReal hE0.ne).symm
          _ ≤ ENNReal.ofReal
              (V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) :=
            ENNReal.ofReal_le_ofReal hinitRealBound
      calc
        _ ≤ ENNReal.ofReal (prod n) * E0 := hnorm
        _ ≤ ENNReal.ofReal
            (Real.rpow K m * Real.rpow (64 * q) N * Real.rpow D m) *
            ENNReal.ofReal (V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) := by
              exact mul_le_mul (ENNReal.ofReal_le_ofReal (hprodBound n)) hinitBound
                bot_le bot_le
        _ = ENNReal.ofReal
            (C * Real.rpow D m * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) := by
              have hcoeff : 0 ≤ Real.rpow K m * Real.rpow (64 * q) N * Real.rpow D m := by
                exact mul_nonneg
                  (mul_nonneg (Real.rpow_nonneg (le_trans (by norm_num) hK) m)
                    (Real.rpow_nonneg hbpos.le N))
                  (Real.rpow_nonneg hDpos.le m)
              calc
                _ = ENNReal.ofReal ((Real.rpow K m * Real.rpow (64 * q) N *
                    Real.rpow D m) *
                    (V * ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ))) :=
                  (ENNReal.ofReal_mul hcoeff).symm
                _ = ENNReal.ofReal
                    (C * Real.rpow D m *
                      ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) := by
                  congr 1
                  dsimp [C]
                  ring
    have hUniform : ∀ n : ℕ,
        eLpNorm u (ENNReal.ofReal (2 * q ^ n)) (volume.restrict Qr) ≤
          ENNReal.ofReal (C * Real.rpow D m *
            ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) := hLpBound
    have haeU := moser_ae_bound_of_eLpNorm_bounds (volume.restrict Qr) u q
      (C * Real.rpow D m *
        ((eLpNorm f 2 (volume.restrict QR)).toReal + L + κ)) hq hbaseM
      ((hinit κ hκ).1.mono_measure (Measure.restrict_mono_set volume hQrQR)) hUniform
    filter_upwards [haeU] with z hz
    have hfu : f z ≤ u z := by
      dsimp [u]
      linarith [hL, hκ]
    exact hfu.trans (le_trans (le_abs_self (u z)) hz)
  have hκae (n : ℕ) :
      ∀ᵐ z ∂volume.restrict Qr,
        f z ≤ C * Real.rpow D m *
          ((eLpNorm f 2 (volume.restrict QR)).toReal + L + 1 / (n + 1)) :=
    haeκ (1 / (n + 1)) (by positivity)
  have haeall : ∀ᵐ z ∂volume.restrict Qr, ∀ n : ℕ,
      f z ≤ C * Real.rpow D m *
        ((eLpNorm f 2 (volume.restrict QR)).toReal + L + 1 / (n + 1)) := by
    rw [ae_all_iff]
    exact hκae
  filter_upwards [haeall] with z hz
  have hκtendsto : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hboundTendsto : Tendsto
      (fun n : ℕ => C * Real.rpow D m *
        ((eLpNorm f 2 (volume.restrict QR)).toReal + L + 1 / (n + 1)))
      atTop (𝓝 (C * Real.rpow D m *
        ((eLpNorm f 2 (volume.restrict QR)).toReal + L))) := by
    have hsumT : Tendsto
        (fun n : ℕ => (eLpNorm f 2 (volume.restrict QR)).toReal + L + 1 / (n + 1))
        atTop (𝓝 ((eLpNorm f 2 (volume.restrict QR)).toReal + L)) := by
      simpa using (tendsto_const_nhds.add hκtendsto)
    simpa using (tendsto_const_nhds.mul hsumT)
  have hfinal := ge_of_tendsto' hboundTendsto (fun n => hz n)
  simpa [D, m, L] using hfinal

end GKEK.Internal.Regularity

end
