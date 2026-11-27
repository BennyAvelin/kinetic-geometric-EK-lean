/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropEECoerciveLimit.CenteredKineticCylinderMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Removing the terminal taper from the coercive estimate -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

/-- The fixed-radius energy bound follows by removing the terminal taper through dominated
convergence (the coercive limit step in the proof of the kinetic energy estimate). -/
theorem energy_remove_terminal_taper {d : ℕ} {r R lam K : ℝ} (hr : 0 < r)
    (hrR : r < R) (hlam : 0 < lam) {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    {χ : ℝ × GKEK.Phase d → ℝ} :
    let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
    let Qr := GKEK.kineticCylinder r hr z₀
    let QR := GKEK.kineticCylinder R (lt_trans hr hrR) z₀
    MemLp G 2 (volume.restrict QR) → Continuous χ →
      (∀ z, 0 ≤ χ z ∧ χ z ≤ 1) → (∀ z ∈ Qr, χ z = 1) →
      (∀ σ : ℝ, 0 < σ → σ < R ^ 2 / 4 →
        ∃ η : ℝ → ℝ, Continuous η ∧ (∀ t, 0 ≤ η t ∧ η t ≤ 1) ∧
          (∀ t ≤ -2 * σ, η t = 1) ∧
          (lam / 2) * (∫ z in QR, (η z.1 * χ z) ^ 2 * ‖G z‖ ^ 2 ∂volume) ≤ K) →
      (lam / 2) * (∫ z in Qr, ‖G z‖ ^ 2 ∂volume) ≤ K := by
  dsimp only
  intro hG hχ hχrange hχone htaper
  let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Qr : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder r hr z₀
  let QR : Set (ℝ × GKEK.Phase d) :=
    GKEK.kineticCylinder R (lt_trans hr hrR) z₀
  let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict QR
  let N : ℝ × GKEK.Phase d → ℝ := fun z => ‖G z‖ ^ 2
  let σ : ℕ → ℝ := fun n => (R ^ 2 / 8) / (n + 1 : ℝ)
  have hR : 0 < R := lt_trans hr hrR
  have hR2 : 0 < R ^ 2 := by positivity
  have hphaseq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))
  have hphasep : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))
  have hqnorm : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖) := by
    have hq : Continuous (fun z : ℝ × GKEK.Phase d =>
        z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p) :=
      ((hphaseq.comp continuous_snd).sub continuous_const).sub
        ((continuous_fst.sub continuous_const).smul continuous_const)
    exact hq.norm
  have hpnorm : Continuous (fun z : ℝ × GKEK.Phase d =>
      ‖z.2.p - z₀.2.p‖) := by
    exact (hphasep.comp continuous_snd).sub continuous_const |>.norm
  have hσpos : ∀ n, 0 < σ n := by
    intro n
    dsimp [σ]
    positivity
  have hσlt : ∀ n, σ n < R ^ 2 / 4 := by
    intro n
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      exact_mod_cast (show 1 ≤ n + 1 by omega)
    dsimp [σ]
    have hden : 0 < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hden]
    nlinarith [hR2]
  have hσtendsto : Filter.Tendsto σ Filter.atTop (nhds 0) := by
    refine Filter.Tendsto.congr' ?_
      ((tendsto_const_div_atTop_nhds_zero_nat (R ^ 2 / 8)).comp
        (Filter.tendsto_add_atTop_nat 1))
    filter_upwards with n
    simp [σ, Function.comp_apply, Nat.cast_add]
  let η : ℕ → ℝ → ℝ := fun n => Classical.choose (htaper (σ n) (hσpos n) (hσlt n))
  have hηprops (n : ℕ) :
      Continuous (η n) ∧ (∀ t, 0 ≤ η n t ∧ η n t ≤ 1) ∧
        (∀ t ≤ -2 * σ n, η n t = 1) ∧
        (lam / 2) * (∫ z in QR, (η n z.1 * χ z) ^ 2 * ‖G z‖ ^ 2 ∂volume) ≤ K :=
    Classical.choose_spec (htaper (σ n) (hσpos n) (hσlt n))
  have hNint : Integrable N μ := by
    exact hG.integrable_norm_pow (by norm_num)
  have hNnonneg : ∀ z, 0 ≤ N z := fun z => sq_nonneg _
  have hχsqle : ∀ z, χ z ^ 2 ≤ 1 := by
    intro z
    have h := hχrange z
    nlinarith [sq_nonneg (χ z)]
  have hLmeas : AEStronglyMeasurable (fun z => χ z ^ 2 * N z) μ := by
    have hcont : Continuous (fun z : ℝ × GKEK.Phase d => χ z ^ 2) := hχ.pow 2
    exact hcont.aestronglyMeasurable.mul hNint.aestronglyMeasurable
  have hLint : Integrable (fun z => χ z ^ 2 * N z) μ := by
    apply hNint.mono' hLmeas
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hNnonneg z))]
    calc
      χ z ^ 2 * N z ≤ 1 * N z :=
        mul_le_mul_of_nonneg_right (hχsqle z) (hNnonneg z)
      _ = N z := one_mul _
  have hFmeas : ∀ n, AEStronglyMeasurable
      (fun z => (η n z.1 * χ z) ^ 2 * N z) μ := by
    intro n
    have hwt : Continuous (fun z : ℝ × GKEK.Phase d => (η n z.1 * χ z) ^ 2) :=
      (((hηprops n).1.comp continuous_fst).mul hχ).pow 2
    exact hwt.aestronglyMeasurable.mul hNint.aestronglyMeasurable
  have hbound : ∀ n, ∀ᵐ z ∂μ, ‖(η n z.1 * χ z) ^ 2 * N z‖ ≤ N z := by
    intro n
    filter_upwards with z
    have hηn := (hηprops n).2.1 z.1
    have hχz := hχrange z
    have hw0 : 0 ≤ η n z.1 * χ z := mul_nonneg hηn.1 hχz.1
    have hw1 : η n z.1 * χ z ≤ 1 := by
      calc
        η n z.1 * χ z ≤ η n z.1 * 1 :=
          mul_le_mul_of_nonneg_left hχz.2 hηn.1
        _ = η n z.1 := by ring
        _ ≤ 1 := hηn.2
    have hw2 : (η n z.1 * χ z) ^ 2 ≤ 1 := by nlinarith
    calc
      ‖(η n z.1 * χ z) ^ 2 * N z‖ =
          (η n z.1 * χ z) ^ 2 * N z := by
            rw [Real.norm_eq_abs, abs_of_nonneg
              (mul_nonneg (sq_nonneg _) (hNnonneg z))]
      _ ≤ 1 * N z :=
        mul_le_mul_of_nonneg_right hw2 (hNnonneg z)
      _ = N z := one_mul _
  have hopenAE : ∀ᵐ z ∂μ, z.1 < 0 := by
    have hopenSet : IsOpen
        (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) := by
      dsimp [GKEK.kineticOpenCylinder]
      simp only [Set.ofPred_and]
      exact (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt hqnorm continuous_const).inter
            (isOpen_lt hpnorm continuous_const)))
    have hopen : ∀ᵐ z ∂volume.restrict
        (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀), z.1 < 0 := by
      filter_upwards [ae_restrict_mem hopenSet.measurableSet] with z hz
      dsimp [GKEK.kineticOpenCylinder] at hz
      exact hz.2.1
    have hcyl := centered_kinetic_cylinder_measure (d := d) R hR
    change volume.restrict (GKEK.kineticOpenCylinder R (lt_trans hr hrR) z₀) = μ ∧ _ at hcyl
    rw [← hcyl.1]
    exact hopen
  have hpointwise : ∀ᵐ z ∂μ,
      Filter.Tendsto (fun n => (η n z.1 * χ z) ^ 2 * N z) Filter.atTop
        (nhds (χ z ^ 2 * N z)) := by
    filter_upwards [hopenAE] with z hzt
    have hthreshold : 0 < -z.1 / 2 := by linarith
    have hev : ∀ᶠ n in Filter.atTop, σ n < -z.1 / 2 :=
      hσtendsto.eventually (Iio_mem_nhds hthreshold)
    have heq : ∀ᶠ n in Filter.atTop, η n z.1 = 1 := by
      filter_upwards [hev] with n hn
      apply (hηprops n).2.2.1
      linarith
    have hconst : Filter.Tendsto (fun _ : ℕ => χ z ^ 2 * N z) Filter.atTop
        (nhds (χ z ^ 2 * N z)) := tendsto_const_nhds
    refine Filter.Tendsto.congr' ?_ hconst
    filter_upwards [heq] with n hn
    simp [hn]
  have hlim : Filter.Tendsto
      (fun n => ∫ z in QR, (η n z.1 * χ z) ^ 2 * ‖G z‖ ^ 2 ∂volume) Filter.atTop
      (nhds (∫ z in QR, χ z ^ 2 * ‖G z‖ ^ 2 ∂volume)) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence N hFmeas hNint
      hbound hpointwise
    simpa [μ, N] using h
  have hscaled : Filter.Tendsto
      (fun n => (lam / 2) *
        (∫ z in QR, (η n z.1 * χ z) ^ 2 * ‖G z‖ ^ 2 ∂volume)) Filter.atTop
      (nhds ((lam / 2) * (∫ z in QR, χ z ^ 2 * ‖G z‖ ^ 2 ∂volume))) := by
    simpa using (tendsto_const_nhds.mul hlim)
  have houter : (lam / 2) *
      (∫ z in QR, χ z ^ 2 * ‖G z‖ ^ 2 ∂volume) ≤ K := by
    apply le_of_tendsto hscaled
    filter_upwards with n
    exact (hηprops n).2.2.2
  have hsubset : Qr ⊆ QR := by
    intro z hz
    dsimp [Qr, QR, z₀, GKEK.kineticCylinder, GKEK.Phase.mk] at hz ⊢
    have hr2R2 : r ^ 2 < R ^ 2 := by
      nlinarith [mul_pos (sub_pos.mpr hrR) (add_pos hR hr)]
    have hr3R3 : r ^ 3 < R ^ 3 := by
      have hfac : 0 < R ^ 2 + R * r + r ^ 2 := by positivity
      nlinarith [mul_pos (sub_pos.mpr hrR) hfac]
    exact ⟨by linarith, hz.2.1, by linarith, by linarith⟩
  have hinnerL : (∫ z in Qr, χ z ^ 2 * N z ∂volume) ≤
      ∫ z in QR, χ z ^ 2 * N z ∂volume := by
    apply setIntegral_mono_set hLint
    · exact Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (hNnonneg z)
    · exact hsubset.eventuallySubset
  have hinnerEq : (∫ z in Qr, χ z ^ 2 * N z ∂volume) =
      ∫ z in Qr, N z ∂volume := by
    have hQrMeas : MeasurableSet Qr := by
      dsimp [Qr, z₀, GKEK.kineticCylinder]
      simp only [Set.ofPred_and]
      exact (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          ((measurableSet_lt hqnorm.measurable measurable_const).inter
            (measurableSet_lt hpnorm.measurable measurable_const)))
    apply setIntegral_congr_fun hQrMeas
    intro z hz
    change χ z ^ 2 * N z = N z
    rw [hχone z hz]
    simp [N]
  have hlam0 : 0 ≤ lam / 2 := by positivity
  calc
    (lam / 2) * (∫ z in Qr, ‖G z‖ ^ 2 ∂volume) =
        (lam / 2) * (∫ z in Qr, χ z ^ 2 * N z ∂volume) := by
          rw [← hinnerEq]
    _ ≤ (lam / 2) * (∫ z in QR, χ z ^ 2 * ‖G z‖ ^ 2 ∂volume) :=
      mul_le_mul_of_nonneg_left hinnerL hlam0
    _ ≤ K := houter

end GKEK.Internal.Regularity
