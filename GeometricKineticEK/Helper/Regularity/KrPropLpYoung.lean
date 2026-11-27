/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrEqFubiniInv
public import TauCeti.MeasureTheory.Integral.SchurTest

/-! # Young's inequality for the kinetic group -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal ContDiff

namespace GKEK.Internal.Regularity

private theorem continuousPhaseMk {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous (fun x => WithLp.toLp 2 x)
  exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)

@[fun_prop]
private theorem continuousPhaseQ {d : ℕ} : Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
  exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))

@[fun_prop]
private theorem continuousPhaseP {d : ℕ} : Continuous (GKEK.Phase.p (d := d)) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
  exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 (GKEK.Pos d) (GKEK.Pos d))

private theorem continuousKolmogorovMul {d : ℕ} :
    Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul x.1 x.2) := by
  have ht : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.1 + x.2.1) := by fun_prop
  have hq : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) := by
    fun_prop
  have hp : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.p + x.2.2.p) := by fun_prop
  have hphase : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => GKEK.Phase.mk
      (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) (x.1.2.p + x.2.2.p)) :=
    continuousPhaseMk.comp (hq.prodMk hp)
  change Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (x.1.1 + x.2.1,
    GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
      (x.1.2.p + x.2.2.p)))
  exact ht.prodMk hphase

private theorem measurableKolmogorovInvMul {d : ℕ} :
    Measurable (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv x.2) x.1) := by
  have hInv : ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) :=
    (groupJacobians (d := d) (0, GKEK.Phase.mk 0 0)).2.2.2.2.2.1
  have hInvCont : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovInv x.2) := hInv.continuous.comp continuous_snd
  have hPair : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      (GKEK.kolmogorovInv x.2, x.1)) :=
    hInvCont.prodMk continuous_fst
  exact (continuousKolmogorovMul.comp hPair).measurable

private theorem kolmogorovInvMulMeasurePreserving {d : ℕ} (z : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun z' : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) volume volume := by
  classical
  have hf : Measurable (fun z' : ℝ × GKEK.Phase d =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) := by
    have hInv : ContDiff ℝ ∞ (GKEK.kolmogorovInv (d := d)) :=
      (groupJacobians (d := d) (0, GKEK.Phase.mk 0 0)).2.2.2.2.2.1
    have hRight : ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d =>
        GKEK.kolmogorovMul y z) := (groupJacobians z).2.2.2.2.1
    exact (hRight.comp hInv).continuous.measurable
  refine ⟨hf, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs]
  let u : ℝ × GKEK.Phase d → ℝ≥0∞ := s.indicator fun _ => 1
  have hu : Measurable u := measurable_const.indicator hs
  have h := (fubiniInv (d := d) u hu).2 z
  have hleft : (∫⁻ y, u (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ∂volume) =
      volume ((fun y : ℝ × GKEK.Phase d =>
        GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ⁻¹' s) := by
    rw [show (fun y : ℝ × GKEK.Phase d =>
      u (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z)) =
        (((fun y : ℝ × GKEK.Phase d =>
          GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z) ⁻¹' s).indicator fun _ => 1) by
          funext y
          simp [u, Set.indicator]]
    simp [hs.preimage hf]
  have hright : (∫⁻ y, u y ∂volume) = volume s := by
    simp [u, hs]
  rw [hleft, hright] at h
  exact h

/-- The young step in the proof of the whole-space gain of integrability: Young's convolution
inequality on the Kolmogorov group, including the endpoint `p = 2`. -/
theorem kineticYoungInequality {d : ℕ} (p q : ℝ) (hp : 2 ≤ p)
    (hqrel : 1 + 1 / p = 1 / q + 1 / 2)
    (k h : ℝ × GKEK.Phase d → ℝ)
    (hk : MemLp k (ENNReal.ofReal q) volume) (hh : MemLp h 2 volume) :
    ∃ c : ℝ × GKEK.Phase d → ℝ,
      MemLp c (ENNReal.ofReal p) volume ∧
      (∀ᵐ z ∂volume,
        ∃ hInt : Integrable
          (fun z' => k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z') volume,
          c z = GKEK.Internal.Regularity.groupConvolution k h z hInt) ∧
      eLpNorm c (ENNReal.ofReal p) volume ≤
        eLpNorm k (ENNReal.ofReal q) volume * eLpNorm h 2 volume := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hqrecip : 1 / q = 1 / 2 + 1 / p := by linarith [hqrel]
  have hq0 : 0 < q := by
    have : 0 < 1 / q := by rw [hqrecip]; positivity
    exact (one_div_pos.mp this)
  have hq1 : 1 ≤ q := by
    apply (one_div_le_one_div hq0 zero_lt_one).mp
    have hpInv : 1 / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp
    rw [hqrecip]
    linarith
  let k₀ : ℝ × GKEK.Phase d → ℝ := hk.aestronglyMeasurable.mk k
  let h₀ : ℝ × GKEK.Phase d → ℝ := hh.aestronglyMeasurable.mk h
  have hk₀meas : Measurable k₀ := hk.aestronglyMeasurable.measurable_mk
  have hh₀meas : Measurable h₀ := hh.aestronglyMeasurable.measurable_mk
  have hk₀ae : k =ᵐ[volume] k₀ := hk.aestronglyMeasurable.ae_eq_mk
  have hh₀ae : h =ᵐ[volume] h₀ := hh.aestronglyMeasurable.ae_eq_mk
  have hk₀mem : MemLp k₀ (ENNReal.ofReal q) volume := (memLp_congr_ae hk₀ae).1 hk
  have hh₀mem : MemLp h₀ 2 volume := (memLp_congr_ae hh₀ae).1 hh
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h₀ z' ∂volume
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z' => ‖h₀ z'‖ₑ
  let T : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ∫⁻ z', K z z' * g z' ∂volume
  let A : ℝ≥0∞ := ∫⁻ z, ‖k₀ z‖ₑ ^ q ∂volume
  let H : ℝ≥0∞ := ∫⁻ z, ‖h₀ z‖ₑ ^ (2 : ℝ) ∂volume
  have hmap : Measurable (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv x.2) x.1) := measurableKolmogorovInvMul
  have hKmeas : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk₀meas.comp hmap).eNorm
  have hgmeas : Measurable g := by
    dsimp [g]
    exact hh₀meas.eNorm
  have hTmeas : Measurable T := by
    dsimp [T]
    exact (hKmeas.mul (hgmeas.comp measurable_snd)).lintegral_prod_right'
  have hFmeas : Measurable (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv x.2) x.1) * h₀ x.2) := by
    exact (hk₀meas.comp hmap).mul (hh₀meas.comp measurable_snd)
  have hcMeas : AEStronglyMeasurable c volume := by
    change AEStronglyMeasurable (fun z => ∫ z',
      k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h₀ z' ∂volume) volume
    exact hFmeas.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hkpowMeas : Measurable (fun z => ‖k₀ z‖ₑ ^ q) := by fun_prop
  have hfub := fubiniInv (d := d) (fun z => ‖k₀ z‖ₑ ^ q) hkpowMeas
  have hArow : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ^ q ∂volume ≤ A := by
    filter_upwards with z
    dsimp [K, A]
    exact (hfub.2 z).le
  have hAcol : ∀ᵐ z' ∂volume, ∫⁻ z, K z z' ^ q ∂volume ≤ A := by
    filter_upwards with z'
    dsimp [K, A]
    exact (hfub.1 z').le
  have hYoung := TauCeti.lintegral_rpow_lintegral_mul_le_of_inv_add_inv_eq
    (k := K) (g := g) (μ := volume) (ν := volume)
    (hk := hKmeas.aemeasurable) (hg := hgmeas.aemeasurable)
    (p := (2 : ℝ)) (q := p) (r := q)
    (hp := (by norm_num : 1 ≤ (2 : ℝ))) (hpq := hp)
    (hr := by simpa [one_div, add_comm] using hqrel.symm)
    hArow hAcol
  have hpoint : ∀ z, ‖c z‖ₑ ≤ T z := by
    intro z
    calc
      ‖c z‖ₑ ≤ ∫⁻ z', ‖k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h₀ z'‖ₑ ∂volume :=
        eNorm_integral_le_lintegral_eNorm _
      _ = T z := by simp [T, K, g, eNorm_mul]
  have hqE0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqEtop : ENNReal.ofReal q ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hpE0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hpEtop : ENNReal.ofReal p ≠ (∞ : ℝ≥0∞) := ENNReal.ofReal_ne_top
  have hA_lt : A < (∞ : ℝ≥0∞) := by
    simpa [A, ENNReal.toReal_ofReal hq0.le] using
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hqE0 hqEtop
        hk₀mem.eLpNorm_lt_top)
  have hTwoNeZero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hTwoNeTop : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := by norm_num
  have hH_lt : H < (∞ : ℝ≥0∞) := by
    simpa [H] using
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hTwoNeZero hTwoNeTop
        hh₀mem.eLpNorm_lt_top)
  have hkFormula : eLpNorm k₀ (ENNReal.ofReal q) volume = A ^ (1 / q) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hqE0 hqEtop hk₀mem.aestronglyMeasurable]
    simp [A, ENNReal.toReal_ofReal hq0.le]
  have hhFormula : eLpNorm h₀ 2 volume = H ^ (1 / (2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞)) hh₀mem.aestronglyMeasurable]
    rw [show ENNReal.toReal (2 : ℝ≥0∞) = (2 : ℝ) by norm_num]
  have hFactor_lt :
      A ^ (p * (1 - (2 : ℝ)⁻¹)) * A * H ^ (p / 2) < (∞ : ℝ≥0∞) := by
    apply ENNReal.mul_lt_top
    · apply ENNReal.mul_lt_top
      · apply ENNReal.rpow_lt_top_of_nonneg
        · positivity
        · exact ne_of_lt hA_lt
      · exact hA_lt
    · apply ENNReal.rpow_lt_top_of_nonneg
      · positivity
      · exact ne_of_lt hH_lt
  have hYoungBound :
      (∫⁻ z, T z ^ p ∂volume) ≤
        A ^ (p * (1 - (2 : ℝ)⁻¹)) * A * H ^ (p / 2) := by
    simpa [T, g, H] using hYoung
  have hTpow_lt : (∫⁻ z, T z ^ p ∂volume) < (∞ : ℝ≥0∞) :=
    lt_of_le_of_lt hYoungBound hFactor_lt
  have hTpow_ae : ∀ᵐ z ∂volume, T z ^ p < (∞ : ℝ≥0∞) :=
    ae_lt_top' (hTmeas.pow_const p).aemeasurable (ne_of_lt hTpow_lt)
  have hT_lt : ∀ᵐ z ∂volume, T z < (∞ : ℝ≥0∞) :=
    hTpow_ae.mono fun z hz => (ENNReal.rpow_lt_top_iff_of_pos hp0).1 hz
  have hRootFactor :
      (A ^ (p * (1 - (2 : ℝ)⁻¹)) * A * H ^ (p / 2)) ^ (1 / p) =
        A ^ (1 / q) * H ^ (1 / (2 : ℝ)) := by
    have hAexp : p * (1 - (2 : ℝ)⁻¹) = p / 2 := by ring
    have hAroot : (p / 2 + 1) * (1 / p) = 1 / q := by
      rw [hqrecip]
      field_simp
    have hHroot : (p / 2) * (1 / p) = (1 / (2 : ℝ)) := by
      field_simp
    have hAcombine : A ^ (p / 2) * A = A ^ (p / 2 + 1) := by
      calc
        A ^ (p / 2) * A = A ^ (p / 2) * A ^ (1 : ℝ) := by simp
        _ = A ^ (p / 2 + 1) := by
          rw [ENNReal.rpow_add_of_nonneg]
          · positivity
          · norm_num
    rw [hAexp, hAcombine, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hAroot, hHroot]
  have hTnorm : eLpNorm T (ENNReal.ofReal p) volume ≤
      eLpNorm k₀ (ENNReal.ofReal q) volume * eLpNorm h₀ 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpE0 hpEtop hTmeas.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hp0.le, eNorm_eq_self]
    calc
      (∫⁻ z, T z ^ p ∂volume) ^ (1 / p) ≤
          (A ^ (p * (1 - (2 : ℝ)⁻¹)) * A * H ^ (p / 2)) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hYoungBound (by positivity)
      _ = A ^ (1 / q) * H ^ (1 / 2) := hRootFactor
      _ = eLpNorm k₀ (ENNReal.ofReal q) volume * eLpNorm h₀ 2 volume := by
        rw [← hkFormula, ← hhFormula]
  have hcNorm : eLpNorm c (ENNReal.ofReal p) volume ≤
      eLpNorm k₀ (ENNReal.ofReal q) volume * eLpNorm h₀ 2 volume := by
    calc
      eLpNorm c (ENNReal.ofReal p) volume ≤ eLpNorm T (ENNReal.ofReal p) volume :=
        eLpNorm_mono_eNorm_ae hcMeas (Filter.Eventually.of_forall hpoint)
      _ ≤ _ := hTnorm
  have hRepEq (z : ℝ × GKEK.Phase d) :
      (fun z' => k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z') =ᵐ[volume]
        (fun z' => k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h₀ z') := by
    have hkcomp :
        (fun z' => k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) =ᵐ[volume]
          (fun z' => k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) := by
      exact (kolmogorovInvMulMeasurePreserving z).quasiMeasurePreserving.ae_eq_comp hk₀ae
    exact hkcomp.mul hh₀ae
  have hRepInt : ∀ᵐ z ∂volume,
      Integrable
        (fun z' => k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h₀ z') volume := by
    filter_upwards [hT_lt] with z hz
    have hsec : AEStronglyMeasurable
        (fun z' => k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h₀ z') volume := by
      exact (hFmeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    apply memLp_one_iff_integrable.mp
    rw [memLp_iff, eLpNorm_one_eq_lintegral_eNorm hsec]
    change (∫⁻ z',
      ‖k₀ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h₀ z'‖ₑ ∂volume) <
        (∞ : ℝ≥0∞)
    simpa [T, K, g, eNorm_mul] using hz
  have hOrigInt : ∀ᵐ z ∂volume,
      Integrable
        (fun z' => k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z') volume := by
    filter_upwards [hRepInt] with z hz
    exact hz.congr (hRepEq z).symm
  have hcNormActual : eLpNorm c (ENNReal.ofReal p) volume ≤
      eLpNorm k (ENNReal.ofReal q) volume * eLpNorm h 2 volume := by
    calc
      eLpNorm c (ENNReal.ofReal p) volume ≤
          eLpNorm k₀ (ENNReal.ofReal q) volume * eLpNorm h₀ 2 volume := hcNorm
      _ = eLpNorm k (ENNReal.ofReal q) volume * eLpNorm h 2 volume := by
        rw [eLpNorm_congr_ae hk₀ae, eLpNorm_congr_ae hh₀ae]
  refine ⟨c, ?_, ?_, hcNormActual⟩
  · rw [memLp_iff]
    exact hcNormActual.trans_lt
      (ENNReal.mul_lt_top hk.eLpNorm_lt_top hh.eLpNorm_lt_top)
  · filter_upwards [hOrigInt] with z hz
    refine ⟨hz, ?_⟩
    change c z = ∫ z',
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
    dsimp [c]
    exact (integral_congr_ae (hRepEq z)).symm

end GKEK.Internal.Regularity

end
