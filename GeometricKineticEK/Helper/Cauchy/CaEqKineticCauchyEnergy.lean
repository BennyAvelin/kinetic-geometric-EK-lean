/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyLocalEnergy
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStripConstruction
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-! # Whole-space finite-strip kinetic Cauchy energy identity -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem kineticCauchyEnergyCutoffProfile :
    let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
    ContDiff ℝ ∞ χ₀ ∧ Antitone χ₀ ∧
      (∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1) ∧
      (∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1) ∧
      (∀ s, 2 ≤ s → χ₀ s = 0) := by
  dsimp only
  let χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  have hχsmooth : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hχmono : Antitone χ := by
    intro s t hst
    dsimp [χ]
    exact sub_le_sub_left
      (Real.smoothTransition.monotone (sub_le_sub_right hst 1)) _
  have hχrange : ∀ s, 0 ≤ s → 0 ≤ χ s ∧ χ s ≤ 1 := by
    intro s _
    constructor <;> dsimp [χ] <;>
      linarith [Real.smoothTransition.le_one (s - 1),
        Real.smoothTransition.nonneg (s - 1)]
  have hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ s = 1 := by
    intro s hs
    simp [χ, Real.smoothTransition.zero_of_nonpos, sub_nonpos.mpr hs.2]
  have hχzero : ∀ s, 2 ≤ s → χ s = 0 := by
    intro s hs
    have h : 1 ≤ s - 1 := by linarith
    simp [χ, Real.smoothTransition.one_of_one_le h]
  exact ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩

private theorem kineticCauchyEnergyMollifier {d : ℕ} :
    ∃ ϑ : Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1 := by
  let b : ContDiffBump (0 : Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : Pos d → ℝ := b.normed volume
  have hts : tsupport ϑ = Metric.closedBall (0 : Pos d) 1 := by
    rw [show ϑ = b.normed volume by rfl]
    rw [ContDiffBump.tsupport_normed_eq]
  refine ⟨ϑ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffBump.contDiff_normed b
  · exact ContDiffBump.hasCompactSupport_normed b
  · intro q
    exact ContDiffBump.nonneg_normed b q
  · intro q
    exact ContDiffBump.normed_neg b q
  · rw [hts]
  · exact ContDiffBump.integral_normed b

private theorem kineticCauchyEnergy_uniformIntegralLimit
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (a : α → ℝ)
    (ha : Integrable a μ) (F : ℕ → α → ℝ) (f : α → ℝ)
    (hFmeas : ∀ n, AEStronglyMeasurable (F n) μ)
    (hFbound : ∀ n x, |F n x| ≤ 1)
    (hFconv : UniformlyConverges F f) :
    Tendsto (fun n => ∫ x, a x * F n x ∂μ) atTop
      (𝓝 (∫ x, a x * f x ∂μ)) := by
  have hlim : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := by
    intro x
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hFconv δ hδ] with n hn
    simpa [Real.dist_eq] using hn x
  have hprodMeas : ∀ n, AEStronglyMeasurable (fun x => a x * F n x) μ :=
    fun n => ha.aestronglyMeasurable.mul (hFmeas n)
  have hlim' : ∀ᵐ x ∂μ,
      Tendsto (fun n => a x * F n x) atTop (𝓝 (a x * f x)) := by
    filter_upwards [] with x
    exact tendsto_const_nhds.mul (hlim x)
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ x ∂μ,
      ‖a x * F n x‖ ≤ ‖a x‖ := by
    filter_upwards [] with n
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    nlinarith [abs_nonneg (a x), hFbound n x]
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => ‖a x‖)
    (Filter.Eventually.of_forall hprodMeas)
    hbound
    ha.norm
    hlim'

/-- A quadratically confined potential gives a finite Gibbs measure. This is one of the
integrability inputs needed for equation (ca:eq:kinetic-cauchy-energy). -/
theorem kineticCauchyEnergyGibbsFinite {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hConf : QuadraticallyConfined U) : IsFiniteMeasure (GKEK.gibbs U ε) := by
  rcases hConf with ⟨c, C, hc, hC, hconf⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by dsimp [a]; positivity
  have haε : 0 < a / ε := div_pos ha hε
  let D : ℝ := Real.exp ((C + a) / ε)
  have hmajor : Integrable (fun x : Phase d => D * Real.exp (-(a / ε * ‖x‖))) volume := by
    simpa [D, mul_comm] using
      (TauCeti.integrable_exp_neg_mul_norm (volume : Measure (Phase d)) haε).const_mul D
  have hnormSq (x : Phase d) :
      ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [GKEK.Phase.q, GKEK.Phase.p]
  have hpoint (x : Phase d) :
      GKEK.gibbsDensity U ε x ≤ D * Real.exp (-(a / ε * ‖x‖)) := by
    have hham : a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      have hq := hconf x.q
      have hqa := mul_le_mul_of_nonneg_right (min_le_left c (1 / 2))
        (sq_nonneg ‖x.q‖)
      have hpa := mul_le_mul_of_nonneg_right (min_le_right c (1 / 2))
        (sq_nonneg ‖x.p‖)
      rw [hnormSq]
      dsimp [a]
      nlinarith [hq, hqa, hpa]
    have hsq : ‖x‖ ≤ ‖x‖ ^ 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1 / 2)]
    have harg : -GKEK.ham U x / ε ≤ (C + a) / ε - a / ε * ‖x‖ := by
      have hlow := div_le_div_of_nonneg_right hham hε.le
      have hsq' := mul_le_mul_of_nonneg_left hsq haε.le
      field_simp [ne_of_gt hε] at hlow hsq' ⊢
      nlinarith
    rw [GKEK.gibbsDensity]
    calc
      Real.exp (-GKEK.ham U x / ε) ≤
          Real.exp ((C + a) / ε - a / ε * ‖x‖) := Real.exp_le_exp.mpr harg
      _ = D * Real.exp (-(a / ε * ‖x‖)) := by
        rw [show (C + a) / ε - a / ε * ‖x‖ =
          (C + a) / ε + -(a / ε * ‖x‖) by ring, Real.exp_add]
  have hdenCont : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    have hq : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hp : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hLip.continuous.comp hq).add
        (((continuous_norm.comp hp).pow 2).div_const (2 : ℝ))
    exact Real.continuous_exp.comp ((continuous_neg.comp hham).div_const ε)
  have hden : Integrable (GKEK.gibbsDensity U ε) volume := by
    apply hmajor.mono' hdenCont.aestronglyMeasurable
    filter_upwards [] with x
    change |Real.exp (-GKEK.ham U x / ε)| ≤ D * Real.exp (-(a / ε * ‖x‖))
    rw [abs_of_pos (Real.exp_pos _)]
    exact hpoint x
  have hlin : ∫⁻ x, ENNReal.ofReal (GKEK.gibbsDensity U ε x) ∂volume < ⊤ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hden
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_lt_top
  refine ⟨?_⟩
  change (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))))
    Set.univ < ⊤
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  simpa [GKEK.gibbsDensity] using hlin

private theorem kineticCauchyEnergy_gibbsLeVolume {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

private theorem kineticCauchyEnergy_l2PairingBound {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hfLp : lpNorm f (2 : ℝ≥0∞) μ =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hgLp : lpNorm g (2 : ℝ≥0∞) μ =
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num
  calc
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f (2 : ℝ≥0∞) μ * lpNorm g (2 : ℝ≥0∞) μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
        (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

private theorem kineticCauchyEnergyAdjointZeroOutside {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (K : Set (Phase d))
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) (hχK : tsupport χ ⊆ K)
    (x : Phase d) (hx : x ∉ K) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hdata := kineticCauchyPhaseDifferentialData χ hχ
  have hqnot : x ∉ Function.support (fun y => GKEK.gradQ (fun z => χ z.2) (0, y)) := by
    intro hxq
    exact hx (hχK (hdata.1.2 hxq))
  have hpnot : x ∉ Function.support (fun y => GKEK.gradP (fun z => χ z.2) (0, y)) := by
    intro hxp
    exact hx (hχK (hdata.2.1.2 hxp))
  have hDnot : x ∉ Function.support (fun y => GKEK.lapP (fun z => χ z.2) (0, y)) := by
    intro hD
    exact hx (hχK (hdata.2.2.2 hD))
  have hq : GKEK.gradQ (fun z => χ z.2) (0, x) = 0 := by
    by_contra hn
    exact hqnot (Function.mem_support.mpr hn)
  have hp : GKEK.gradP (fun z => χ z.2) (0, x) = 0 := by
    by_contra hn
    exact hpnot (Function.mem_support.mpr hn)
  have hD : GKEK.lapP (fun z => χ z.2) (0, x) = 0 := by
    by_contra hn
    exact hDnot (Function.mem_support.mpr hn)
  simp [GKEK.adjOp, hq, hp, hD]

private theorem kineticCauchyEnergyTimePairingDCT {X : Type*} [MeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T s t : ℝ)
    (hs : 0 < s) (_hst : s < t) (ht : t ≤ T)
    (K : Set X) (a : ℝ × X → ℝ)
    (ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μx))
    (b : ℕ → X → ℝ) (bLimit : X → ℝ)
    (hbMeas : ∀ j, Measurable (b j)) (M : ℝ)
    (hbBound : ∀ j x, ‖b j x‖ ≤ M)
    (hpair : ∀ᵐ s ∂volume.restrict (Ioo 0 T),
      Tendsto (fun j => ∫ x in K, a (s, x) * b j x ∂μx) atTop
        (𝓝 (∫ x in K, a (s, x) * bLimit x ∂μx))) :
    Tendsto (fun j => ∫ s in Ioo s t, ∫ x in K, a (s, x) * b j x ∂μx ∂volume)
      atTop (𝓝 (∫ s in Ioo s t, ∫ x in K, a (s, x) * bLimit x ∂μx ∂volume)) := by
  let μK : Measure X := μx.restrict K
  let μtime : Measure ℝ := volume.restrict (Ioo s t)
  let μfull : Measure (ℝ × X) := (volume.restrict (Ioo 0 T)).prod μx
  let μprefix : Measure (ℝ × X) := μtime.prod μK
  have htime : Ioo s t ⊆ Ioo 0 T := by
    intro τ hτ
    exact ⟨lt_trans hs hτ.1, hτ.2.trans_le ht⟩
  have hμprefix : μprefix ≤ μfull := by
    dsimp [μprefix, μtime, μK, μfull]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime)
      Measure.restrict_le_self
  have hap : Integrable a μprefix := ha.mono_measure hμprefix
  let A : ℕ → ℝ × X → ℝ := fun j z => a z * b j z.2
  have hAmeas (j : ℕ) : AEStronglyMeasurable (A j) μprefix := by
    exact hap.aestronglyMeasurable.mul
      ((hbMeas j).comp measurable_snd).aestronglyMeasurable
  have hAint (j : ℕ) : Integrable (A j) μprefix := by
    apply (hap.norm.const_mul M).mono' (hAmeas j)
    filter_upwards with z
    dsimp [A]
    calc
      ‖a z * b j z.2‖ = ‖a z‖ * ‖b j z.2‖ := norm_mul _ _
      _ ≤ ‖a z‖ * M := mul_le_mul_of_nonneg_left (hbBound j z.2) (norm_nonneg _)
      _ = M * ‖a z‖ := by ring
  let g : ℕ → ℝ → ℝ := fun j s => ∫ x, A j (s, x) ∂μK
  have hgInt (j : ℕ) : Integrable (g j) μtime := by
    simpa [g, A, μprefix] using (hAint j).integral_prod_left
  have hgMeas : ∀ᶠ j in atTop, AEStronglyMeasurable (g j) μtime :=
    Eventually.of_forall fun j => (hgInt j).aestronglyMeasurable
  let normA : ℝ × X → ℝ := fun z => ‖a z‖
  have hnormAint : Integrable normA μprefix := hap.norm
  have hnormTime : Integrable (fun s => ∫ x, normA (s, x) ∂μK) μtime := by
    simpa [normA, μprefix] using hnormAint.integral_prod_left
  let bound : ℝ → ℝ := fun s => M * ∫ x, normA (s, x) ∂μK
  have hboundInt : Integrable bound μtime := by
    simpa [bound, mul_comm] using hnormTime.const_mul M
  have hgBound : ∀ᶠ j in atTop, ∀ᵐ s ∂μtime, ‖g j s‖ ≤ bound s := by
    filter_upwards with j
    filter_upwards [(hAint j).prod_right_ae, hnormAint.prod_right_ae] with s hAsec hNsec
    have hmaj : Integrable (fun x => ‖a (s, x)‖) μK := by
      simpa [normA] using hNsec
    have hscaled : Integrable (fun x => M * ‖a (s, x)‖) μK := hmaj.const_mul M
    have hle : ∀ᵐ x ∂μK, ‖a (s, x) * b j x‖ ≤ M * ‖a (s, x)‖ := by
      filter_upwards with x
      calc
        ‖a (s, x) * b j x‖ = ‖a (s, x)‖ * ‖b j x‖ := norm_mul _ _
        _ ≤ ‖a (s, x)‖ * M := mul_le_mul_of_nonneg_left (hbBound j x) (norm_nonneg _)
        _ = M * ‖a (s, x)‖ := by ring
    have hint : Integrable (fun x => a (s, x) * b j x) μK := by
      simpa [A] using hAsec
    calc
      ‖g j s‖ ≤ ∫ x, ‖a (s, x) * b j x‖ ∂μK := norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * ‖a (s, x)‖ ∂μK := integral_mono_ae hint.norm hscaled hle
      _ = bound s := by rw [integral_const_mul]
  have hpoint : ∀ᵐ s ∂μtime,
      Tendsto (fun j => g j s) atTop (𝓝 (∫ x in K, a (s, x) * bLimit x ∂μx)) := by
    have hpairTime := hpair.filter_mono (ae_mono (Measure.restrict_mono_set volume htime))
    filter_upwards [hpairTime] with s hps
    simpa [g, A, μK] using hps
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (bound := bound) hgMeas hgBound hboundInt hpoint
  have htarget : (∫ s in Ioo s t, ∫ x in K, a (s, x) * bLimit x ∂μx ∂volume) =
      ∫ s, (∫ x in K, a (s, x) * bLimit x ∂μx) ∂μtime := by rfl
  have hseq : (fun j => ∫ s in Ioo s t, ∫ x in K,
      a (s, x) * b j x ∂μx ∂volume) =ᶠ[atTop] (fun j => ∫ s, g j s ∂μtime) := by
    filter_upwards with j
    rfl
  rw [htarget]
  exact hDCT.congr' hseq.symm

private theorem kineticCauchyEnergyStripBounded {d : ℕ}
    (T : ℝ) (u : ℝ → Phase d → ℝ)
    (hbounded : GKEK.EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u)) :
    MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  have hIcc : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Icc 0 T)).prod volume) := by
    simpa [GKEK.EssentiallyBoundedOn, Measure.restrict_prod_eq_prod_univ,
      Measure.volume_eq_prod] using hbounded
  apply hIcc.mono_measure
  apply Measure.prod_mono
  · exact Measure.restrict_mono_set volume (by
      intro t ht
      exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
  · exact le_rfl

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyIntegrability {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    Integrable (fun z : ℝ × Phase d => (u z.1 z.2) ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z => κ z.2 * (u z.1 z.2) ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z => g z * u z.1 z.2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z => ‖G z‖ ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  rcases hstrip with ⟨_, hbounded, hgraph, _, _, _, _⟩
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod volume
  letI cKineticEnergyGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    kineticCauchyEnergyGibbsFinite U ε hε hLip hConf
  letI cKineticEnergyTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI cKineticEnergyStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    kineticCauchyEnergy_gibbsLeVolume U ε hε hU0
  have hμν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have huVol := kineticCauchyEnergyStripBounded T u hbounded
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μ :=
    huVol.mono_measure hμν
  have hgVol : MemLp g (⊤ : ℝ≥0∞) ν := by
    have hνeq : ν = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
      dsimp [ν]
      rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
    simpa [GKEK.EssentiallyBoundedOn, hνeq] using hdata.2.1
  have hgTop : MemLp g (⊤ : ℝ≥0∞) μ := hgVol.mono_measure hμν
  have hκgibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) :=
    (show MemLp κ (⊤ : ℝ≥0∞) volume by
      simpa [GKEK.EssentiallyBoundedOn] using hdata.2.2.1).mono_measure hGibbsLe
  have hκTop : MemLp (fun z : ℝ × Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκgibbs.comp_snd (volume.restrict (Ioo 0 T))
  obtain ⟨G₀, hu₂, _, _⟩ := hgraph
  have huSq : Integrable (fun z : ℝ × Phase d => (Function.uncurry u z) ^ 2) μ := by
    simpa [μ, Real.norm_eq_abs] using hu₂.integrable_norm_rpow (by norm_num) (by norm_num)
  have hκuSqTop : MemLp (fun z : ℝ × Phase d => κ z.2 * (Function.uncurry u z) ^ 2)
      (⊤ : ℝ≥0∞) μ := by
    have huSqTop : MemLp (fun z : ℝ × Phase d => (Function.uncurry u z) ^ 2)
        (⊤ : ℝ≥0∞) μ := by
      have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
        (r := (⊤ : ℝ≥0∞)) huTop huTop
      have heq : (fun z : ℝ × Phase d => (Function.uncurry u z) ^ 2) =
          fun z => Function.uncurry u z * Function.uncurry u z := by
        funext z
        ring
      rw [heq]
      exact hmul
    exact MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hκTop huSqTop
  have hguTop : MemLp (fun z : ℝ × Phase d => g z * Function.uncurry u z)
      (⊤ : ℝ≥0∞) μ := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
        (r := (⊤ : ℝ≥0∞)) hgTop huTop
  have hκuSq : Integrable (fun z : ℝ × Phase d => κ z.2 * (Function.uncurry u z) ^ 2) μ :=
    memLp_one_iff_integrable.mp (hκuSqTop.mono_exponent (by norm_num))
  have hgu : Integrable (fun z : ℝ × Phase d => g z * Function.uncurry u z) μ :=
    memLp_one_iff_integrable.mp (hguTop.mono_exponent (by norm_num))
  have hGsq : Integrable (fun z : ℝ × Phase d => ‖G z‖ ^ 2) μ := by
    simpa [μ] using hGmem.integrable_norm_rpow (by norm_num) (by norm_num)
  exact ⟨by simpa [μ, Function.uncurry] using huSq,
    by simpa [μ, Function.uncurry] using hκuSq,
    by simpa [μ, Function.uncurry] using hgu,
    by simpa [μ] using hGsq⟩

private theorem kineticCauchyEnergyPrefixUniformLimit {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T s t : ℝ)
    (hs : 0 < s) (_hst : s < t) (ht : t ≤ T)
    (a : ℝ × X → ℝ)
    (ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μx))
    (χ : ℕ → X → ℝ) (χLimit : X → ℝ)
    (hχcont : ∀ j, Continuous (χ j))
    (hχLimitCont : Continuous χLimit)
    (hχbound : ∀ j x, ‖χ j x‖ ≤ 1)
    (hχLimitBound : ∀ x, ‖χLimit x‖ ≤ 1)
    (hχuniform : UniformlyConverges χ χLimit) :
    Tendsto (fun j => ∫ τ in Ioo s t, ∫ x, χ j x * a (τ, x) ∂μx ∂volume)
      atTop (𝓝 (∫ τ in Ioo s t, ∫ x, χLimit x * a (τ, x) ∂μx ∂volume)) := by
  let μfull : Measure (ℝ × X) := (volume.restrict (Ioo 0 T)).prod μx
  let μprefix : Measure (ℝ × X) := (volume.restrict (Ioo s t)).prod μx
  have htime : Ioo s t ⊆ Ioo 0 T := by
    intro τ hτ
    exact ⟨lt_trans hs hτ.1, hτ.2.trans_le ht⟩
  have hμprefix : μprefix ≤ μfull := by
    dsimp [μprefix, μfull]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime) le_rfl
  have haPrefix : Integrable a μprefix := ha.mono_measure hμprefix
  let Fseq : ℕ → ℝ × X → ℝ := fun j z => χ j z.2
  let Flimit : ℝ × X → ℝ := fun z => χLimit z.2
  have hFmeas : ∀ j, AEStronglyMeasurable (Fseq j) μprefix := by
    intro j
    exact ((hχcont j).measurable.comp measurable_snd).aestronglyMeasurable
  have hFbound : ∀ j z, |Fseq j z| ≤ 1 := by
    intro j z
    have h := hχbound j z.2
    simpa [Fseq, Real.norm_eq_abs] using h
  have hFuniform : UniformlyConverges Fseq Flimit := by
    intro δ hδ
    filter_upwards [hχuniform δ hδ] with j hj z
    exact hj z.2
  have hprodConv := kineticCauchyEnergy_uniformIntegralLimit μprefix a haPrefix
    Fseq Flimit hFmeas hFbound hFuniform
  have hprodInt (j : ℕ) : Integrable (fun z => a z * Fseq j z) μprefix := by
    have hmeas : AEStronglyMeasurable (fun z => a z * Fseq j z) μprefix :=
      haPrefix.aestronglyMeasurable.mul (hFmeas j)
    apply haPrefix.norm.mono' hmeas
    filter_upwards with z
    calc
      ‖a z * Fseq j z‖ = ‖a z‖ * ‖Fseq j z‖ := norm_mul _ _
      _ ≤ ‖a z‖ * 1 := mul_le_mul_of_nonneg_left (by
        rw [Real.norm_eq_abs]
        exact hFbound j z) (norm_nonneg _)
      _ = ‖a z‖ := mul_one _
  have hprodLimitInt : Integrable (fun z => a z * Flimit z) μprefix := by
    have hmeas : AEStronglyMeasurable (fun z => a z * Flimit z) μprefix := by
      exact haPrefix.aestronglyMeasurable.mul
        (hχLimitCont.measurable.comp measurable_snd).aestronglyMeasurable
    apply haPrefix.norm.mono' hmeas
    filter_upwards with z
    calc
      ‖a z * Flimit z‖ = ‖a z‖ * ‖Flimit z‖ := norm_mul _ _
      _ ≤ ‖a z‖ := by
        rw [mul_comm]
        calc
          ‖Flimit z‖ * ‖a z‖ ≤ 1 * ‖a z‖ :=
            mul_le_mul_of_nonneg_right (hχLimitBound z.2) (norm_nonneg _)
          _ = ‖a z‖ := one_mul _
  have hprodSeqEq (j : ℕ) :
      (∫ z, a z * Fseq j z ∂μprefix) =
        ∫ τ in Ioo s t, ∫ x, χ j x * a (τ, x) ∂μx ∂volume := by
    have h := MeasureTheory.integral_prod (fun z => a z * Fseq j z) (hprodInt j)
    simpa [μprefix, Fseq, mul_comm, mul_left_comm, mul_assoc] using h
  have hprodLimEq :
      (∫ z, a z * Flimit z ∂μprefix) =
        ∫ τ in Ioo s t, ∫ x, χLimit x * a (τ, x) ∂μx ∂volume := by
    have h := MeasureTheory.integral_prod (fun z => a z * Flimit z) hprodLimitInt
    simpa [μprefix, Flimit, mul_comm, mul_left_comm, mul_assoc] using h
  rw [← hprodLimEq]
  exact hprodConv.congr' (Filter.Eventually.of_forall hprodSeqEq)

private theorem kineticCauchyEnergySpatialDCT {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) (a : X → ℝ) (ha : Integrable a μ)
    (χ : ℕ → X → ℝ) (hχcont : ∀ j, Continuous (χ j))
    (hχpoint : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (hχbound : ∀ j x, ‖χ j x‖ ≤ 1) :
    Tendsto (fun j => ∫ x, χ j x * a x ∂μ) atTop (𝓝 (∫ x, a x ∂μ)) := by
  have hmeas : ∀ᶠ j in atTop, AEStronglyMeasurable (fun x => χ j x * a x) μ :=
    Eventually.of_forall fun j => (hχcont j).aestronglyMeasurable.mul ha.aestronglyMeasurable
  have hbound : ∀ᶠ j in atTop, ∀ᵐ x ∂μ, ‖χ j x * a x‖ ≤ ‖a x‖ := by
    filter_upwards with j
    filter_upwards with x
    calc
      ‖χ j x * a x‖ = ‖χ j x‖ * ‖a x‖ := norm_mul _ _
      _ ≤ 1 * ‖a x‖ := mul_le_mul_of_nonneg_right (hχbound j x) (norm_nonneg _)
      _ = ‖a x‖ := one_mul _
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j => χ j x * a x) atTop (𝓝 (a x)) := by
    filter_upwards with x
    simpa using (hχpoint x).mul_const (a x)
  simpa using tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => ‖a x‖) hmeas hbound ha.norm hlim

private theorem kineticCauchyEnergyPrefixDCT {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T s t : ℝ)
    (hs : 0 < s) (_hst : s < t) (ht : t ≤ T)
    (a : ℝ × X → ℝ)
    (ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μx))
    (χ : ℕ → X → ℝ) (hχcont : ∀ j, Continuous (χ j))
    (hχpoint : ∀ x, Tendsto (fun j => χ j x) atTop (𝓝 1))
    (hχbound : ∀ j x, ‖χ j x‖ ≤ 1) :
    Tendsto (fun j => ∫ τ in Ioo s t, ∫ x, χ j x * a (τ, x) ∂μx ∂volume)
      atTop (𝓝 (∫ τ in Ioo s t, ∫ x, a (τ, x) ∂μx ∂volume)) := by
  let μfull : Measure (ℝ × X) := (volume.restrict (Ioo 0 T)).prod μx
  let μprefix : Measure (ℝ × X) := (volume.restrict (Ioo s t)).prod μx
  have htime : Ioo s t ⊆ Ioo 0 T := by
    intro τ hτ
    exact ⟨lt_trans hs hτ.1, hτ.2.trans_le ht⟩
  have hμprefix : μprefix ≤ μfull := by
    dsimp [μprefix, μfull]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime) le_rfl
  have haPrefix : Integrable a μprefix := ha.mono_measure hμprefix
  let Fseq : ℕ → ℝ × X → ℝ := fun j z => χ j z.2
  have hmeas : ∀ j, AEStronglyMeasurable (fun z => a z * Fseq j z) μprefix := by
    intro j
    exact haPrefix.aestronglyMeasurable.mul
      ((hχcont j).measurable.comp measurable_snd).aestronglyMeasurable
  have hbound : ∀ j, ∀ᵐ z ∂μprefix, ‖a z * Fseq j z‖ ≤ ‖a z‖ := by
    intro j
    filter_upwards with z
    calc
      ‖a z * Fseq j z‖ = ‖a z‖ * ‖Fseq j z‖ := norm_mul _ _
      _ ≤ ‖a z‖ * 1 := mul_le_mul_of_nonneg_left (hχbound j z.2) (norm_nonneg _)
      _ = ‖a z‖ := mul_one _
  have hlim : ∀ᵐ z ∂μprefix, Tendsto (fun j => a z * Fseq j z) atTop (𝓝 (a z)) := by
    filter_upwards with z
    simpa [Fseq] using (hχpoint z.2).const_mul (a z)
  have hprodConv := tendsto_integral_filter_of_dominated_convergence
    (bound := fun z => ‖a z‖) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbound) haPrefix.norm hlim
  have hprodInt (j : ℕ) : Integrable (fun z => a z * Fseq j z) μprefix := by
    apply haPrefix.norm.mono' (hmeas j)
    filter_upwards [hbound j] with z hz
    exact hz
  have hseqEq (j : ℕ) :
      (∫ z, a z * Fseq j z ∂μprefix) =
        ∫ τ in Ioo s t, ∫ x, χ j x * a (τ, x) ∂μx ∂volume := by
    have h := MeasureTheory.integral_prod (fun z => a z * Fseq j z) (hprodInt j)
    simpa [μprefix, Fseq, mul_comm, mul_left_comm, mul_assoc] using h
  have hlimEq :
      (∫ z, a z ∂μprefix) = ∫ τ in Ioo s t, ∫ x, a (τ, x) ∂μx ∂volume := by
    have h := MeasureTheory.integral_prod a haPrefix
    simpa [μprefix] using h
  rw [← hlimEq]
  exact hprodConv.congr' (Filter.Eventually.of_forall hseqEq)

private theorem kineticCauchyEnergyResidualDCT {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μ : Measure (ℝ × X)) (a : ℝ × X → ℝ) (ha : Integrable a μ)
    (F : ℕ → X → ℝ) (hFcont : ∀ n, Continuous (F n)) (C : ℝ)
    (hFbound : ∀ n x, ‖F n x‖ ≤ C)
    (hFzero : ∀ x, ∀ᶠ n in atTop, F n x = 0) :
    Tendsto (fun n => ∫ z, ‖a z * F n z.2‖ ∂μ) atTop (𝓝 0) := by
  have hmeas (n : ℕ) : AEStronglyMeasurable (fun z => ‖a z * F n z.2‖) μ := by
    exact (ha.aestronglyMeasurable.mul
      ((hFcont n).measurable.comp measurable_snd).aestronglyMeasurable).norm
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, ‖‖a z * F n z.2‖‖ ≤ C * ‖a z‖ := by
    filter_upwards with z
    rw [norm_norm, norm_mul]
    calc
      ‖a z‖ * ‖F n z.2‖ ≤ ‖a z‖ * C :=
        mul_le_mul_of_nonneg_left (hFbound n z.2) (norm_nonneg (a z))
      _ = C * ‖a z‖ := by ring
  have hmajor : Integrable (fun z => C * ‖a z‖) μ := ha.norm.const_mul C
  have hAint (n : ℕ) : Integrable (fun z => ‖a z * F n z.2‖) μ := by
    apply hmajor.mono' (hmeas n)
    filter_upwards [hbound n] with z hz
    simpa [norm_norm] using hz
  have hlim : ∀ᵐ z ∂μ,
      Tendsto (fun n => ‖a z * F n z.2‖) atTop (𝓝 0) := by
    filter_upwards with z
    have hzero : (fun n => ‖a z * F n z.2‖) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hFzero z.2] with n hn
      simp [hn]
    exact tendsto_const_nhds.congr' hzero.symm
  simpa using tendsto_integral_filter_of_dominated_convergence
    (bound := fun z => C * ‖a z‖) (Eventually.of_forall hmeas)
    (Eventually.of_forall hbound) hmajor hlim

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyVolumeLeGibbsCompact {d : ℕ}
    (U : Pos d → ℝ) (ε a : ℝ) (ha : 0 < a) (K : Set (Phase d))
    (hK : IsCompact K) (hρ : ∀ x ∈ K, a ≤ GKEK.gibbsDensity U ε x) :
    volume.restrict K ≤ (ENNReal.ofReal a)⁻¹ • (GKEK.gibbs U ε).restrict K := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  let c : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹
  have hpoint : (fun _ : Phase d => (1 : ℝ≥0∞)) ≤ᵐ[volume.restrict K]
      (fun x => c * ρ x) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have haρ : ENNReal.ofReal a ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) :=
      ENNReal.ofReal_le_ofReal (hρ x hx)
    dsimp [c, ρ]
    calc
      1 = ENNReal.ofReal a * (ENNReal.ofReal a)⁻¹ := by
        rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr ha).ne'
          ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (GKEK.gibbsDensity U ε x) * (ENNReal.ofReal a)⁻¹ := by
        gcongr
      _ = (ENNReal.ofReal a)⁻¹ * ENNReal.ofReal (GKEK.gibbsDensity U ε x) := by
        rw [mul_comm]
  have hwith := withDensity_mono (μ := volume.restrict K) hpoint
  have hwith' : volume.restrict K ≤
      (volume.restrict K).withDensity (fun x => c * ρ x) := by
    simpa using hwith
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ha).ne'
  have hscale := withDensity_smul' (μ := volume.restrict K) c ρ hc
  rw [show (fun x => c * ρ x) = c • ρ by rfl, hscale] at hwith'
  have hrestrict : (volume.restrict K).withDensity ρ = (GKEK.gibbs U ε).restrict K := by
    dsimp [ρ, GKEK.gibbs, GKEK.gibbsDensity]
    rw [restrict_withDensity hK.measurableSet]
  rw [hrestrict] at hwith'
  simpa [c] using hwith'

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyIntegrableOnVolumeCompact {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (K : Set (Phase d)) (hK : IsCompact K)
    (a : Phase d → ℝ) (ha : Integrable a (GKEK.gibbs U ε)) :
    IntegrableOn a K volume := by
  obtain ⟨m, _, hm, _, hρ⟩ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).2 K hK
  let c : ℝ≥0∞ := (ENNReal.ofReal m)⁻¹
  have hc : c ≠ (∞ : ℝ≥0∞) := by
    dsimp [c]
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hm).ne'
  letI cKineticEnergyGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have haRestrict : Integrable a ((GKEK.gibbs U ε).restrict K) :=
    ha.mono_measure Measure.restrict_le_self
  have haScale : Integrable a (c • (GKEK.gibbs U ε).restrict K) :=
    haRestrict.smul_measure hc
  exact haScale.mono_measure
    (kineticCauchyEnergyVolumeLeGibbsCompact U ε m hm K hK
      (fun x hx => (hρ x hx).1))

/-- Equation (ca:eq:kinetic-cauchy-energy). Smooth compactly supported Hamiltonian-cutoff
approximants satisfy the local energy identity. -/
theorem kineticCauchyEnergySmoothCutoffIdentity {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T R : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hR : 0 < R) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    ∀ j s t, 0 < s → s < t → t ≤ T →
      (1 / 2) * ∫ x, χ₀ (GKEK.ham (smoothedPotential ϑ U
          ⟨j + 1, Nat.succ_pos j⟩) x / R) *
          ((u t x) ^ 2 - (u s x) ^ 2) ∂GKEK.gibbs U ε +
        γ * ε * ∫ τ in Ioo s t, ∫ x,
          χ₀ (GKEK.ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / R) *
            ‖G (τ, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          χ₀ (GKEK.ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / R) *
            κ x * (u τ x) ^ 2 ∂GKEK.gibbs U ε ∂volume =
      ∫ τ in Ioo s t, ∫ x, χ₀ (GKEK.ham (smoothedPotential ϑ U
          ⟨j + 1, Nat.succ_pos j⟩) x / R) * g (τ, x) * u τ x
          ∂GKEK.gibbs U ε ∂volume +
        (1 / 2) * ∫ τ in Ioo s t, ∫ x, (u τ x) ^ 2 *
          GKEK.adjOp U γ ε
            (fun z => GKEK.hamiltonianCutoff χ₀
              (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)
          ∂GKEK.gibbs U ε ∂volume := by
  rcases hstrip with ⟨hweak, hbounded, _, hweakCont, _, _, _⟩
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → Phase d → ℝ := fun j x => GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  have hApprox := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf
    χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact hϑnonneg
    hϑsymm hϑmass R hR
  have htest (j : ℕ) : IsPhaseTest (χRj j) := by
    simpa [χRj, Uj] using (hApprox.choose_spec.2.2.1 j).2
  intro j s t hs hst ht
  have hUloc : LocallyLipschitzOn
      (GKEK.projQ (tsupport (χRj j))) U := by
    have hsub : GKEK.projQ (tsupport (χRj j)) ⊆ Set.univ := Set.subset_univ _
    simpa [GKEK.projQ] using hLip.locallyLipschitzOn.mono hsub
  have hχnonneg : ∀ x, 0 ≤ χRj j x := by
    intro x
    have hUj : 0 ≤ Uj j x.q := by
      dsimp [Uj, GKEK.Internal.Cauchy.smoothedPotential]
      apply integral_nonneg
      intro y
      exact mul_nonneg (mul_nonneg (hU0 (x.q - y)) (by positivity)) (hϑnonneg _)
    exact (hχrange _ (by rw [GKEK.ham]; positivity)).1
  have hlocal := kineticCauchyLocalEnergy hd U γ ε T hγ hε hT hLip hU0 hConf
    f g κ u hdata hweak hbounded hweakCont G hGmem hG (χRj j)
    (htest j) hχnonneg hUloc s t hs hst ht
  simpa only [χRj, Uj, GKEK.hamiltonianCutoff] using hlocal

private theorem kineticCauchyEnergyHamiltonianContinuous {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) : Continuous (GKEK.ham U) := by
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hp : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hLip.continuous.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyCutoffOperatorControls {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hR : 0 < R)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1)
    (hχRj : ∀ j, GKEK.IsPhaseTest (fun x => GKEK.hamiltonianCutoff χ₀
      (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x)) :
    ∃ K : Set (Phase d), IsCompact K ∧
      tsupport (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K ∧
      (∀ j, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        (∀ j, Measurable (fun x => GKEK.adjOp U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x))) ∧
        ∀ j x, ‖GKEK.adjOp U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)‖ ≤ C := by
  obtain ⟨K, hK, hKU, hKj, C, hC, hOpBound⟩ :=
    kineticCauchyCutoffOperatorBound hd U γ ε R hγ hε hR hLip hU0 hConf
      χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
      hϑnonneg hϑsymm hϑmass
  refine ⟨K, hK, hKU, hKj, C, hC, ?_, ?_⟩
  · intro j
    have hdata := kineticCauchyPhaseDifferentialData _ (hχRj j)
    have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hGradU : Measurable (fun x : Phase d => gradient U x.q) :=
      (TauCeti.measurable_gradient U).comp hqcont.measurable
    change Measurable (fun x =>
      -inner ℝ x.p (GKEK.gradQ (fun z => GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)) +
        inner ℝ (gradient U x.q - γ • x.p)
          (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)) +
        γ * ε * GKEK.lapP (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x))
    exact ((hpcont.measurable.inner hdata.1.1.measurable).neg.add
      ((hGradU.sub (hpcont.measurable.const_smul γ)).inner hdata.2.1.1.measurable)).add
      (hdata.2.2.1.measurable.const_mul (γ * ε))
  · intro j x
    by_cases hx : x ∈ K
    · have hsum := hOpBound j x hx
      have habs : |GKEK.adjOp U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)| ≤ C := by
        linarith [abs_nonneg (GKEK.generator U γ ε
          (fun z => GKEK.hamiltonianCutoff χ₀
            (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x))]
      simpa only [Real.norm_eq_abs] using habs
    · have hzero := kineticCauchyEnergyAdjointZeroOutside U γ ε K
        (fun x => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x)
        (hχRj j) (hKj j) x hx
      rw [hzero]
      simp [hC]

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyCutoffSetup {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε R : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hR : 0 < R)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (χ₀ : ℝ → ℝ)
    (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0)
    (ϑ : Pos d → ℝ) (hϑsmooth : ContDiff ℝ ∞ ϑ)
    (hϑcompact : HasCompactSupport ϑ) (hϑnonneg : ∀ q, 0 ≤ ϑ q)
    (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    ∃ K₀ K : Set (Phase d), ∃ C : ℝ,
      IsCompact K₀ ∧
      (∀ j, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K₀ ∧
        GKEK.IsPhaseTest (fun x => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x)) ∧
      (∀ j x, GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x =
          χ₀ (GKEK.ham (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / R)) ∧
      UniformlyConverges
        (fun j x => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x)
        (GKEK.hamiltonianCutoff χ₀ U R) ∧
      IsCompact K ∧ tsupport (GKEK.hamiltonianCutoff χ₀ U R) ⊆ K ∧
      (∀ j, tsupport (fun x => GKEK.hamiltonianCutoff χ₀
        (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R x) ⊆ K) ∧
      0 ≤ C ∧
      (∀ j, Measurable (fun x => GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x))) ∧
      ∀ j x, ‖GKEK.adjOp U γ ε
        (fun z => GKEK.hamiltonianCutoff χ₀
          (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) R z.2) (0, x)‖ ≤ C := by
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χR : Phase d → ℝ := fun x => GKEK.hamiltonianCutoff χ₀ U R x
  let χRj : ℕ → Phase d → ℝ := fun j x => GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only [χR, χRj, Uj] at happ
  rcases happ with ⟨K₀, hK₀, _, hKj, hvalue, hχuniform, _, _, _, _, _, _⟩
  obtain ⟨K, hK, hKU, hKjOp, C, hC, hAdjMeas, hAdjBound⟩ :=
    kineticCauchyEnergyCutoffOperatorControls hd U γ ε R hγ hε hR hLip hU0 hConf
      χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
      hϑnonneg hϑsymm hϑmass (fun j => (hKj j).2)
  exact ⟨K₀, K, C, hK₀, hKj, hvalue, hχuniform, hK, hKU, hKjOp,
    hC, hAdjMeas, hAdjBound⟩

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyFixedCutoffLimit {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T R : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hR : 0 < R) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀) (hχmono : Antitone χ₀)
    (hχrange : ∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1)
    (hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1)
    (hχzero : ∀ s, 2 ≤ s → χ₀ s = 0) (ϑ : Pos d → ℝ)
    (hϑsmooth : ContDiff ℝ ∞ ϑ) (hϑcompact : HasCompactSupport ϑ)
    (hϑnonneg : ∀ q, 0 ≤ ϑ q) (hϑsymm : ∀ q, ϑ (-q) = ϑ q)
    (hϑmass : ∫ q, ϑ q ∂volume = 1) :
    ∃ K : Set (Phase d), IsCompact K ∧
      ∀ s t, 0 < s → s < t → t ≤ T →
        (1 / 2) * ∫ x, χ₀ (GKEK.ham U x / R) * ((u t x) ^ 2 - (u s x) ^ 2)
            ∂GKEK.gibbs U ε +
          γ * ε * ∫ τ in Ioo s t, ∫ x,
            χ₀ (GKEK.ham U x / R) * ‖G (τ, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume +
          ∫ τ in Ioo s t, ∫ x,
            χ₀ (GKEK.ham U x / R) * κ x * (u τ x) ^ 2
              ∂GKEK.gibbs U ε ∂volume =
        ∫ τ in Ioo s t, ∫ x,
          χ₀ (GKEK.ham U x / R) * g (τ, x) * u τ x
            ∂GKEK.gibbs U ε ∂volume +
          (1 / 2) * ∫ τ in Ioo s t, ∫ x in K,
            (u τ x) ^ 2 *
              GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x
              ∂GKEK.gibbs U ε ∂volume := by
  classical
  rcases hstrip with ⟨hweak, hbounded, hgraph, hweakCont, hu0, hpoint, hstrong⟩
  let hstrip' : LionsFiniteStripOutput U γ ε T f g κ u :=
    ⟨hweak, hbounded, hgraph, hweakCont, hu0, hpoint, hstrong⟩
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χR : Phase d → ℝ := fun x => GKEK.hamiltonianCutoff χ₀ U R x
  let χRj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  let μx : Measure (Phase d) := GKEK.gibbs U ε
  letI instCauchyEnergyPositiveTimeSFinite : SFinite μx := by
    dsimp [μx]
    rw [GKEK.gibbs]
    infer_instance
  let μfull : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hInt := kineticCauchyEnergyIntegrability U γ ε T hε hLip hU0 hConf
    f g κ u hdata hstrip' G hGmem
  rcases hInt with ⟨hU2Int, hκU2Int, hguInt, hG2Int⟩
  obtain ⟨_K₀, K, C, _hK₀, hKj, hvalue, hχuniform, hK, hKUop, hKjOp,
      hC, hAdjMeasSetup, hAdjBoundSetup⟩ :=
    kineticCauchyEnergyCutoffSetup hd U γ ε R hγ hε hR hLip hU0 hConf
      χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
      hϑnonneg hϑsymm hϑmass
  have hχRjcont (j : ℕ) : Continuous (χRj j) := (hKj j).2.1.continuous
  have hχRjpoint (x : Phase d) : Tendsto (fun j => χRj j x) atTop (𝓝 (χR x)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hχuniform δ hδ] with j hj
    simpa [Real.dist_eq] using hj x
  have hχRjbound (j : ℕ) (x : Phase d) : ‖χRj j x‖ ≤ 1 := by
    have hUj0 (q : Pos d) : 0 ≤ Uj j q := by
      dsimp [Uj, GKEK.Internal.Cauchy.smoothedPotential]
      apply integral_nonneg
      intro y
      exact mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)
    have hham : 0 ≤ GKEK.ham (Uj j) x := by
      rw [GKEK.ham]
      exact add_nonneg (hUj0 x.q) (by positivity)
    rw [show χRj j x = χ₀ (GKEK.ham (Uj j) x / R) by
      simpa [χRj, Uj] using hvalue j x]
    have hχ := hχrange _ (div_nonneg hham hR.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hχ.1]
    exact hχ.2
  have hhamU : Continuous (GKEK.ham U) := kineticCauchyEnergyHamiltonianContinuous U hLip
  have hχRcont : Continuous χR := by
    change Continuous (fun x => χ₀ (GKEK.ham U x / R))
    exact hχsmooth.continuous.comp (hhamU.div_const R)
  have hχRbound (x : Phase d) : ‖χR x‖ ≤ 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hχ := hχrange _ (div_nonneg hham hR.le)
    change ‖χ₀ (GKEK.ham U x / R)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg hχ.1]
    exact hχ.2
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    kineticCauchyEnergyGibbsFinite U ε hε hLip hConf
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    kineticCauchyEnergy_gibbsLeVolume U ε hε hU0
  obtain ⟨G₀, hu₂, _, _⟩ := hgraph
  let b : ℕ → Phase d → ℝ := fun j x =>
    GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)
  let F : Phase d → ℝ := fun x =>
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R x
  have hAdjAll := kineticCutoffBoundsAdmissibleTest hd U γ ε hγ hε hLip hU0 hConf
    χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR K hK hKjOp hKUop
  rcases hAdjAll with ⟨_, hAdjRest⟩
  let σzero : GKEK.SignedRadonMeasureOn K :=
    ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
      Measure.MutuallySingular.zero_left⟩
  have hAdjRest0 := hAdjRest σzero
  have hAdjRest1 := hAdjRest0.2 σzero ⟨0, by omega⟩
  have hzeroLocal : LocallyIntegrableOn (fun _ : Phase d => (0 : ℝ)) K volume :=
    locallyIntegrableOn_const 0
  have hAdjLimit (a : Phase d → ℝ) (ha : LocallyIntegrableOn a K volume) :
      Tendsto (fun j => ∫ x in K, a x * b j x ∂μx) atTop
        (𝓝 (∫ x in K, a x * F x ∂μx)) := by
    simpa [b, F, μx] using (hAdjRest1.2.2 a ha).2.2
  have hIntOn : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      LocallyIntegrableOn (fun x => (u τ x) ^ 2) K volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hτmem : MemLp (u τ) (2 : ℝ≥0∞) μx :=
      hweakCont.1 τ ⟨le_of_lt hτ.1, le_of_lt hτ.2⟩
    have hτsqint : Integrable (fun x => (u τ x) ^ 2) μx := by
      simpa [Real.norm_eq_abs] using hτmem.integrable_norm_rpow (by norm_num) (by norm_num)
    exact (kineticCauchyEnergyIntegrableOnVolumeCompact hd U ε hε hLip hU0 hConf
      K hK (fun x => (u τ x) ^ 2) hτsqint).locallyIntegrableOn
  have hPairAE : ∀ᵐ τ ∂volume.restrict (Ioo 0 T),
      Tendsto (fun j => ∫ x in K, (u τ x) ^ 2 * b j x ∂μx) atTop
        (𝓝 (∫ x in K, (u τ x) ^ 2 * F x ∂μx)) := by
    filter_upwards [hIntOn] with τ hτ
    exact hAdjLimit (fun x => (u τ x) ^ 2) hτ
  have hAdjMeas (j : ℕ) : Measurable (b j) := by
    simpa [b, χRj, Uj] using hAdjMeasSetup j
  have hAdjZero (j : ℕ) (x : Phase d) (hx : x ∉ K) : b j x = 0 :=
    kineticCauchyEnergyAdjointZeroOutside U γ ε K (χRj j) (hKj j).2
      (hKjOp j) x hx
  have hAdjBound (j : ℕ) (x : Phase d) : ‖b j x‖ ≤ C := by
    simpa [b, χRj, Uj] using hAdjBoundSetup j x
  refine ⟨K, hK, ?_⟩
  intro s t hs hst ht
  have hEndMem : MemLp (u t) 2 μx :=
    hweakCont.1 t ⟨le_of_lt (lt_trans hs hst), ht⟩
  have hStartMem : MemLp (u s) 2 μx := hweakCont.1 s ⟨le_of_lt hs, le_trans (le_of_lt hst) ht⟩
  have hEndInt : Integrable (fun x => (u t x) ^ 2) μx := by
    simpa [Real.norm_eq_abs] using hEndMem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hStartInt : Integrable (fun x => (u s x) ^ 2) μx := by
    simpa [Real.norm_eq_abs] using hStartMem.integrable_norm_rpow (by norm_num) (by norm_num)
  let χseq : ℕ → Phase d → ℝ := χRj
  have hDiffInt : Integrable (fun x => (u t x) ^ 2 - (u s x) ^ 2) μx :=
    hEndInt.sub hStartInt
  have hχRjabs (j : ℕ) (x : Phase d) : |χRj j x| ≤ 1 := by
    simpa [Real.norm_eq_abs] using hχRjbound j x
  have hDiffConv := kineticCauchyEnergy_uniformIntegralLimit μx
    (fun x => (u t x) ^ 2 - (u s x) ^ 2) hDiffInt χseq χR
    (fun j => (hχRjcont j).aestronglyMeasurable)
    hχRjabs
    hχuniform
  have hDiffConv' : Tendsto
      (fun j => ∫ x, χRj j x * ((u t x) ^ 2 - (u s x) ^ 2) ∂μx) atTop
      (𝓝 (∫ x, χR x * ((u t x) ^ 2 - (u s x) ^ 2) ∂μx)) := by
    have hseq : (fun j => ∫ x, ((u t x) ^ 2 - (u s x) ^ 2) * χRj j x ∂μx) =ᶠ[atTop]
        (fun j => ∫ x, χRj j x * ((u t x) ^ 2 - (u s x) ^ 2) ∂μx) := by
      filter_upwards with j
      apply integral_congr_ae
      filter_upwards with x
      ring
    simpa [mul_comm] using hDiffConv.congr' hseq
  have hDissConv := kineticCauchyEnergyPrefixUniformLimit μx T s t hs hst ht
    (fun z => ‖G z‖ ^ 2) hG2Int χseq χR hχRjcont hχRcont
    (fun j x => hχRjbound j x)
    hχRbound hχuniform
  have hAbsConv := kineticCauchyEnergyPrefixUniformLimit μx T s t hs hst ht
    (fun z => κ z.2 * (u z.1 z.2) ^ 2) hκU2Int χseq χR hχRjcont hχRcont
    (fun j x => hχRjbound j x)
    hχRbound hχuniform
  have hSourceConv := kineticCauchyEnergyPrefixUniformLimit μx T s t hs hst ht
    (fun z => g z * u z.1 z.2) hguInt χseq χR hχRjcont hχRcont
    (fun j x => hχRjbound j x)
    hχRbound hχuniform
  have hAdjTimeConv := kineticCauchyEnergyTimePairingDCT μx T s t hs hst ht K
    (fun z => (u z.1 z.2) ^ 2) hU2Int b F hAdjMeas C hAdjBound hPairAE
  have hAdjInnerEq (j : ℕ) (τ : ℝ) :
      (∫ x, (u τ x) ^ 2 * b j x ∂μx) =
        (∫ x in K, (u τ x) ^ 2 * b j x ∂μx) := by
    have hfun : (fun x => (u τ x) ^ 2 * b j x) =
        K.indicator (fun x => (u τ x) ^ 2 * b j x) := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hAdjZero j x hx]
    calc
      ∫ x, (u τ x) ^ 2 * b j x ∂μx =
          ∫ x, K.indicator (fun x => (u τ x) ^ 2 * b j x) x ∂μx := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => congrFun hfun x
      _ = ∫ x in K, (u τ x) ^ 2 * b j x ∂μx := integral_indicator hK.measurableSet
  have hAdjTimeEq (j : ℕ) :
      (∫ τ in Ioo s t, ∫ x, (u τ x) ^ 2 * b j x ∂μx ∂volume) =
        ∫ τ in Ioo s t, ∫ x in K, (u τ x) ^ 2 * b j x ∂μx ∂volume := by
    apply integral_congr_ae
    filter_upwards with τ
    exact hAdjInnerEq j τ
  have hAdjTimeConvFull : Tendsto
      (fun j => ∫ τ in Ioo s t, ∫ x, (u τ x) ^ 2 * b j x ∂μx ∂volume) atTop
      (𝓝 (∫ τ in Ioo s t, ∫ x in K, (u τ x) ^ 2 * F x ∂μx ∂volume)) := by
    exact hAdjTimeConv.congr' (Filter.Eventually.of_forall fun j => (hAdjTimeEq j).symm)
  let lhs : ℕ → ℝ := fun j =>
    (1 / 2) * ∫ x, χRj j x * ((u t x) ^ 2 - (u s x) ^ 2) ∂μx +
      γ * ε * ∫ τ in Ioo s t, ∫ x, χRj j x * ‖G (τ, x)‖ ^ 2 ∂μx ∂volume +
      ∫ τ in Ioo s t, ∫ x, χRj j x * κ x * (u τ x) ^ 2 ∂μx ∂volume
  let rhs : ℕ → ℝ := fun j =>
    ∫ τ in Ioo s t, ∫ x, χRj j x * g (τ, x) * u τ x ∂μx ∂volume +
      (1 / 2) * ∫ τ in Ioo s t, ∫ x, (u τ x) ^ 2 * b j x ∂μx ∂volume
  have hLhsConv : Tendsto lhs atTop
      (𝓝 ((1 / 2) * ∫ x, χR x * ((u t x) ^ 2 - (u s x) ^ 2) ∂μx +
        γ * ε * ∫ τ in Ioo s t, ∫ x, χR x * ‖G (τ, x)‖ ^ 2 ∂μx ∂volume +
        ∫ τ in Ioo s t, ∫ x, χR x * κ x * (u τ x) ^ 2 ∂μx ∂volume)) := by
    have hhalf : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
      tendsto_const_nhds
    have hγε : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε)) :=
      tendsto_const_nhds
    simpa [lhs, mul_assoc, add_assoc] using
      (hhalf.mul hDiffConv').add ((hγε.mul hDissConv).add hAbsConv)
  have hRhsConv : Tendsto rhs atTop
      (𝓝 (∫ τ in Ioo s t, ∫ x, χR x * g (τ, x) * u τ x ∂μx ∂volume +
        (1 / 2) * ∫ τ in Ioo s t, ∫ x in K, (u τ x) ^ 2 * F x ∂μx ∂volume)) := by
    have hhalf : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
      tendsto_const_nhds
    simpa [rhs, mul_assoc, add_assoc] using hSourceConv.add (hhalf.mul hAdjTimeConvFull)
  have hlocal j : lhs j = rhs j := by
    dsimp [lhs, rhs, χRj, Uj, b]
    simpa [χRj, Uj, μx, b, GKEK.hamiltonianCutoff, mul_assoc, add_assoc] using
      (kineticCauchyEnergySmoothCutoffIdentity hd U γ ε T R hγ hε hT hR hLip
        hU0 hConf f g κ u hdata hstrip' G hGmem hG χ₀ hχsmooth hχmono hχrange
        hχone hχzero ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass j s t hs hst ht)
  have hseqEq : lhs =ᶠ[atTop] rhs := Filter.Eventually.of_forall hlocal
  have hlim := tendsto_nhds_unique (hLhsConv.congr' hseqEq) hRhsConv
  simpa [lhs, rhs, χR, μx, F, GKEK.hamiltonianCutoff] using hlim

private theorem kineticCauchyEnergyLimitOperatorContinuous {d : ℕ}
    (U : Pos d → ℝ) (γ ε R : ℝ) (χ₀ : ℝ → ℝ) (_hR : 0 < R)
    (hLip : LocallyLipschitz U) (hχsmooth : ContDiff ℝ ∞ χ₀) :
    Continuous (GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R) := by
  have hH := kineticCauchyEnergyHamiltonianContinuous U hLip
  have hχ' : Continuous (deriv χ₀) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hχsmooth' : ContDiff ℝ ∞ (deriv χ₀) :=
    (contDiff_infty_iff_deriv.mp hχsmooth).2
  have hχ'' : Continuous (deriv (deriv χ₀)) :=
    hχsmooth'.continuous_deriv (n := ∞) (by norm_num)
  have hp : Continuous (fun x : Phase d => ‖x.p‖ ^ 2) := by
    have hp' : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    exact (continuous_norm.comp hp').pow 2
  have hs : Continuous (fun x : Phase d => GKEK.ham U x / R) := hH.div_const R
  have hχ's : Continuous (fun x : Phase d => deriv χ₀ (GKEK.ham U x / R)) := hχ'.comp hs
  have hχ''s : Continuous
      (fun x : Phase d => deriv (deriv χ₀) (GKEK.ham U x / R)) := hχ''.comp hs
  unfold GKEK.hamiltonianCutoffLimitOperatorValue
  dsimp only
  fun_prop

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyCompactPairingBound {d : ℕ}
    (μx : Measure (Phase d)) [SFinite μx] (T s t : ℝ)
    (hs : 0 < s) (_hst : s < t) (ht : t ≤ T)
    (K : Set (Phase d)) (A : ℝ × Phase d → ℝ)
    (hA : Integrable A ((volume.restrict (Ioo 0 T)).prod μx)) :
    ‖∫ τ in Ioo s t, ∫ x in K, A (τ, x) ∂μx ∂volume‖ ≤
      ∫ z, ‖A z‖ ∂((volume.restrict (Ioo 0 T)).prod μx) := by
  let μK : Measure (Phase d) := μx.restrict K
  let μprefix : Measure (ℝ × Phase d) := (volume.restrict (Ioo s t)).prod μK
  let μstrip : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod μx
  letI instCauchyEnergyPairingSFinite : SFinite μK := by
    dsimp [μK]
    infer_instance
  have htime : Ioo s t ⊆ Ioo 0 T := by
    intro τ hτ
    exact ⟨lt_trans hs hτ.1, hτ.2.trans_le ht⟩
  have hμprefix : μprefix ≤ μstrip := by
    dsimp [μprefix, μstrip, μK]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime)
      Measure.restrict_le_self
  have hApre : Integrable A μprefix := hA.mono_measure hμprefix
  have hprod := MeasureTheory.integral_prod A hApre
  have hEq : (∫ τ in Ioo s t, ∫ x in K, A (τ, x) ∂μx ∂volume) =
      ∫ z, A z ∂μprefix := by
    simpa [μprefix, μK] using hprod.symm
  calc
    ‖∫ τ in Ioo s t, ∫ x in K, A (τ, x) ∂μx ∂volume‖ =
        ‖∫ z, A z ∂μprefix‖ := congrArg (fun v : ℝ => ‖v‖) hEq
    _ ≤ ∫ z, ‖A z‖ ∂μprefix := norm_integral_le_integral_norm _
    _ ≤ ∫ z, ‖A z‖ ∂μstrip :=
      integral_mono_measure hμprefix (Filter.Eventually.of_forall fun z => norm_nonneg _)
        hA.norm

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyPositiveTimeIdentity {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hT : 0 < T) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G) :
    ∀ s t, 0 < s → s < t → t ≤ T →
      (1 / 2) * (∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε -
          ∫ x, (u s x) ^ 2 ∂GKEK.gibbs U ε) +
        γ * ε * ∫ τ in Ioo s t, ∫ x, ‖G (τ, x)‖ ^ 2
          ∂GKEK.gibbs U ε ∂volume +
        ∫ τ in Ioo s t, ∫ x, κ x * (u τ x) ^ 2
          ∂GKEK.gibbs U ε ∂volume =
      ∫ τ in Ioo s t, ∫ x, g (τ, x) * u τ x
        ∂GKEK.gibbs U ε ∂volume := by
  classical
  rcases hstrip with ⟨hweak, hbounded, hgraph, hweakCont, hu0, hpoint, hstrong⟩
  let hstrip' : LionsFiniteStripOutput U γ ε T f g κ u :=
    ⟨hweak, hbounded, hgraph, hweakCont, hu0, hpoint, hstrong⟩
  let μx : Measure (Phase d) := GKEK.gibbs U ε
  letI instCauchyEnergyPositiveTimeGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  let μfull : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hInt := kineticCauchyEnergyIntegrability U γ ε T hε hLip hU0 hConf
    f g κ u hdata hstrip' G hGmem
  rcases hInt with ⟨hU2Int, hκU2Int, hguInt, hG2Int⟩
  let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  have hχprofile := kineticCauchyEnergyCutoffProfile
  change ContDiff ℝ ∞ χ₀ ∧ Antitone χ₀ ∧
    (∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1) ∧
    (∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1) ∧
    (∀ s, 2 ≤ s → χ₀ s = 0) at hχprofile
  rcases hχprofile with ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  obtain ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, _, hϑmass⟩ :=
    kineticCauchyEnergyMollifier
  obtain ⟨C, hC, hcutBound⟩ := kineticCutoffBounds hd γ ε hγ hε χ₀
    hχsmooth hχmono hχrange hχone hχzero
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  have hRone (n : ℕ) : 1 ≤ Rseq n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    dsimp [Rseq]
    linarith
  have hRpos (n : ℕ) : 0 < Rseq n := lt_of_lt_of_le zero_lt_one (hRone n)
  let χseq : ℕ → Phase d → ℝ := fun n x => χ₀ (GKEK.ham U x / Rseq n)
  have hham : Continuous (GKEK.ham U) := kineticCauchyEnergyHamiltonianContinuous U hLip
  have hχcont (n : ℕ) : Continuous (χseq n) := by
    exact hχsmooth.continuous.comp (hham.div_const (Rseq n))
  have hχbound (n : ℕ) (x : Phase d) : ‖χseq n x‖ ≤ 1 := by
    have hham0 : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hχ := hχrange _ (div_nonneg hham0 (hRpos n).le)
    dsimp [χseq]
    rw [abs_of_nonneg hχ.1]
    exact hχ.2
  have hχpoint (x : Phase d) : Tendsto (fun n => χseq n x) atTop (𝓝 1) := by
    have hham0 : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (GKEK.ham U x)
    have heq : ∀ᶠ n in atTop, χseq n x = 1 := by
      filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      have hcast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have harg : GKEK.ham U x / Rseq n ≤ 1 := by
        dsimp [Rseq]
        apply (div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)).2
        linarith
      have harg0 : 0 ≤ GKEK.ham U x / Rseq n := div_nonneg hham0 (hRpos n).le
      exact hχone _ ⟨harg0, harg⟩
    have heq' : (fun n => χseq n x) =ᶠ[atTop] fun _ => (1 : ℝ) := by
      filter_upwards [heq] with n hn
      exact hn
    exact tendsto_const_nhds.congr' heq'.symm
  have hDiffConv {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ T) :
      Tendsto (fun n => ∫ x, χseq n x *
        ((u t x) ^ 2 - (u s x) ^ 2) ∂μx) atTop
        (𝓝 ((∫ x, (u t x) ^ 2 ∂μx) - (∫ x, (u s x) ^ 2 ∂μx))) := by
    have hweakCont' := hweakCont.1
    have hu_t : MemLp (u t) 2 μx := hweakCont' t ⟨le_of_lt (lt_trans hs hst), ht⟩
    have hu_s : MemLp (u s) 2 μx := hweakCont' s ⟨le_of_lt hs, le_trans (le_of_lt hst) ht⟩
    have hIt : Integrable (fun x => (u t x) ^ 2) μx := by
      simpa [Real.norm_eq_abs] using hu_t.integrable_norm_rpow (by norm_num) (by norm_num)
    have hIs : Integrable (fun x => (u s x) ^ 2) μx := by
      simpa [Real.norm_eq_abs] using hu_s.integrable_norm_rpow (by norm_num) (by norm_num)
    have hIdiff : Integrable (fun x => (u t x) ^ 2 - (u s x) ^ 2) μx := hIt.sub hIs
    have hDCT := kineticCauchyEnergySpatialDCT μx _ hIdiff χseq hχcont hχpoint hχbound
    simpa only [integral_sub hIt hIs] using hDCT
  intro s t hs hst ht
  have hDissConv := kineticCauchyEnergyPrefixDCT μx T s t hs hst ht
    (fun z => ‖G z‖ ^ 2) hG2Int χseq hχcont hχpoint hχbound
  have hAbsConv := kineticCauchyEnergyPrefixDCT μx T s t hs hst ht
    (fun z => κ z.2 * (u z.1 z.2) ^ 2) hκU2Int χseq hχcont hχpoint hχbound
  have hSourceConv := kineticCauchyEnergyPrefixDCT μx T s t hs hst ht
    (fun z => g z * u z.1 z.2) hguInt χseq hχcont hχpoint hχbound
  let F : ℕ → Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (Rseq n) x
  have hFcont (n : ℕ) : Continuous (F n) :=
    kineticCauchyEnergyLimitOperatorContinuous U γ ε (Rseq n) χ₀ (hRpos n) hLip hχsmooth
  have hFbound (n : ℕ) (x : Phase d) : ‖F n x‖ ≤ C := by
    have h := ((hcutBound U hLip hU0 hConf (Rseq n) (hRone n)).2.1 x)
    have hind : 0 ≤ Set.indicator
        {x : Phase d | Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n}
        (fun _ => (1 : ℝ)) x ∧ Set.indicator
          {x : Phase d | Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n}
          (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ {x : Phase d | Rseq n ≤ GKEK.ham U x ∧
          GKEK.ham U x ≤ 2 * Rseq n}
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]
    calc
      ‖F n x‖ = |F n x| := Real.norm_eq_abs _
      _ ≤ C * Set.indicator
          {x : Phase d | Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n}
          (fun _ => (1 : ℝ)) x := by simpa [F] using h
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hind.2 hC
      _ = C := by ring
  have hFzero (x : Phase d) : ∀ᶠ n in atTop, F n x = 0 := by
    have hham0 : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (GKEK.ham U x)
    filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
    have hcast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hRgt : GKEK.ham U x < Rseq n := by
      dsimp [Rseq]
      linarith
    have hshell : ¬ (Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n) :=
      not_and_of_not_left _ (not_le_of_gt hRgt)
    have h := ((hcutBound U hLip hU0 hConf (Rseq n) (hRone n)).2.1 x)
    have hzero : Set.indicator
        {x : Phase d | Rseq n ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * Rseq n}
        (fun _ => (1 : ℝ)) x = 0 := by
      simp [Set.indicator, hshell]
    have habs : |F n x| ≤ 0 := by
      simpa [F, hzero] using h
    exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))
  have hResidualConv := kineticCauchyEnergyResidualDCT μfull
    (fun z => (u z.1 z.2) ^ 2) hU2Int F hFcont C hFbound hFzero
  have hfixed (n : ℕ) : ∃ K : Set (Phase d), IsCompact K ∧
      ∀ s t, 0 < s → s < t → t ≤ T →
        (1 / 2) * ∫ x, χ₀ (GKEK.ham U x / Rseq n) *
            ((u t x) ^ 2 - (u s x) ^ 2) ∂μx +
          γ * ε * ∫ τ in Ioo s t, ∫ x,
            χ₀ (GKEK.ham U x / Rseq n) * ‖G (τ, x)‖ ^ 2 ∂μx ∂volume +
          ∫ τ in Ioo s t, ∫ x,
            χ₀ (GKEK.ham U x / Rseq n) * κ x * (u τ x) ^ 2 ∂μx ∂volume =
        ∫ τ in Ioo s t, ∫ x,
          χ₀ (GKEK.ham U x / Rseq n) * g (τ, x) * u τ x ∂μx ∂volume +
          (1 / 2) * ∫ τ in Ioo s t, ∫ x in K,
            (u τ x) ^ 2 * F n x ∂μx ∂volume := by
    simpa [F, μx] using kineticCauchyEnergyFixedCutoffLimit hd U γ ε T
      (Rseq n) hγ hε hT (hRpos n) hLip hU0 hConf f g κ u hdata hstrip' G hGmem hG
      χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
      hϑnonneg hϑsymm hϑmass
  let Kseq : ℕ → Set (Phase d) := fun n => Classical.choose (hfixed n)
  have hKseq (n : ℕ) : IsCompact (Kseq n) := (Classical.choose_spec (hfixed n)).1
  have hcutSeq (n : ℕ) : ∀ s t, 0 < s → s < t → t ≤ T →
      (1 / 2) * ∫ x, χ₀ (GKEK.ham U x / Rseq n) *
          ((u t x) ^ 2 - (u s x) ^ 2) ∂μx +
        γ * ε * ∫ τ in Ioo s t, ∫ x,
          χ₀ (GKEK.ham U x / Rseq n) * ‖G (τ, x)‖ ^ 2 ∂μx ∂volume +
        ∫ τ in Ioo s t, ∫ x,
          χ₀ (GKEK.ham U x / Rseq n) * κ x * (u τ x) ^ 2 ∂μx ∂volume =
      ∫ τ in Ioo s t, ∫ x,
        χ₀ (GKEK.ham U x / Rseq n) * g (τ, x) * u τ x ∂μx ∂volume +
        (1 / 2) * ∫ τ in Ioo s t, ∫ x in Kseq n,
          (u τ x) ^ 2 * F n x ∂μx ∂volume := by
    simpa [Kseq, F] using (Classical.choose_spec (hfixed n)).2
  let res : ℕ → ℝ := fun n =>
    ∫ τ in Ioo s t, ∫ x in Kseq n, (u τ x) ^ 2 * F n x ∂μx ∂volume
  have hresBound (n : ℕ) : ‖res n‖ ≤
      ∫ z, ‖(u z.1 z.2) ^ 2 * F n z.2‖ ∂μfull := by
    have hAint : Integrable (fun z : ℝ × Phase d =>
        (u z.1 z.2) ^ 2 * F n z.2) μfull := by
      have hmeas : AEStronglyMeasurable
          (fun z : ℝ × Phase d => (u z.1 z.2) ^ 2 * F n z.2) μfull := by
        exact hU2Int.aestronglyMeasurable.mul
          ((hFcont n).measurable.comp measurable_snd).aestronglyMeasurable
      apply (hU2Int.norm.const_mul C).mono' hmeas
      filter_upwards with z
      rw [norm_mul]
      calc
        ‖(u z.1 z.2) ^ 2‖ * ‖F n z.2‖ ≤ ‖(u z.1 z.2) ^ 2‖ * C :=
          mul_le_mul_of_nonneg_left (hFbound n z.2) (norm_nonneg _)
        _ = C * ‖(u z.1 z.2) ^ 2‖ := by ring
    exact kineticCauchyEnergyCompactPairingBound μx T s t hs hst ht (Kseq n)
      (fun z => (u z.1 z.2) ^ 2 * F n z.2) hAint
  have hresTendsto : Tendsto res atTop (𝓝 0) := by
    have hnorm : Tendsto (fun n => ‖res n‖) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
        hResidualConv
        (Filter.Eventually.of_forall fun n => norm_nonneg (res n))
        (Filter.Eventually.of_forall hresBound)
    exact (tendsto_zero_iff_norm_tendsto_zero).2 hnorm
  have hCutIdentity (n : ℕ) :
      (1 / 2) * ∫ x, χseq n x *
          ((u t x) ^ 2 - (u s x) ^ 2) ∂μx +
        γ * ε * ∫ τ in Ioo s t, ∫ x, χseq n x * ‖G (τ, x)‖ ^ 2
          ∂μx ∂volume +
        ∫ τ in Ioo s t, ∫ x, χseq n x * κ x * (u τ x) ^ 2
          ∂μx ∂volume =
      ∫ τ in Ioo s t, ∫ x, χseq n x * g (τ, x) * u τ x
        ∂μx ∂volume + (1 / 2) * res n := by
    have hmain := hcutSeq n s t hs hst ht
    simpa [χseq, F, res, μx] using hmain
  let lhs : ℕ → ℝ := fun n =>
      (1 / 2) * ∫ x, χseq n x * ((u t x) ^ 2 - (u s x) ^ 2) ∂μx +
        γ * ε * ∫ τ in Ioo s t, ∫ x, χseq n x * ‖G (τ, x)‖ ^ 2
          ∂μx ∂volume +
        ∫ τ in Ioo s t, ∫ x, χseq n x * κ x * (u τ x) ^ 2
          ∂μx ∂volume
  let rhs : ℕ → ℝ := fun n =>
      ∫ τ in Ioo s t, ∫ x, χseq n x * g (τ, x) * u τ x
        ∂μx ∂volume + (1 / 2) * res n
  have hLhs : Tendsto lhs atTop (𝓝 (
      (1 / 2) * ((∫ x, (u t x) ^ 2 ∂μx) - (∫ x, (u s x) ^ 2 ∂μx)) +
        γ * ε * ∫ τ in Ioo s t, ∫ x, ‖G (τ, x)‖ ^ 2 ∂μx ∂volume +
        ∫ τ in Ioo s t, ∫ x, κ x * (u τ x) ^ 2 ∂μx ∂volume)) := by
    have hhalf : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
      tendsto_const_nhds
    have hγε : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε)) := tendsto_const_nhds
    simpa [lhs, mul_assoc, add_assoc] using
      (hhalf.mul (hDiffConv hs hst ht)).add ((hγε.mul hDissConv).add hAbsConv)
  have hRhs : Tendsto rhs atTop (𝓝 (
      ∫ τ in Ioo s t, ∫ x, g (τ, x) * u τ x ∂μx ∂volume)) := by
    have hhalf : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
      tendsto_const_nhds
    have hresHalf : Tendsto (fun n => (1 / 2 : ℝ) * res n) atTop (𝓝 0) := by
      simpa using hhalf.mul hresTendsto
    simpa [rhs, mul_assoc, add_assoc] using hSourceConv.add hresHalf
  have hseqEq : lhs =ᶠ[atTop] rhs := Filter.Eventually.of_forall hCutIdentity
  have hlim := tendsto_nhds_unique (hLhs.congr' hseqEq) hRhs
  simpa [lhs, rhs, μx] using hlim

private theorem kineticCauchyEnergyTimeLowerEndpointDCT {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T t : ℝ) (htT : t ≤ T)
    (sseq : ℕ → ℝ) (hspos : ∀ n, 0 < sseq n)
    (hsLim : Tendsto sseq atTop (𝓝 0))
    (a : ℝ × X → ℝ)
    (ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μx)) :
    Tendsto (fun n => ∫ τ in Ioo (sseq n) t, ∫ x, a (τ, x) ∂μx ∂volume)
      atTop (𝓝 (∫ τ in Ioo 0 t, ∫ x, a (τ, x) ∂μx ∂volume)) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let b : ℝ → ℝ := fun τ => ∫ x, a (τ, x) ∂μx
  have hb : Integrable b μt := by simpa [b, μt] using ha.integral_prod_left
  let e : ℕ → ℝ → ℝ := fun n τ =>
    Set.indicator (Ioo (sseq n) t) (fun _ => (1 : ℝ)) τ
  let e0 : ℝ → ℝ := fun τ => Set.indicator (Ioo 0 t) (fun _ => (1 : ℝ)) τ
  let A : ℕ → ℝ → ℝ := fun n τ => e n τ * b τ
  let A0 : ℝ → ℝ := fun τ => e0 τ * b τ
  have heMeas (n : ℕ) : Measurable (e n) := by
    exact measurable_const.indicator measurableSet_Ioo
  have he0Meas : Measurable e0 := measurable_const.indicator measurableSet_Ioo
  have hAmeas (n : ℕ) : AEStronglyMeasurable (A n) μt := by
    exact (heMeas n).aestronglyMeasurable.mul hb.aestronglyMeasurable
  have hA0meas : AEStronglyMeasurable A0 μt :=
    he0Meas.aestronglyMeasurable.mul hb.aestronglyMeasurable
  have hebound (n : ℕ) (τ : ℝ) : ‖e n τ‖ ≤ 1 := by
    dsimp [e, Set.indicator]
    split_ifs <;> norm_num
  have he0bound (τ : ℝ) : ‖e0 τ‖ ≤ 1 := by
    dsimp [e0, Set.indicator]
    split_ifs <;> norm_num
  have hAbound (n : ℕ) : ∀ᵐ τ ∂μt, ‖A n τ‖ ≤ ‖b τ‖ := by
    filter_upwards with τ
    dsimp [A]
    rw [abs_mul]
    calc
      |e n τ| * |b τ| ≤ 1 * |b τ| := by
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hebound n τ)
          (abs_nonneg _)
      _ = ‖b τ‖ := one_mul _
  have hA0bound : ∀ᵐ τ ∂μt, ‖A0 τ‖ ≤ ‖b τ‖ := by
    filter_upwards with τ
    dsimp [A0]
    rw [abs_mul]
    calc
      |e0 τ| * |b τ| ≤ 1 * |b τ| := by
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using he0bound τ)
          (abs_nonneg _)
      _ = ‖b τ‖ := one_mul _
  have hAint (n : ℕ) : Integrable (A n) μt := by
    apply hb.norm.mono' (hAmeas n)
    exact hAbound n
  have hA0int : Integrable A0 μt := by
    apply hb.norm.mono' hA0meas
    exact hA0bound
  have hEqEventually (τ : ℝ) : ∀ᶠ n in atTop, e n τ = e0 τ := by
    by_cases hτ0 : 0 < τ
    · by_cases hτt : τ < t
      · have hnear : ∀ᶠ n in atTop, sseq n < τ := by
          have hδ : 0 < τ / 2 := by linarith
          filter_upwards [hsLim.eventually (Metric.ball_mem_nhds 0 hδ)] with n hn
          have hn' : |sseq n| < τ / 2 := by simpa [Real.dist_eq] using hn
          linarith [abs_lt.mp hn']
        filter_upwards [hnear] with n hn
        simp [e, e0, Set.indicator, hτ0, hτt, hn]
      · have htτ : t ≤ τ := le_of_not_gt hτt
        filter_upwards with n
        simp [e, e0, Set.indicator, hτt]
    · have hτle : τ ≤ 0 := le_of_not_gt hτ0
      filter_upwards with n
      have hsnτ : ¬ sseq n < τ := not_lt_of_ge (le_trans hτle (hspos n).le)
      simp [e, e0, Set.indicator, hτle, hsnτ]
  have hpoint : ∀ᵐ τ ∂μt, Tendsto (fun n => A n τ) atTop (𝓝 (A0 τ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
    have hev : (fun n => A n τ) =ᶠ[atTop] fun _ => A0 τ := by
      filter_upwards [hEqEventually τ] with n hn
      simp [A, A0, hn]
    exact tendsto_const_nhds.congr' hev.symm
  have hDCT : Tendsto (fun n => ∫ τ, A n τ ∂μt) atTop
      (𝓝 (∫ τ, A0 τ ∂μt)) :=
    tendsto_integral_filter_of_dominated_convergence (bound := fun τ => ‖b τ‖)
      (Eventually.of_forall hAmeas) (Eventually.of_forall hAbound) hb.norm hpoint
  have htimeSubset (n : ℕ) : Ioo (sseq n) t ⊆ Ioo 0 T := by
    intro τ hτ
    exact ⟨lt_trans (hspos n) hτ.1, hτ.2.trans_le htT⟩
  have hrestrict (n : ℕ) : μt.restrict (Ioo (sseq n) t) =
      volume.restrict (Ioo (sseq n) t) := by
    rw [Measure.restrict_restrict measurableSet_Ioo]
    congr 1
    exact Set.inter_eq_left.mpr (htimeSubset n)
  have hrestrict0 : μt.restrict (Ioo 0 t) = volume.restrict (Ioo 0 t) := by
    rw [Measure.restrict_restrict measurableSet_Ioo]
    congr 1
    apply Set.inter_eq_left.mpr
    intro τ hτ
    rcases hτ with ⟨hτ0, hτt⟩
    exact ⟨hτ0, hτt.trans_le htT⟩
  have hseqIntegral (n : ℕ) :
      (∫ τ, A n τ ∂μt) = ∫ τ in Ioo (sseq n) t, b τ ∂volume := by
    have hfun : A n = (Ioo (sseq n) t).indicator b := by
      funext τ
      by_cases hτ : sseq n < τ ∧ τ < t <;> simp [A, e, Set.indicator, hτ]
    calc
      ∫ τ, A n τ ∂μt = ∫ τ, (Ioo (sseq n) t).indicator b τ ∂μt := by
        rw [hfun]
      _ = ∫ τ in Ioo (sseq n) t, b τ ∂μt := integral_indicator measurableSet_Ioo
      _ = ∫ τ in Ioo (sseq n) t, b τ ∂volume := by rw [hrestrict n]
  have hlimitIntegral :
      (∫ τ, A0 τ ∂μt) = ∫ τ in Ioo 0 t, b τ ∂volume := by
    have hfun : A0 = (Ioo 0 t).indicator b := by
      funext τ
      by_cases hτ : 0 < τ ∧ τ < t <;> simp [A0, e0, Set.indicator, hτ]
    calc
      ∫ τ, A0 τ ∂μt = ∫ τ, (Ioo 0 t).indicator b τ ∂μt := by rw [hfun]
      _ = ∫ τ in Ioo 0 t, b τ ∂μt := integral_indicator measurableSet_Ioo
      _ = ∫ τ in Ioo 0 t, b τ ∂volume := by rw [hrestrict0]
  have hDCT' := hDCT.congr' (Filter.Eventually.of_forall hseqIntegral)
  rw [hlimitIntegral] at hDCT'
  simpa [b] using hDCT'

set_option linter.style.haveILetI false in
private theorem kineticCauchyEnergyInitialSliceLimit {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hT : 0 < T)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (sseq : ℕ → ℝ) (hspos : ∀ n, 0 < sseq n) (hsle : ∀ n, sseq n ≤ T)
    (hsLim : Tendsto sseq atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, (u (sseq n) x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 (∫ x, f x ^ 2 ∂GKEK.gibbs U ε)) := by
  classical
  rcases hstrip with ⟨_, _, _, hweakCont, htrace, _, hstrong⟩
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  letI instCauchyEnergyInitialSliceSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hfMem : MemLp f 2 μ := by
    have huMem := hweakCont.1 0 ⟨le_rfl, hT.le⟩
    simpa [μ] using (memLp_congr_ae htrace).1 huMem
  have hseqWithin : Tendsto sseq atTop (nhdsWithin 0 (Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hsLim, Filter.Eventually.of_forall fun n => hspos n⟩
  have hstrongSeq := hstrong.comp hseqWithin
  let q : ℕ → ℝ := fun n =>
    (eLpNorm (fun x => u (sseq n) x - f x) 2 μ).toReal
  have hq : Tendsto q atTop (𝓝 0) := by
    apply (ENNReal.tendsto_toReal_zero_iff
      (f := fun n => eLpNorm (fun x => u (sseq n) x - f x) 2 μ)
      (hf := by
        intro n
        have huMem : MemLp (u (sseq n)) 2 μ := by
          exact hweakCont.1 (sseq n) ⟨(hspos n).le, hsle n⟩
        exact (huMem.sub hfMem).eLpNorm_ne_top)).2
    exact hstrongSeq
  let E : ℕ → ℝ := fun n => ∫ x, (u (sseq n) x) ^ 2 ∂μ
  let Ef : ℝ := ∫ x, f x ^ 2 ∂μ
  have hEnergyBound (n : ℕ) :
      |E n - Ef| ≤ q n * lpNorm f (2 : ℝ≥0∞) μ * 2 + q n ^ 2 := by
    have huMem : MemLp (u (sseq n)) 2 μ := by
      exact hweakCont.1 (sseq n) ⟨(hspos n).le, hsle n⟩
    have hdMem : MemLp (fun x => u (sseq n) x - f x) 2 μ := huMem.sub hfMem
    have hpMem : MemLp (fun x => u (sseq n) x + f x) 2 μ := huMem.add hfMem
    have hUsSq : Integrable (fun x => (u (sseq n) x) ^ 2) μ := by
      simpa [Real.norm_eq_abs] using huMem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hfSq : Integrable (fun x => f x ^ 2) μ := by
      simpa [Real.norm_eq_abs] using hfMem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hpoint (x : Phase d) :
        (u (sseq n) x) ^ 2 - f x ^ 2 =
          (u (sseq n) x - f x) * (u (sseq n) x + f x) := by ring
    have hEq : E n - Ef = ∫ x, (u (sseq n) x) ^ 2 - f x ^ 2 ∂μ := by
      dsimp [E, Ef]
      rw [integral_sub hUsSq hfSq]
    have hpair := kineticCauchyEnergy_l2PairingBound hdMem hpMem
    have hbound : |E n - Ef| ≤
        lpNorm (fun x => u (sseq n) x - f x) 2 μ *
          lpNorm (fun x => u (sseq n) x + f x) 2 μ := by
      calc
        |E n - Ef| = ‖∫ x, (u (sseq n) x) ^ 2 - f x ^ 2 ∂μ‖ := by
          rw [← hEq, Real.norm_eq_abs]
        _ ≤ ∫ x, ‖(u (sseq n) x) ^ 2 - f x ^ 2‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ x, ‖u (sseq n) x - f x‖ * ‖u (sseq n) x + f x‖ ∂μ := by
          apply integral_congr_ae
          filter_upwards with x
          rw [hpoint x, norm_mul]
        _ ≤ lpNorm (fun x => u (sseq n) x - f x) 2 μ *
            lpNorm (fun x => u (sseq n) x + f x) 2 μ := hpair
    have hdiffLp : lpNorm (fun x => u (sseq n) x - f x) 2 μ = q n := by
      dsimp [q]
      rw [← toReal_eLpNorm]
    have hUsLp : lpNorm (u (sseq n)) 2 μ ≤ q n + lpNorm f 2 μ := by
      have hrepr : (fun x => u (sseq n) x) =
          (fun x => (u (sseq n) x - f x) + f x) := by
        funext x
        ring
      change lpNorm (fun x => u (sseq n) x) 2 μ ≤ _
      rw [hrepr]
      calc
        _ ≤ lpNorm (fun x => u (sseq n) x - f x) 2 μ + lpNorm f 2 μ :=
          lpNorm_add_le hdMem (by norm_num)
        _ = q n + lpNorm f 2 μ := by rw [hdiffLp]
    have hplusLp : lpNorm (fun x => u (sseq n) x + f x) 2 μ ≤
        q n + 2 * lpNorm f 2 μ := by
      calc
        _ ≤ lpNorm (u (sseq n)) 2 μ + lpNorm f 2 μ := lpNorm_add_le huMem (by norm_num)
        _ ≤ q n + lpNorm f 2 μ + lpNorm f 2 μ := by linarith [hUsLp]
        _ = q n + 2 * lpNorm f 2 μ := by ring
    rw [hdiffLp] at hbound
    calc
      |E n - Ef| ≤ q n * lpNorm (fun x => u (sseq n) x + f x) 2 μ := hbound
      _ ≤ q n * (q n + 2 * lpNorm f 2 μ) :=
        mul_le_mul_of_nonneg_left hplusLp (by positivity)
      _ = q n * lpNorm f 2 μ * 2 + q n ^ 2 := by ring
  have hsmall : ∀ᶠ n in atTop, q n ≤ 1 := by
    filter_upwards [hq.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1))]
      with n hn
    have hn' : |q n| < 1 := by simpa [Real.dist_eq] using hn
    exact (abs_lt.mp hn').2.le
  let C : ℝ := lpNorm f (2 : ℝ≥0∞) μ * 2 + 1
  have herror : Tendsto (fun n => q n * C) atTop (𝓝 0) := by
    simpa [C] using hq.mul_const C
  have herrSmall : ∀ᶠ n in atTop, |E n - Ef| ≤ q n * C := by
    filter_upwards [hsmall] with n hn
    have hqnonneg : 0 ≤ q n := by positivity
    have hqSq : q n ^ 2 ≤ q n := by nlinarith
    calc
      |E n - Ef| ≤ q n * lpNorm f 2 μ * 2 + q n ^ 2 := hEnergyBound n
      _ ≤ q n * lpNorm f 2 μ * 2 + q n := by linarith [hqSq]
      _ = q n * C := by dsimp [C]; ring
  have hlo : Tendsto (fun n => Ef - q n * C) atTop (𝓝 Ef) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => Ef) atTop (𝓝 Ef)).sub herror
  have hhi : Tendsto (fun n => Ef + q n * C) atTop (𝓝 Ef) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => Ef) atTop (𝓝 Ef)).add herror
  have hlow : ∀ᶠ n in atTop, Ef - q n * C ≤ E n := by
    filter_upwards [herrSmall] with n hn
    have := (abs_le.mp hn).1
    dsimp [E, Ef] at *
    linarith
  have hhigh : ∀ᶠ n in atTop, E n ≤ Ef + q n * C := by
    filter_upwards [herrSmall] with n hn
    have := (abs_le.mp hn).2
    dsimp [E, Ef] at *
    linarith
  simpa [E, Ef, μ] using tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi hlow hhigh

private theorem kineticCauchyEnergyTimeIntegralAdd {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T s t c : ℝ) (hs : 0 ≤ s) (ht : t ≤ T)
    (a b : ℝ × X → ℝ)
    (ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μx))
    (hb : Integrable b ((volume.restrict (Ioo 0 T)).prod μx)) :
    ∫ τ in Ioo s t, (c * ∫ x, a (τ, x) ∂μx + ∫ x, b (τ, x) ∂μx) ∂volume =
      ∫ τ in Ioo s t, ∫ x, (c * a (τ, x) + b (τ, x)) ∂μx ∂volume := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μst : Measure ℝ := volume.restrict (Ioo s t)
  have hstSub : Ioo s t ⊆ Ioo 0 T := by
    intro τ hτ
    exact ⟨lt_of_le_of_lt hs hτ.1, hτ.2.trans_le ht⟩
  have hμst : μst ≤ μT := Measure.restrict_mono_set volume hstSub
  have haTime : Integrable (fun τ => ∫ x, a (τ, x) ∂μx) μT := by
    simpa [μT] using ha.integral_prod_left
  have hbTime : Integrable (fun τ => ∫ x, b (τ, x) ∂μx) μT := by
    simpa [μT] using hb.integral_prod_left
  have haTime' : Integrable (fun τ => ∫ x, a (τ, x) ∂μx) μst :=
    haTime.mono_measure hμst
  have hbTime' : Integrable (fun τ => ∫ x, b (τ, x) ∂μx) μst :=
    hbTime.mono_measure hμst
  have hprodLe : μst.prod μx ≤ μT.prod μx := Measure.prod_mono hμst le_rfl
  have ha' : Integrable a (μst.prod μx) := ha.mono_measure hprodLe
  have hb' : Integrable b (μst.prod μx) := hb.mono_measure hprodLe
  change (∫ τ, (c * (∫ x, a (τ, x) ∂μx) + ∫ x, b (τ, x) ∂μx) ∂μst) =
    ∫ τ, ∫ x, (c * a (τ, x) + b (τ, x)) ∂μx ∂μst
  rw [integral_add (haTime'.const_mul c) hbTime']
  have hdouble := integral_integral_add (ha'.const_mul c) hb'
  have hscale : (∫ τ, ∫ x, c * a (τ, x) ∂μx ∂μst) =
      c * (∫ τ, ∫ x, a (τ, x) ∂μx ∂μst) := by
    simp only [integral_const_mul]
  rw [integral_const_mul, ← hscale, ← hdouble]

private theorem kineticCauchyEnergyTimeIntegralSplit {X : Type*}
    [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
    (μx : Measure X) [SFinite μx] (T s t c : ℝ) (hs : 0 ≤ s) (ht : t ≤ T)
    (a b : ℝ × X → ℝ)
    (ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μx))
    (hb : Integrable b ((volume.restrict (Ioo 0 T)).prod μx)) :
    ∫ τ in Ioo s t, (c * ∫ x, a (τ, x) ∂μx + ∫ x, b (τ, x) ∂μx) ∂volume =
      c * (∫ τ in Ioo s t, ∫ x, a (τ, x) ∂μx ∂volume) +
        ∫ τ in Ioo s t, ∫ x, b (τ, x) ∂μx ∂volume := by
  let μT : Measure ℝ := volume.restrict (Ioo 0 T)
  let μst : Measure ℝ := volume.restrict (Ioo s t)
  have hstSub : Ioo s t ⊆ Ioo 0 T := by
    intro τ hτ
    exact ⟨lt_of_le_of_lt hs hτ.1, hτ.2.trans_le ht⟩
  have hμst : μst ≤ μT := Measure.restrict_mono_set volume hstSub
  have haTime : Integrable (fun τ => ∫ x, a (τ, x) ∂μx) μT := by
    simpa [μT] using ha.integral_prod_left
  have hbTime : Integrable (fun τ => ∫ x, b (τ, x) ∂μx) μT := by
    simpa [μT] using hb.integral_prod_left
  have haTime' : Integrable (fun τ => ∫ x, a (τ, x) ∂μx) μst :=
    haTime.mono_measure hμst
  have hbTime' : Integrable (fun τ => ∫ x, b (τ, x) ∂μx) μst :=
    hbTime.mono_measure hμst
  change (∫ τ, (c * (∫ x, a (τ, x) ∂μx) + ∫ x, b (τ, x) ∂μx) ∂μst) = _
  rw [integral_add (haTime'.const_mul c) hbTime', integral_const_mul]

set_option linter.style.haveILetI false in
/-- Equation (ca:eq:kinetic-cauchy-energy). -/
theorem kineticCauchyEnergy {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G) :
    ∀ t, t ∈ Icc 0 T →
      (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t,
          (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
            ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
      (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
        ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
  classical
  rcases hstrip with ⟨hweak, hbounded, hgraph, hweakCont, htrace, hbound, hstrong⟩
  let hstrip' : LionsFiniteStripOutput U γ ε T f g κ u :=
    ⟨hweak, hbounded, hgraph, hweakCont, htrace, hbound, hstrong⟩
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  letI instCauchyEnergyGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  intro t ht
  by_cases ht0 : t = 0
  · subst t
    have huMem : MemLp (u 0) 2 μ := hweakCont.1 0 ⟨le_rfl, hT.le⟩
    have hfMem : MemLp f 2 μ := by
      simpa [μ] using (memLp_congr_ae htrace).1 huMem
    have huSq : Integrable (fun x => (u 0 x) ^ 2) μ := by
      simpa [Real.norm_eq_abs] using huMem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hfSq : Integrable (fun x => f x ^ 2) μ := by
      simpa [Real.norm_eq_abs] using hfMem.integrable_norm_rpow (by norm_num) (by norm_num)
    have hEnergy : ∫ x, (u 0 x) ^ 2 ∂μ = ∫ x, f x ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [htrace] with x hx
      rw [hx]
    simp [μ, hEnergy]
  · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have htT : t ≤ T := ht.2
    let sseq : ℕ → ℝ := fun n => t / ((n : ℝ) + 2)
    have hspos (n : ℕ) : 0 < sseq n := by
      dsimp [sseq]
      positivity
    have hslt (n : ℕ) : sseq n < t := by
      dsimp [sseq]
      have hn : (1 : ℝ) < (n : ℝ) + 2 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        linarith
      exact (div_lt_self htpos hn)
    have hsle (n : ℕ) : sseq n ≤ T := (hslt n).le.trans htT
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt b
      filter_upwards [eventually_atTop.2 ⟨N, fun n hn => hn⟩] with n hn
      have hcast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hsLim : Tendsto sseq atTop (𝓝 0) := by
      have hinv := tendsto_inv_atTop_zero.comp hden
      simpa [sseq, div_eq_mul_inv, mul_comm] using tendsto_const_nhds.mul hinv
    have hinitial := kineticCauchyEnergyInitialSliceLimit U γ ε T hT f g κ u
      hstrip' sseq hspos hsle hsLim
    have hInt := kineticCauchyEnergyIntegrability U γ ε T hε hLip hU0 hConf
      f g κ u hdata hstrip' G hGmem
    rcases hInt with ⟨hU2Int, hκU2Int, hguInt, hG2Int⟩
    let a : ℝ × Phase d → ℝ := fun z =>
      γ * ε * ‖G z‖ ^ 2 + κ z.2 * (u z.1 z.2) ^ 2
    have ha : Integrable a ((volume.restrict (Ioo 0 T)).prod μ) := by
      dsimp [a, μ]
      exact (hG2Int.const_mul (γ * ε)).add hκU2Int
    have hDissLim := kineticCauchyEnergyTimeLowerEndpointDCT μ T t htT
      sseq hspos hsLim a ha
    have hSourceLim := kineticCauchyEnergyTimeLowerEndpointDCT μ T t htT
      sseq hspos hsLim (fun z => g z * u z.1 z.2) hguInt
    let diss : ℕ → ℝ := fun n =>
      ∫ s in Ioo (sseq n) t,
        (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂μ +
          ∫ x, κ x * (u s x) ^ 2 ∂μ) ∂volume
    let src : ℕ → ℝ := fun n =>
      ∫ s in Ioo (sseq n) t, ∫ x, g (s, x) * u s x ∂μ ∂volume
    have hDissEq (n : ℕ) : diss n = ∫ s in Ioo (sseq n) t, ∫ x, a (s, x) ∂μ ∂volume := by
      have h := kineticCauchyEnergyTimeIntegralAdd μ T (sseq n) t (γ * ε)
        (hspos n).le htT (fun z => ‖G z‖ ^ 2)
        (fun z => κ z.2 * (u z.1 z.2) ^ 2) hG2Int hκU2Int
      simpa [diss, a, mul_assoc, μ] using h
    have hDissSplit (n : ℕ) : diss n =
        γ * ε * (∫ s in Ioo (sseq n) t, ∫ x, ‖G (s, x)‖ ^ 2 ∂μ ∂volume) +
          ∫ s in Ioo (sseq n) t, ∫ x, κ x * (u s x) ^ 2 ∂μ ∂volume := by
      have h := kineticCauchyEnergyTimeIntegralSplit μ T (sseq n) t (γ * ε)
        (hspos n).le htT (fun z => ‖G z‖ ^ 2)
        (fun z => κ z.2 * (u z.1 z.2) ^ 2) hG2Int hκU2Int
      simpa [diss, μ] using h
    have hDissLim' : Tendsto diss atTop
        (𝓝 (∫ s in Ioo 0 t, ∫ x, a (s, x) ∂μ ∂volume)) := by
      apply hDissLim.congr'
      exact Filter.Eventually.of_forall fun n => (hDissEq n).symm
    have hSrcLim' : Tendsto src atTop
        (𝓝 (∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂μ ∂volume)) := by
      simpa [src, μ] using hSourceLim
    let lhs : ℕ → ℝ := fun n =>
      (1 / 2) * ∫ x, (u t x) ^ 2 ∂μ + diss n
    let rhs : ℕ → ℝ := fun n =>
      (1 / 2) * ∫ x, (u (sseq n) x) ^ 2 ∂μ + src n
    have hIdentity (n : ℕ) : lhs n = rhs n := by
      have hPos := kineticCauchyEnergyPositiveTimeIdentity hd U γ ε T hγ hε hT
        hLip hU0 hConf f g κ u hdata hstrip' G hGmem hG
        (sseq n) t (hspos n) (hslt n) htT
      have hDiss := hDissSplit n
      change (1 / 2) * ∫ x, (u t x) ^ 2 ∂μ + diss n =
        (1 / 2) * ∫ x, (u (sseq n) x) ^ 2 ∂μ + src n
      have hPos' :
          (1 / 2) * ((∫ x, (u t x) ^ 2 ∂μ) - (∫ x, (u (sseq n) x) ^ 2 ∂μ)) +
            γ * ε * ∫ s in Ioo (sseq n) t, ∫ x, ‖G (s, x)‖ ^ 2 ∂μ ∂volume +
            ∫ s in Ioo (sseq n) t, ∫ x, κ x * (u s x) ^ 2 ∂μ ∂volume =
          ∫ s in Ioo (sseq n) t, ∫ x, g (s, x) * u s x ∂μ ∂volume := by
        simpa [μ] using hPos
      dsimp [src]
      linarith [hPos', hDiss]
    have hLhsLim : Tendsto lhs atTop
        (𝓝 ((1 / 2) * ∫ x, (u t x) ^ 2 ∂μ + ∫ s in Ioo 0 t, ∫ x, a (s, x) ∂μ ∂volume)) := by
      simpa [lhs] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 / 2) * ∫ x, (u t x) ^ 2 ∂μ) atTop
          (𝓝 ((1 / 2) * ∫ x, (u t x) ^ 2 ∂μ))).add hDissLim'
    have hRhsLim : Tendsto rhs atTop
        (𝓝 ((1 / 2) * ∫ x, f x ^ 2 ∂μ + ∫ s in Ioo 0 t,
          ∫ x, g (s, x) * u s x ∂μ ∂volume)) := by
      have hInitialHalf : Tendsto (fun n => (1 / 2) *
          ∫ x, (u (sseq n) x) ^ 2 ∂μ) atTop
          (𝓝 ((1 / 2) * ∫ x, f x ^ 2 ∂μ)) := by
        have hconst : Tendsto (fun _ : ℕ => (1 / 2 : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) :=
          tendsto_const_nhds
        simpa using hconst.mul hinitial
      simpa [rhs] using hInitialHalf.add hSrcLim'
    have hseqEq : lhs =ᶠ[atTop] rhs := Filter.Eventually.of_forall hIdentity
    have hlim := tendsto_nhds_unique (hLhsLim.congr' hseqEq) hRhsLim
    have hfinal := hlim
    dsimp [μ] at hfinal ⊢
    calc
      (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
          ∫ s in Ioo 0 t,
            (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
              ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
          (1 / 2) * ∫ x, (u t x) ^ 2 ∂μ +
            ∫ s in Ioo 0 t, ∫ x, a (s, x) ∂μ ∂volume := by
              rw [kineticCauchyEnergyTimeIntegralAdd μ T 0 t (γ * ε)
                (by positivity) htT (fun z => ‖G z‖ ^ 2)
                (fun z => κ z.2 * (u z.1 z.2) ^ 2) hG2Int hκU2Int]
      _ = (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
            ∫ s in Ioo 0 t, ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
              simpa [μ] using hfinal

end GKEK.Internal.Cauchy

end
