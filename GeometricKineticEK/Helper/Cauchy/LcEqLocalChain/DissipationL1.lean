/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! # L¹ convergence of the localized dissipation density -/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsLocalChainEventualLpTwo
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (G : α → E) (P : ℕ → α → E)
    (hG : MemLp G 2 μ)
    (hP : Tendsto (fun n => eLpNorm (P n - G) 2 μ) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemLp (P n) 2 μ := by
  have hsmall : ∀ᶠ n in atTop, eLpNorm (P n - G) 2 μ < 1 :=
    hP.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  filter_upwards [hsmall] with n hn
  have hdiff : MemLp (P n - G) 2 μ := by
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hsum := hdiff.add hG
  have heq : (fun x => P n x) =ᵐ[μ]
      (fun x => (P n x - G x) + G x) := by
    filter_upwards [] with x
    simp
  exact (memLp_congr_ae heq).2 hsum

private theorem lionsLocalChainNormSqL1
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (G : α → E) (P : ℕ → α → E)
    (hG : MemLp G 2 μ) (hP : ∀ᶠ n in atTop, MemLp (P n) 2 μ)
    (hconv : Tendsto (fun n => eLpNorm (P n - G) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => ‖P n x‖ ^ 2 - ‖G x‖ ^ 2) 1 μ) atTop (𝓝 0) := by
  have hdiffConv : Tendsto
      (fun n => eLpNorm (fun x => ‖P n x - G x‖) 2 μ) atTop (𝓝 0) := by
    refine hconv.congr' ?_
    filter_upwards [hP] with n hPn
    exact (eLpNorm_norm (P n - G) (hPn.sub hG).aestronglyMeasurable).symm
  have hCtop : (1 + 2 * eLpNorm G 2 μ) ≠ (∞ : ℝ≥0∞) := by
    apply ENNReal.add_ne_top.mpr
    exact ⟨by simp, ENNReal.mul_ne_top (by norm_num) hG.eLpNorm_lt_top.ne⟩
  let C : ℝ≥0∞ := 1 + 2 * eLpNorm G 2 μ
  have hsmall : ∀ᶠ n in atTop, eLpNorm (P n - G) 2 μ < 1 :=
    hconv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hsumBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => ‖P n x‖ + ‖G x‖) 2 μ ≤ C := by
    filter_upwards [hP, hsmall] with n hPn hn
    have htriangle : eLpNorm (P n) 2 μ ≤
        eLpNorm (P n - G) 2 μ + eLpNorm G 2 μ := by
      calc
        eLpNorm (P n) 2 μ = eLpNorm ((P n - G) + G) 2 μ := by
          apply eLpNorm_congr_ae
          filter_upwards with x
          simp
        _ ≤ eLpNorm (P n - G) 2 μ + eLpNorm G 2 μ :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    calc
      eLpNorm (fun x => ‖P n x‖ + ‖G x‖) 2 μ ≤
          eLpNorm (fun x => ‖P n x‖) 2 μ + eLpNorm (fun x => ‖G x‖) 2 μ :=
        eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      _ = eLpNorm (P n) 2 μ + eLpNorm G 2 μ := by
        exact congrArg₂ (· + ·)
          (eLpNorm_norm (P n) hPn.aestronglyMeasurable)
          (eLpNorm_norm G hG.aestronglyMeasurable)
      _ ≤ (eLpNorm (P n - G) 2 μ + eLpNorm G 2 μ) + eLpNorm G 2 μ :=
        add_le_add htriangle le_rfl
      _ ≤ C := by
        dsimp [C]
        calc
          (eLpNorm (P n - G) 2 μ + eLpNorm G 2 μ) + eLpNorm G 2 μ ≤
              (1 + eLpNorm G 2 μ) + eLpNorm G 2 μ :=
            add_le_add (add_le_add hn.le le_rfl) le_rfl
          _ = 1 + 2 * eLpNorm G 2 μ := by rw [two_mul]; ring
  have hprodBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => ‖P n x - G x‖ * (‖P n x‖ + ‖G x‖)) 1 μ ≤
        eLpNorm (fun x => ‖P n x - G x‖) 2 μ * C := by
    filter_upwards [hsumBound] with n hn
    calc
      eLpNorm (fun x => ‖P n x - G x‖ * (‖P n x‖ + ‖G x‖)) 1 μ ≤
          eLpNorm (fun x => ‖P n x - G x‖) 2 μ *
            eLpNorm (fun x => ‖P n x‖ + ‖G x‖) 2 μ := by
        simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos
          (fun x y : ℝ => x * y) (1 : NNReal) continuous_mul
          (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
      _ ≤ eLpNorm (fun x => ‖P n x - G x‖) 2 μ * C := by gcongr
  have hpoint (n : ℕ) (x : α) :
      ‖‖P n x‖ ^ 2 - ‖G x‖ ^ 2‖ ≤
        ‖P n x - G x‖ * (‖P n x‖ + ‖G x‖) := by
    let a := ‖P n x‖
    let b := ‖G x‖
    have hab : |a - b| ≤ ‖P n x - G x‖ := abs_norm_sub_norm_le _ _
    have hsum : 0 ≤ a + b := add_nonneg (norm_nonneg _) (norm_nonneg _)
    have hfactor : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    calc
      ‖a ^ 2 - b ^ 2‖ = |a ^ 2 - b ^ 2| := by rw [Real.norm_eq_abs]
      _ = |a - b| * (a + b) := by rw [hfactor, abs_mul, abs_of_nonneg hsum]
      _ ≤ ‖P n x - G x‖ * (a + b) :=
        mul_le_mul_of_nonneg_right hab hsum
      _ = ‖P n x - G x‖ * (‖P n x‖ + ‖G x‖) := by rfl
  have hpointNorm (n : ℕ) (x : α) :
      ‖‖P n x‖ ^ 2 - ‖G x‖ ^ 2‖ ≤
        ‖‖P n x - G x‖ * (‖P n x‖ + ‖G x‖)‖ := by
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (add_nonneg
      (norm_nonneg _) (norm_nonneg _)))]
    exact hpoint n x
  have hle : ∀ᶠ n in atTop,
      eLpNorm (fun x => ‖P n x‖ ^ 2 - ‖G x‖ ^ 2) 1 μ ≤
        eLpNorm (fun x => ‖P n x - G x‖ * (‖P n x‖ + ‖G x‖)) 1 μ := by
    filter_upwards [hP] with n hPn
    exact eLpNorm_mono_ae (p := (1 : ℝ≥0∞))
      ((hPn.aestronglyMeasurable.norm.pow 2).sub
        (hG.aestronglyMeasurable.norm.pow 2))
      (ae_of_all _ (hpointNorm n))
  have hupper : Tendsto
      (fun n => eLpNorm (fun x => ‖P n x - G x‖) 2 μ * C)
      atTop (𝓝 0) := by
    simpa [C] using ENNReal.Tendsto.mul_const hdiffConv (Or.inr hCtop)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => bot_le) (by
      filter_upwards [hle, hprodBound] with n hn hprod
      exact hn.trans hprod)

private theorem lionsLocalChainWeightedCompositionL1
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : ℝ → ℝ) (hf : Continuous f) (u : α → ℝ) (v : ℕ → α → ℝ)
    (g : α → ℝ) (hu : AEStronglyMeasurable u μ)
    (hv : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) μ)
    (hg : Integrable g μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖f (v n x) - f (u x)‖ ≤ C)
    (hconv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => (f (v n x) - f (u x)) * g x) 1 μ)
        atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, Integrable
        (fun x => (f (v n x) - f (u x)) * g x) μ := by
  have hmeasure : TendstoInMeasure μ v atTop u :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hconv
  have hpointConverges (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ ms : ℕ → ℕ, StrictMono ms ∧
        ∀ᵐ x ∂μ, Tendsto (fun n => f (v (ns (ms n)) x)) atTop (𝓝 (f (u x))) := by
    obtain ⟨ms, hms, hAE⟩ := (hmeasure.comp hns).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hAE] with x hx
    exact hf.continuousAt.tendsto.comp hx
  have hmajorant : Integrable (fun x => C * ‖g x‖) μ := hg.norm.const_mul C
  have hInt : ∀ᶠ n in atTop, Integrable
      (fun x => (f (v n x) - f (u x)) * g x) μ := by
    filter_upwards [hv, hbound] with n hn hbn
    apply Integrable.mono' hmajorant
      (((hf.comp_aestronglyMeasurable hn).sub
        (hf.comp_aestronglyMeasurable hu)).mul hg.aestronglyMeasurable)
    filter_upwards [hbn] with x hx
    change ‖(f (v n x) - f (u x)) * g x‖ ≤ C * ‖g x‖
    rw [norm_mul]
    calc
      ‖f (v n x) - f (u x)‖ * ‖g x‖ ≤ C * ‖g x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = ‖C * ‖g x‖‖ := by
        symm
        exact Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))
      _ ≤ C * ‖g x‖ := by rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  have hConv : Tendsto (fun n => eLpNorm
      (fun x => (f (v n x) - f (u x)) * g x) 1 μ) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro ns hns
    obtain ⟨ms, hms, hAE⟩ := hpointConverges ns hns
    let nm : ℕ → ℕ := fun n => ns (ms n)
    have hnm : Tendsto nm atTop atTop := hns.comp hms.tendsto_atTop
    have hseqMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (v (nm n)) μ :=
      hnm.eventually hv
    have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable
        (fun x => ‖(f (v (nm n) x) - f (u x)) * g x‖) μ := by
      filter_upwards [hseqMeas] with n hseq
      exact continuous_norm.comp_aestronglyMeasurable
        (((hf.comp_aestronglyMeasurable hseq).sub
          (hf.comp_aestronglyMeasurable hu)).mul hg.aestronglyMeasurable)
    have hbound' : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
        ‖‖(f (v (nm n) x) - f (u x)) * g x‖‖ ≤ C * ‖g x‖ := by
      filter_upwards [hnm.eventually hbound] with n hn
      filter_upwards [hn] with x hx
      rw [norm_mul]
      calc
        ‖‖f (v (nm n) x) - f (u x)‖ * ‖g x‖‖ =
            ‖f (v (nm n) x) - f (u x)‖ * ‖g x‖ :=
          abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ ≤ C * ‖g x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hpoint : ∀ᵐ x ∂μ, Tendsto
        (fun n => ‖(f (v (nm n) x) - f (u x)) * g x‖) atTop (𝓝 0) := by
      filter_upwards [hAE] with x hx
      have hdiff : Tendsto
          (fun n => f (v (nm n) x) - f (u x)) atTop (𝓝 0) := by
        have hc : Tendsto (fun _ : ℕ => f (u x)) atTop (𝓝 (f (u x))) :=
          tendsto_const_nhds
        simpa [nm] using hx.sub hc
      have hmul := hdiff.mul (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => g x) atTop (𝓝 (g x)))
      have hnorm := continuous_norm.continuousAt.tendsto.comp hmul
      convert hnorm using 1
      · ext n
        simp [Real.norm_eq_abs, norm_mul]
      · simp
    have hDCT := tendsto_integral_filter_of_dominated_convergence
      (fun x => C * ‖g x‖) hmeas hbound' hmajorant hpoint
    have hqInt : ∀ᶠ n in atTop, Integrable
        (fun x => (f (v (nm n) x) - f (u x)) * g x) μ := by
      filter_upwards [hseqMeas, hnm.eventually hbound] with n hseq hn
      apply Integrable.mono' hmajorant
        (((hf.comp_aestronglyMeasurable hseq).sub
          (hf.comp_aestronglyMeasurable hu)).mul hg.aestronglyMeasurable)
      filter_upwards [hn] with x hx
      change ‖(f (v (nm n) x) - f (u x)) * g x‖ ≤ C * ‖g x‖
      rw [norm_mul]
      calc
        ‖f (v (nm n) x) - f (u x)‖ * ‖g x‖ ≤ C * ‖g x‖ :=
          mul_le_mul_of_nonneg_right hx (norm_nonneg _)
        _ = ‖C * ‖g x‖‖ := by
          symm
          exact Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))
        _ ≤ C * ‖g x‖ := by rw [Real.norm_of_nonneg (mul_nonneg hC (norm_nonneg _))]
    have hnormEq : ∀ᶠ n in atTop, eLpNorm
        (fun x => (f (v (nm n) x) - f (u x)) * g x) 1 μ =
          ENNReal.ofReal (∫ x,
            ‖(f (v (nm n) x) - f (u x)) * g x‖ ∂μ) := by
      filter_upwards [hqInt] with n hn
      calc
        _ = ∫⁻ x, ‖(f (v (nm n) x) - f (u x)) * g x‖ₑ ∂μ :=
          eLpNorm_one_eq_lintegral_eNorm hn.aestronglyMeasurable
        _ = ENNReal.ofReal (∫ x,
            ‖(f (v (nm n) x) - f (u x)) * g x‖ ∂μ) :=
          (ofReal_integral_norm_eq_lintegral_eNorm hn).symm
    have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hDCT
    have hE' : Tendsto (ENNReal.ofReal ∘ fun n =>
        ∫ x, ‖(f (v (nm n) x) - f (u x)) * g x‖ ∂μ) atTop (𝓝 0) := by
      simpa using hE
    refine ⟨ms, ?_⟩
    apply hE'.congr'
    filter_upwards [hnormEq] with n hn
    exact hn.symm
  exact ⟨hConv, hInt⟩

private theorem lionsLocalChainBetaSecondDCT {α : Type*} [MeasurableSpace α]
    {E : Type*} [NormedAddCommGroup E]
    (μ : Measure α) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (u : α → ℝ) (v : ℕ → α → ℝ)
    (hu : AEStronglyMeasurable u μ)
    (hv : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) μ)
    (hV : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (G : α → E) (hG : MemLp G 2 μ) :
    Tendsto (fun n => eLpNorm
      (fun x => (deriv (deriv β) (v n x) - deriv (deriv β) (u x)) * ‖G x‖ ^ 2)
      1 μ) atTop (𝓝 0) := by
  have hβcont : Continuous (deriv (deriv β)) := by
    simpa [iteratedDeriv_succ] using hβ.continuous_iteratedDeriv 2 (by norm_num)
  let B : α → ℝ := fun x => ‖G x‖ ^ 2
  have hB : Integrable B μ := by
    simpa [B] using hG.integrable_norm_rpow (by norm_num) (by norm_num)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖deriv (deriv β) (v n x) - deriv (deriv β) (u x)‖ ≤ 1 := by
    filter_upwards [] with n
    filter_upwards [] with x
    have hn := hβ'' (v n x)
    have hu' := hβ'' (u x)
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith
  have hcomp := lionsLocalChainWeightedCompositionL1
    (deriv (deriv β)) hβcont u v B hu hv hB 1 (by norm_num)
    hbound hV
  exact hcomp.1.congr' (by
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    ring)

private theorem lionsLocalChainDissipationCoreL1
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (u : α → ℝ) (v : ℕ → α → ℝ)
    (hu : AEStronglyMeasurable u μ)
    (hv : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) μ)
    (hV : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (G : α → E) (P : ℕ → α → E)
    (hG : MemLp G 2 μ) (hP : Tendsto (fun n => eLpNorm (P n - G) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => deriv (deriv β) (v n x) * ‖P n x‖ ^ 2 -
        deriv (deriv β) (u x) * ‖G x‖ ^ 2) 1 μ) atTop (𝓝 0) := by
  have hβcont : Continuous (deriv (deriv β)) := by
    simpa [iteratedDeriv_succ] using hβ.continuous_iteratedDeriv 2 (by norm_num)
  have hPmem := lionsLocalChainEventualLpTwo μ G P hG hP
  let S : ℕ → α → ℝ := fun n x => ‖P n x‖ ^ 2 - ‖G x‖ ^ 2
  let C : ℕ → α → ℝ := fun n x =>
    (deriv (deriv β) (v n x) - deriv (deriv β) (u x)) * ‖G x‖ ^ 2
  let D : ℕ → α → ℝ := fun n x =>
    deriv (deriv β) (v n x) * ‖P n x‖ ^ 2 - deriv (deriv β) (u x) * ‖G x‖ ^ 2
  have hSconv : Tendsto (fun n => eLpNorm (S n) 1 μ) atTop (𝓝 0) :=
    lionsLocalChainNormSqL1 μ G P hG hPmem hP
  have hCconv : Tendsto (fun n => eLpNorm (C n) 1 μ) atTop (𝓝 0) := by
    have h := lionsLocalChainBetaSecondDCT μ β hβ hβ'' u v hu hv hV G hG
    refine h.congr' ?_
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    dsimp [C]
  have hSmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (S n) μ := by
    filter_upwards [hPmem] with n hn
    exact (hn.aestronglyMeasurable.norm.pow 2).sub (hG.aestronglyMeasurable.norm.pow 2)
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (D n) 1 μ ≤ eLpNorm (S n) 1 μ + eLpNorm (C n) 1 μ := by
    filter_upwards [hv, hPmem, hSmeas] with n hu' hPn hSn
    calc
      eLpNorm (D n) 1 μ ≤
          eLpNorm (fun x => deriv (deriv β) (v n x) * S n x) 1 μ +
            eLpNorm (C n) 1 μ := by
        calc
          eLpNorm (D n) 1 μ =
              eLpNorm (fun x => deriv (deriv β) (v n x) * S n x + C n x) 1 μ := by
                apply eLpNorm_congr_ae
                filter_upwards [] with x
                simp [D, S, C]
                ring
          _ ≤ _ := eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
      _ ≤ eLpNorm (S n) 1 μ + eLpNorm (C n) 1 μ := by
        have hprodMeas : AEStronglyMeasurable
            (fun x => deriv (deriv β) (v n x) * S n x) μ :=
          (hβcont.comp_aestronglyMeasurable hu').mul hSn
        have hcoeff : ∀ᵐ x ∂μ,
            ‖deriv (deriv β) (v n x) * S n x‖ ≤ ‖S n x‖ := by
          filter_upwards [] with x
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hβ'' (v n x)).1]
          calc
            deriv (deriv β) (v n x) * |S n x| ≤ 1 * |S n x| :=
              mul_le_mul_of_nonneg_right (hβ'' (v n x)).2 (abs_nonneg _)
            _ = |S n x| := by ring
        have hmul := eLpNorm_mono_ae (p := (1 : ℝ≥0∞)) hprodMeas hcoeff
        exact add_le_add hmul le_rfl
  have hupper : Tendsto (fun n => eLpNorm (S n) 1 μ + eLpNorm (C n) 1 μ)
      atTop (𝓝 0) := by simpa using hSconv.add hCconv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => bot_le) hbound

/-- A step in the proof of the localized initial-value chain rule: strong L² convergence of the
state and momentum gradient implies L¹ convergence of the dissipation density, also after
multiplication by a fixed L∞ coefficient. -/
theorem lionsLocalChainDissipationL1
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (u : α → ℝ) (v : ℕ → α → ℝ)
    (hu : AEStronglyMeasurable u μ)
    (hV : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (G : α → E) (P : ℕ → α → E)
    (hG : MemLp G 2 μ)
    (hP : Tendsto (fun n => eLpNorm (P n - G) 2 μ) atTop (𝓝 0))
    (a : α → ℝ) (ha : MemLp a ⊤ μ) :
    let F : α → ℝ := fun x => a x * deriv (deriv β) (u x) * ‖G x‖ ^ 2
    let Fₙ : ℕ → α → ℝ := fun n x =>
      a x * deriv (deriv β) (v n x) * ‖P n x‖ ^ 2
    Integrable F μ ∧ Tendsto (fun n => eLpNorm (Fₙ n - F) 1 μ) atTop (𝓝 0) := by
  have hVsmall : ∀ᶠ n in atTop, eLpNorm (v n - u) 2 μ < 1 :=
    hV.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hVdiff : ∀ᶠ n in atTop, MemLp (v n - u) 2 μ := by
    filter_upwards [hVsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hv : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) μ := by
    filter_upwards [hVdiff] with n hn
    have hsum : AEStronglyMeasurable ((v n - u) + u) μ :=
      hn.aestronglyMeasurable.add hu
    have heq : (fun x => v n x) =ᵐ[μ] (fun x => (v n x - u x) + u x) := by
      filter_upwards [] with x
      simp
    exact hsum.congr heq.symm
  have hcore := lionsLocalChainDissipationCoreL1 μ β hβ hβ'' u v hu hv hV G P hG hP
  let B : α → ℝ := fun x => ‖G x‖ ^ 2
  have hB : Integrable B μ := by
    simpa [B] using hG.integrable_norm_rpow (by norm_num) (by norm_num)
  have hAB : Integrable (fun x => a x * B x) μ := by
    convert hB.smul_of_top_left ha using 1
    ext x
    simp [smul_eq_mul, B]
    ring
  have hMajor : Integrable (fun x => |a x| * B x) μ := by
    have hn := hAB.norm
    convert hn using 1
    ext x
    simp [B, Real.norm_eq_abs]
  have hβcont : Continuous (deriv (deriv β)) := by
    simpa [iteratedDeriv_succ] using hβ.continuous_iteratedDeriv 2 (by norm_num)
  have hFmeas : AEStronglyMeasurable
      (fun x => a x * deriv (deriv β) (u x) * B x) μ := by
    exact (ha.aestronglyMeasurable.mul
      (hβcont.comp_aestronglyMeasurable hu)).mul hB.aestronglyMeasurable
  have hFbound : ∀ᵐ x ∂μ,
      ‖a x * deriv (deriv β) (u x) * B x‖ ≤ |a x| * B x := by
    filter_upwards [] with x
    have hb := hβ'' (u x)
    have hBnonneg : 0 ≤ B x := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hb.1,
      abs_of_nonneg hBnonneg]
    calc
      |a x| * deriv (deriv β) (u x) * B x =
          |a x| * (deriv (deriv β) (u x) * B x) := by ring
      _ ≤ |a x| * (1 * B x) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb.2 hBnonneg)
            (abs_nonneg _)
      _ = |a x| * B x := by ring
  have hFint : Integrable (fun x => a x * deriv (deriv β) (u x) * B x) μ :=
    Integrable.mono' hMajor hFmeas hFbound
  let D : ℕ → α → ℝ := fun n x =>
    deriv (deriv β) (v n x) * ‖P n x‖ ^ 2 -
      deriv (deriv β) (u x) * ‖G x‖ ^ 2
  have hmulBound : ∀ n, eLpNorm (fun x => a x • D n x) 1 μ ≤
      eLpNorm a ⊤ μ * eLpNorm (D n) 1 μ := by
    intro n
    change eLpNorm (a • D n) 1 μ ≤ eLpNorm a ⊤ μ * eLpNorm (D n) 1 μ
    exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos
      (φ := a) (f := D n) (μ := μ) (p := (1 : ℝ≥0∞)) (by norm_num)
  have hupper : Tendsto (fun n => eLpNorm a ⊤ μ * eLpNorm (D n) 1 μ)
      atTop (𝓝 0) := by
    simpa [mul_comm] using
      ENNReal.Tendsto.mul_const hcore (Or.inr ha.eLpNorm_ne_top)
  have hconv : Tendsto (fun n => eLpNorm (fun x => a x • D n x) 1 μ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => bot_le) ?_
    exact Filter.Eventually.of_forall hmulBound
  refine ⟨?_, ?_⟩
  · simpa [B] using hFint
  · have heq : (fun n => eLpNorm (fun x => a x • D n x) 1 μ) =ᶠ[atTop]
        (fun n => eLpNorm (fun x =>
          (a x * deriv (deriv β) (v n x) * ‖P n x‖ ^ 2) -
            (a x * deriv (deriv β) (u x) * ‖G x‖ ^ 2)) 1 μ) := by
      filter_upwards [] with n
      congr 1
      funext x
      dsimp [D]
      ring
    change Tendsto (fun n => eLpNorm (fun x =>
      a x * deriv (deriv β) (v n x) * ‖P n x‖ ^ 2 -
        a x * deriv (deriv β) (u x) * ‖G x‖ ^ 2) 1 μ) atTop (𝓝 0)
    exact hconv.congr' heq

end GKEK.Internal.Cauchy
