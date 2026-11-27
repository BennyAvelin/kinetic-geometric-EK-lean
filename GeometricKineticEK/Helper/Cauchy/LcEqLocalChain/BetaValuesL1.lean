/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! # L¹ convergence of localized beta values -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal NNReal

namespace GKEK.Internal.Cauchy

private theorem localChainBetaPrimeLipschitz {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    LipschitzOnWith 1 (deriv β) Set.univ := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖deriv (deriv β) x‖₊ ≤ (1 : ℝ≥0) := by
    intro x _
    apply NNReal.coe_le_coe.mp
    change ‖deriv (deriv β) x‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hβ'' x).1], (hβ'' x).2⟩
  exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => hβ.differentiable_deriv_two.differentiableAt)
    hbound convex_univ

private theorem localChainBetaPrimeBound {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have h := (localChainBetaPrimeLipschitz hβ hβ'').dist_le_mul
    x (by simp) 0 (by simp)
  simpa [Real.dist_eq, hβ'0] using h

private theorem localChainBetaDifferenceOrdered {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    {a b : ℝ} (hab : a < b) :
    |β b - β a| ≤ (|a| + |b|) * |b - a| := by
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope β hab
    hβ.continuous.continuousOn
    (hβ.differentiable (by norm_num)).differentiableOn
  have hcabs : |c| ≤ |a| + |b| := by
    apply abs_le.mpr
    constructor <;> nlinarith [hc.1.le, hc.2.le, le_abs_self a, neg_le_abs a,
      le_abs_self b, neg_le_abs b]
  have hdiff : β b - β a = deriv β c * (b - a) := by
    have hs : deriv β c = (β b - β a) / (b - a) := by
      simpa [sub_eq_add_neg] using hslope
    have hne : b - a ≠ 0 := ne_of_gt (sub_pos.mpr hab)
    exact (div_eq_iff hne).mp hs.symm
  calc
    |β b - β a| = |deriv β c| * |b - a| := by rw [hdiff, abs_mul]
    _ ≤ |c| * |b - a| := mul_le_mul_of_nonneg_right
      (localChainBetaPrimeBound hβ hβ'0 hβ'' c) (abs_nonneg _)
    _ ≤ (|a| + |b|) * |b - a| :=
      mul_le_mul_of_nonneg_right hcabs (abs_nonneg _)

private theorem localChainBetaDifference {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (a b : ℝ) :
    |β a - β b| ≤ (|a| + |b|) * |a - b| := by
  rcases lt_trichotomy a b with hab | hab | hba
  · simpa [abs_sub_comm, add_comm] using
      localChainBetaDifferenceOrdered hβ hβ'0 hβ'' hab
  · subst b
    simp
  · simpa [abs_sub_comm, add_comm] using
      localChainBetaDifferenceOrdered hβ hβ'0 hβ'' hba

private theorem localChainMemLpOfL2Limit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : α → ℝ) (v : ℕ → α → ℝ) (hu : MemLp u 2 μ)
    (hV : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, MemLp (v n) 2 μ := by
  have hsmall : ∀ᶠ n in atTop, eLpNorm (v n - u) 2 μ < 1 :=
    hV.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  filter_upwards [hsmall] with n hn
  have hdiff : MemLp (v n - u) 2 μ := by
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hsum := hdiff.add hu
  have heq : (fun x => v n x) =ᵐ[μ] (fun x => (v n x - u x) + u x) := by
    filter_upwards [] with x
    simp
  exact (memLp_congr_ae heq).2 hsum

/-- A step in the proof of the localized initial-value chain rule: under the stated beta
normalization and curvature bounds, multiplication by an `L∞` coefficient preserves the `L¹`
convergence of beta values along `L²` convergence. -/
theorem lionsLocalChainBetaValuesL1
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : β 0 = 0)
    (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (u : α → ℝ) (v : ℕ → α → ℝ) (hu : MemLp u 2 μ)
    (hV : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (a : α → ℝ) (ha : MemLp a ⊤ μ) :
    let F : α → ℝ := fun x => a x * β (u x)
    let Fₙ : ℕ → α → ℝ := fun n x => a x * β (v n x)
    Integrable F μ ∧
      Tendsto (fun n => eLpNorm (Fₙ n - F) 1 μ) atTop (𝓝 0) := by
  change Integrable (fun x => a x * β (u x)) μ ∧
    Tendsto (fun n => eLpNorm
      ((fun x => a x * β (v n x)) - (fun x => a x * β (u x))) 1 μ)
      atTop (𝓝 0)
  have huSq : Integrable (fun x => ‖u x‖ ^ 2) μ := by
    simpa using hu.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  have hβuMeas : AEStronglyMeasurable (fun x => β (u x)) μ :=
    hβ.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  have hβuBound : ∀ᵐ x ∂μ, ‖β (u x)‖ ≤ ‖u x‖ ^ 2 := by
    filter_upwards [] with x
    have h := localChainBetaDifference hβ hβ'0 hβ'' (u x) 0
    have hAbs : |β (u x)| ≤ (u x) * (u x) := by
      simpa [hβ0] using h
    calc
      ‖β (u x)‖ = |β (u x)| := Real.norm_eq_abs _
      _ ≤ (u x) * (u x) := hAbs
      _ = |u x| ^ 2 := by
        calc
          (u x) * (u x) = (u x) ^ 2 := by ring
          _ = |u x| ^ 2 := (sq_abs _).symm
      _ = ‖u x‖ ^ 2 := by rw [Real.norm_eq_abs]
  have hβu : Integrable (fun x => β (u x)) μ := huSq.mono' hβuMeas hβuBound
  have hF : Integrable (fun x => a x * β (u x)) μ := by
    have hcomm : Integrable (fun x => β (u x) * a x) μ :=
      hβu.mul_of_top_left ha
    exact hcomm.congr (ae_of_all _ (fun x => by ring))
  let q : ℕ → α → ℝ := fun n x => |v n x| + |u x|
  let w : ℕ → α → ℝ := fun n x => |v n x - u x|
  have hvMem : ∀ᶠ n in atTop, MemLp (v n) 2 μ :=
    localChainMemLpOfL2Limit u v hu hV
  have hVNormBound : ∀ᶠ n in atTop,
      eLpNorm (v n) 2 μ ≤ 1 + eLpNorm u 2 μ := by
    have hsmall := hV.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
    filter_upwards [hsmall, hvMem] with n hn _
    have htri : eLpNorm (v n) 2 μ ≤
        eLpNorm (v n - u) 2 μ + eLpNorm u 2 μ := by
      calc
        eLpNorm (v n) 2 μ = eLpNorm ((v n - u) + u) 2 μ := by
          apply eLpNorm_congr_ae
          exact ae_of_all _ (fun x => by simp)
        _ ≤ eLpNorm (v n - u) 2 μ + eLpNorm u 2 μ :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact htri.trans (add_le_add hn.le le_rfl)
  have hqBound : ∀ᶠ n in atTop,
      eLpNorm (q n) 2 μ ≤ 1 + 2 * eLpNorm u 2 μ := by
    filter_upwards [hVNormBound, hvMem] with n hn hvmem
    have hqNorm : eLpNorm (q n) 2 μ ≤
        eLpNorm (v n) 2 μ + eLpNorm u 2 μ := by
      calc
        eLpNorm (q n) 2 μ = eLpNorm
            (fun x => |v n x| + |u x|) 2 μ := by rfl
        _ ≤ eLpNorm (fun x => |v n x|) 2 μ +
              eLpNorm (fun x => |u x|) 2 μ :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
        _ = eLpNorm (v n) 2 μ + eLpNorm u 2 μ := by
          have hvAbs : eLpNorm (fun x => |v n x|) 2 μ = eLpNorm (v n) 2 μ := by
            simpa [Real.norm_eq_abs] using eLpNorm_norm (v n) hvmem.aestronglyMeasurable
          have huAbs : eLpNorm (fun x => |u x|) 2 μ = eLpNorm u 2 μ := by
            simpa [Real.norm_eq_abs] using eLpNorm_norm u hu.aestronglyMeasurable
          rw [hvAbs, huAbs]
    calc
      eLpNorm (q n) 2 μ ≤ eLpNorm (v n) 2 μ + eLpNorm u 2 μ := hqNorm
      _ ≤ (1 + eLpNorm u 2 μ) + eLpNorm u 2 μ := add_le_add hn le_rfl
      _ = 1 + 2 * eLpNorm u 2 μ := by simp [two_mul, add_assoc]
  have hwConv : Tendsto (fun n => eLpNorm (w n) 2 μ) atTop (𝓝 0) := by
    have hEq : (fun n => eLpNorm (w n) 2 μ) =ᶠ[atTop]
        (fun n => eLpNorm (v n - u) 2 μ) := by
      filter_upwards [hvMem] with n hvmem
      calc
        eLpNorm (w n) 2 μ = eLpNorm (fun x => ‖v n x - u x‖) 2 μ := by
          apply eLpNorm_congr_ae
          exact ae_of_all _ (fun x => by simp [w, Real.norm_eq_abs])
        _ = eLpNorm (fun x => ‖(v n - u) x‖) 2 μ := by
          apply eLpNorm_congr_ae
          exact ae_of_all _ (fun x => rfl)
        _ = eLpNorm (v n - u) 2 μ :=
          eLpNorm_norm (v n - u)
            (hvmem.aestronglyMeasurable.sub hu.aestronglyMeasurable)
    exact hV.congr' hEq.symm
  let C : ℝ≥0∞ := 1 + 2 * eLpNorm u 2 μ
  have hC : C ≠ (∞ : ℝ≥0∞) := by
    have hmul : 2 * eLpNorm u 2 μ ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top (by simp) hu.eLpNorm_ne_top
    have hadd : 1 + 2 * eLpNorm u 2 μ ≠ (∞ : ℝ≥0∞) :=
      ENNReal.add_ne_top.mpr ⟨by simp, hmul⟩
    exact hadd
  have hprod : ∀ n,
      eLpNorm (q n * w n) 1 μ ≤ eLpNorm (q n) 2 μ * eLpNorm (w n) 2 μ := by
    intro n
    change eLpNorm (fun x => q n x * w n x) 1 μ ≤
      eLpNorm (q n) 2 μ * eLpNorm (w n) 2 μ
    simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos
      (μ := μ) (p := (2 : ℝ≥0∞)) (q := 2) (r := 1)
      (f := q n) (g := w n) (fun x y : ℝ => x * y) (1 : NNReal)
      continuous_mul (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
  have hprodBound : ∀ᶠ n in atTop,
      eLpNorm (q n * w n) 1 μ ≤ C * eLpNorm (w n) 2 μ := by
    filter_upwards [hqBound] with n hn
    calc
      eLpNorm (q n * w n) 1 μ ≤ eLpNorm (q n) 2 μ * eLpNorm (w n) 2 μ := hprod n
      _ ≤ C * eLpNorm (w n) 2 μ :=
        mul_le_mul_of_nonneg_right hn (by positivity)
  have hprodConv : Tendsto (fun n => eLpNorm (q n * w n) 1 μ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => C * eLpNorm (w n) 2 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hwConv (Or.inr hC)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Filter.Eventually.of_forall fun _ => bot_le) hprodBound
  let D : ℕ → α → ℝ := fun n x => β (v n x) - β (u x)
  have hDMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (D n) μ := by
    filter_upwards [hvMem] with n hn
    exact (hβ.continuous.comp_aestronglyMeasurable hn.aestronglyMeasurable).sub
      (hβ.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable)
  have hDle : ∀ᶠ n in atTop, eLpNorm (D n) 1 μ ≤ eLpNorm (q n * w n) 1 μ := by
    filter_upwards [hDMeas] with n hn
    apply eLpNorm_mono_ae hn
    filter_upwards [] with x
    have hdiff := localChainBetaDifference hβ hβ'0 hβ'' (v n x) (u x)
    calc
      ‖D n x‖ = |β (v n x) - β (u x)| := Real.norm_eq_abs _
      _ ≤ (|v n x| + |u x|) * |v n x - u x| := hdiff
      _ = ‖q n x * w n x‖ := by
        have hq : 0 ≤ q n x := by positivity
        have hw : 0 ≤ w n x := by positivity
        symm
        calc
          ‖q n x * w n x‖ = |q n x * w n x| := Real.norm_eq_abs _
          _ = |q n x| * |w n x| := abs_mul _ _
          _ = (|v n x| + |u x|) * |v n x - u x| := by
            rw [abs_of_nonneg hq, abs_of_nonneg hw]
  have hDConv : Tendsto (fun n => eLpNorm (D n) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hprodConv (Filter.Eventually.of_forall fun _ => bot_le) hDle
  have hscaledBound (n : ℕ) :
      eLpNorm (fun x => a x * D n x) 1 μ ≤ eLpNorm a ⊤ μ * eLpNorm (D n) 1 μ := by
    simpa using (eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos
      (1 : ℝ≥0∞) (fun x y : ℝ => x * y) (1 : NNReal)
      continuous_mul (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
  have hscaledConv : Tendsto (fun n => eLpNorm (fun x => a x * D n x) 1 μ)
      atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun n => eLpNorm a ⊤ μ * eLpNorm (D n) 1 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hDConv (Or.inr ha.eLpNorm_ne_top)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hscaledBound)
  have hfinal : Tendsto (fun n => eLpNorm
      ((fun x => a x * β (v n x)) - (fun x => a x * β (u x))) 1 μ)
      atTop (𝓝 0) := by
    apply hscaledConv.congr'
    filter_upwards [] with n
    apply eLpNorm_congr_ae
    filter_upwards [] with x
    dsimp [D]
    ring
  exact ⟨hF, hfinal⟩

end GKEK.Internal.Cauchy
