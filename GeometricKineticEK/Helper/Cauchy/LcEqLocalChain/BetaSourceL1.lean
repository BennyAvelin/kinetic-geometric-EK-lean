/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-! # The source term in the localized chain rule -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff NNReal ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsLocalChainBetaSourcePrimeLipschitz {β : ℝ → ℝ}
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

private theorem lionsLocalChainBetaSourcePrimeBound {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have h := (lionsLocalChainBetaSourcePrimeLipschitz hβ hβ'').dist_le_mul
    x (by simp) 0 (by simp)
  simpa [Real.dist_eq, hβ'0] using h

private theorem lionsLocalChainBetaSourceSmallProductL1
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (F G : ℕ → α → ℝ) (C : ℝ≥0∞) (hC : C ≠ (∞ : ℝ≥0∞))
    (hFbound : ∀ᶠ n in atTop, eLpNorm (F n) 2 μ ≤ C)
    (hGconv : Tendsto (fun n => eLpNorm (G n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (F n * G n) 1 μ) atTop (𝓝 0) := by
  have hprod : ∀ n,
      eLpNorm (F n * G n) 1 μ ≤ eLpNorm (F n) 2 μ * eLpNorm (G n) 2 μ := by
    intro n
    change eLpNorm (fun x => F n x * G n x) 1 μ ≤
      eLpNorm (F n) 2 μ * eLpNorm (G n) 2 μ
    simpa using (eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos
      (μ := μ) (p := (2 : ℝ≥0∞)) (q := 2) (r := 1)
      (f := F n) (g := G n) (fun x y : ℝ => x * y) (1 : NNReal)
      continuous_mul (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
  have hbound : ∀ᶠ n in atTop,
      eLpNorm (F n * G n) 1 μ ≤ C * eLpNorm (G n) 2 μ := by
    filter_upwards [hFbound] with n hn
    calc
      eLpNorm (F n * G n) 1 μ ≤ eLpNorm (F n) 2 μ * eLpNorm (G n) 2 μ := hprod n
      _ ≤ C * eLpNorm (G n) 2 μ :=
        mul_le_mul_of_nonneg_right hn (by positivity)
  have hupper : Tendsto (fun n => C * eLpNorm (G n) 2 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hGconv (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => bot_le) hbound

private theorem lionsLocalChainBetaSourceUnweightedProductL1
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (u : α → ℝ) (v : ℕ → α → ℝ) (r : α → ℝ) (b : ℕ → α → ℝ)
    (hu : MemLp u 2 μ) (hv : ∀ᶠ n in atTop, MemLp (v n) 2 μ)
    (hV : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (hr : MemLp r 2 μ)
    (hB : Tendsto (fun n => eLpNorm (b n - r) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => deriv β (v n x) * b n x - deriv β (u x) * r x) 1 μ)
      atTop (𝓝 0) := by
  have hβ'continuous : Continuous (deriv β) := by
    simpa [iteratedDeriv_succ] using
      hβ.continuous_iteratedDeriv 1 (by norm_num)
  have hvmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (v n) μ := by
    filter_upwards [hv] with n hn
    exact hn.aestronglyMeasurable
  have humeas : AEStronglyMeasurable u μ := hu.aestronglyMeasurable
  have hprimeMeas : ∀ᶠ n in atTop,
      AEStronglyMeasurable (fun x => deriv β (v n x) - deriv β (u x)) μ := by
    filter_upwards [hvmeas] with n hn
    exact (hβ'continuous.comp_aestronglyMeasurable hn).sub
      (hβ'continuous.comp_aestronglyMeasurable humeas)
  have hprimeConv : Tendsto
      (fun n => eLpNorm (fun x => deriv β (v n x) - deriv β (u x)) 2 μ)
      atTop (𝓝 0) := by
    have hle : ∀ᶠ n in atTop,
        eLpNorm (fun x => deriv β (v n x) - deriv β (u x)) 2 μ ≤
          eLpNorm (v n - u) 2 μ := by
      filter_upwards [hprimeMeas] with n hn
      apply eLpNorm_mono_ae hn
      filter_upwards [] with x
      have hLip := (lionsLocalChainBetaSourcePrimeLipschitz hβ hβ'').dist_le_mul
        (v n x) (by simp) (u x) (by simp)
      simpa [Real.dist_eq] using hLip
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hV (Filter.Eventually.of_forall fun _ => bot_le) hle
  let C₀ : ℝ≥0∞ := eLpNorm r 2 μ
  have hC₀ : C₀ ≠ (∞ : ℝ≥0∞) := hr.eLpNorm_ne_top
  have hfirst := lionsLocalChainBetaSourceSmallProductL1 μ
    (fun _ => r) (fun n x => deriv β (v n x) - deriv β (u x)) C₀ hC₀
    (Filter.Eventually.of_forall fun _ => by simp [C₀]) hprimeConv
  have hvnormBound : ∀ᶠ n in atTop,
      eLpNorm (v n) 2 μ ≤ 1 + eLpNorm u 2 μ := by
    have hev := hV.eventually (Iio_mem_nhds (show 0 < (1 : ℝ≥0∞) by norm_num))
    filter_upwards [hev, hv] with n hn hmem
    have htri : eLpNorm (v n) 2 μ ≤
        eLpNorm (v n - u) 2 μ + eLpNorm u 2 μ := by
      calc
        eLpNorm (v n) 2 μ = eLpNorm ((v n - u) + u) 2 μ := by
          apply eLpNorm_congr_ae
          exact ae_of_all _ (fun x => by simp)
        _ ≤ eLpNorm (v n - u) 2 μ + eLpNorm u 2 μ :=
          eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    exact htri.trans (add_le_add hn.le le_rfl)
  have hprimeNormBound : ∀ᶠ n in atTop,
      eLpNorm (fun x => deriv β (v n x)) 2 μ ≤ 1 + eLpNorm u 2 μ := by
    filter_upwards [hvnormBound, hvmeas] with n hn hmeas
    calc
      eLpNorm (fun x => deriv β (v n x)) 2 μ ≤ eLpNorm (v n) 2 μ := by
        apply eLpNorm_mono_ae
          (hβ'continuous.comp_aestronglyMeasurable hmeas)
        filter_upwards [] with x
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        exact (lionsLocalChainBetaSourcePrimeBound hβ hβ'0 hβ'' (v n x))
      _ ≤ 1 + eLpNorm u 2 μ := hn
  let C₁ : ℝ≥0∞ := 1 + eLpNorm u 2 μ
  have hC₁ : C₁ ≠ (∞ : ℝ≥0∞) := by
    exact ENNReal.add_ne_top.mpr ⟨by simp, hu.eLpNorm_ne_top⟩
  have hsecond := lionsLocalChainBetaSourceSmallProductL1 μ
    (fun n x => deriv β (v n x)) (fun n x => b n x - r x) C₁ hC₁
    (by
      filter_upwards [hprimeNormBound] with n hn
      simpa [C₁] using hn)
    hB
  have hsum : ∀ᶠ n in atTop,
      eLpNorm (fun x => deriv β (v n x) * b n x - deriv β (u x) * r x) 1 μ ≤
        eLpNorm (fun x => r x * (deriv β (v n x) - deriv β (u x))) 1 μ +
          eLpNorm (fun x => deriv β (v n x) * (b n x - r x)) 1 μ := by
    filter_upwards [] with n
    calc
      eLpNorm (fun x => deriv β (v n x) * b n x - deriv β (u x) * r x) 1 μ =
          eLpNorm (fun x => r x * (deriv β (v n x) - deriv β (u x)) +
            deriv β (v n x) * (b n x - r x)) 1 μ := by
        apply eLpNorm_congr_ae
        exact ae_of_all _ (fun x => by ring)
      _ ≤ _ := eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 1)
  have hupper : Tendsto
      (fun n => eLpNorm (fun x => r x * (deriv β (v n x) - deriv β (u x))) 1 μ +
        eLpNorm (fun x => deriv β (v n x) * (b n x - r x)) 1 μ)
      atTop (𝓝 0) := by
    have hfirst' : Tendsto
        (fun n => eLpNorm (fun x => r x * (deriv β (v n x) - deriv β (u x))) 1 μ)
        atTop (𝓝 0) := by
      change Tendsto (fun n => eLpNorm
        (r * (fun x => deriv β (v n x) - deriv β (u x))) 1 μ)
        atTop (𝓝 0)
      exact hfirst
    have hsecond' : Tendsto
        (fun n => eLpNorm (fun x => deriv β (v n x) * (b n x - r x)) 1 μ)
        atTop (𝓝 0) := by
      have hEq : (fun n => eLpNorm
          (fun x => deriv β (v n x) * (b n x - r x)) 1 μ) =ᶠ[atTop]
          (fun n => eLpNorm
            ((fun x => deriv β (v n x)) * (fun x => b n x - r x)) 1 μ) := by
        filter_upwards [] with n
        apply eLpNorm_congr_ae
        exact ae_of_all _ (fun x => rfl)
      exact hsecond.congr' hEq.symm
    simpa using hfirst'.add hsecond'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => bot_le) hsum

/-- Proves a step in the proof of the localized initial-value chain rule from the source product
estimate. -/
theorem lionsLocalChainBetaSourceL1 {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (u : α → ℝ) (v : ℕ → α → ℝ) (hu : MemLp u 2 μ)
    (hV : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0))
    (r : α → ℝ) (b : ℕ → α → ℝ) (hr : MemLp r 2 μ)
    (hB : Tendsto (fun n => eLpNorm (b n - r) 2 μ) atTop (𝓝 0))
    (a : α → ℝ) (ha : MemLp a ⊤ μ) :
    let F : α → ℝ := fun x => a x * deriv β (u x) * r x
    let Fₙ : ℕ → α → ℝ := fun n x => a x * deriv β (v n x) * b n x
    Integrable F μ ∧ Tendsto (fun n => eLpNorm (Fₙ n - F) 1 μ) atTop (𝓝 0) := by
  dsimp
  constructor
  · have hβ'continuous : Continuous (deriv β) := by
      simpa [iteratedDeriv_succ] using
        hβ.continuous_iteratedDeriv 1 (by norm_num)
    have hβuMeas : AEStronglyMeasurable (fun x => deriv β (u x)) μ :=
      hβ'continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
    have hβu : MemLp (fun x => deriv β (u x)) 2 μ := by
      apply hu.of_le hβuMeas
      filter_upwards [] with x
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact lionsLocalChainBetaSourcePrimeBound hβ hβ'0 hβ'' (u x)
    have hproduct : Integrable (fun x => deriv β (u x) * r x) μ :=
      hβu.integrable_mul hr
    have hweighted : Integrable (fun x => a x * (deriv β (u x) * r x)) μ :=
      Integrable.mul_of_top_right hproduct ha
    convert hweighted using 1
    ext x
    ring
  · have hv : ∀ᶠ n in atTop, MemLp (v n) 2 μ := by
      have hev := hV.eventually (Iio_mem_nhds (show 0 < (1 : ℝ≥0∞) by norm_num))
      filter_upwards [hev] with n hn
      have hdiff : MemLp (v n - u) 2 μ := by
        rw [memLp_iff]
        exact hn.trans (by norm_num : (1 : ℝ≥0∞) < (∞ : ℝ≥0∞))
      have hsum : MemLp ((v n - u) + u) 2 μ := hdiff.add hu
      have heq : (fun x => (v n x - u x) + u x) = v n := by
        funext x
        ring
      rw [← heq]
      exact hsum
    have hsource := lionsLocalChainBetaSourceUnweightedProductL1 μ β hβ hβ'0 hβ''
      u v r b hu hv hV hr hB
    let g : ℕ → α → ℝ := fun n x => deriv β (v n x) * b n x - deriv β (u x) * r x
    have hg : Tendsto (fun n => eLpNorm (g n) 1 μ) atTop (𝓝 0) := by
      simpa [g] using hsource
    have hbound : ∀ n,
        eLpNorm (fun x => a x * g n x) 1 μ ≤ eLpNorm a ⊤ μ * eLpNorm (g n) 1 μ := by
      intro n
      change eLpNorm (a • g n) 1 μ ≤ eLpNorm a ⊤ μ * eLpNorm (g n) 1 μ
      exact eLpNorm_smul_le_eLpNorm_top_mul_eLpNorm_of_pos 1 (by norm_num)
    have hupper : Tendsto
        (fun n => eLpNorm a ⊤ μ * eLpNorm (g n) 1 μ) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul hg (Or.inr ha.eLpNorm_ne_top)
    have hweighted : Tendsto (fun n => eLpNorm (fun x => a x * g n x) 1 μ)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
        (Filter.Eventually.of_forall fun _ => bot_le)
        (Filter.Eventually.of_forall hbound)
    have hEq : (fun n => eLpNorm
        (fun x => a x * deriv β (v n x) * b n x - a x * deriv β (u x) * r x) 1 μ) =ᶠ[atTop]
        (fun n => eLpNorm (fun x => a x * g n x) 1 μ) := by
      filter_upwards [] with n
      apply eLpNorm_congr_ae
      exact ae_of_all _ (fun x => by simp [g]; ring)
    exact hweighted.congr' hEq.symm

end GKEK.Internal.Cauchy
