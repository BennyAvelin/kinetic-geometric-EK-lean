/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Integral limits for the local chain rule
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainIntegralLimitOfL1
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (C : NNReal)
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (f : X → ℝ) (F : ℕ → X → ℝ)
    (hf : Integrable f ν)
    (hconv : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 1 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F n x ∂ν) atTop (𝓝 (∫ x, f x ∂ν)) := by
  have hupper : Tendsto
      (fun n => (C : ℝ≥0∞) * eLpNorm (fun x => F n x - f x) 1 μ) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr ENNReal.coe_ne_top)
  have hbound (n : ℕ) : eLpNorm (fun x => F n x - f x) 1 ν ≤
      (C : ℝ≥0∞) * eLpNorm (fun x => F n x - f x) 1 μ := by
    simpa [ENNReal.smul_def] using
      (eLpNorm_le_of_measure_le_smul hν
        (f := fun x => F n x - f x) (p := (1 : ℝ≥0∞)))
  have hconvν : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 1 ν)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hbound)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => F n x - f x) 1 ν < 1 :=
    hconvν.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hdiff : ∀ᶠ n : ℕ in atTop, Integrable (fun x => F n x - f x) ν := by
    filter_upwards [hsmall] with n hn
    rw [← memLp_one_iff_integrable]
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hF : ∀ᶠ n : ℕ in atTop, Integrable (F n) ν := by
    filter_upwards [hdiff] with n hn
    have hsum := hn.add hf
    convert hsum using 1
    ext x
    simp
  exact tendsto_integral_of_L1' f hF hconvν

private theorem localChainIntegralLimitOfBoundedL1
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (C : NNReal)
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (a : X → ℝ) (f : X → ℝ)
    (F : ℕ → X → ℝ) (ha : MemLp a (⊤ : ℝ≥0∞) μ)
    (hf : Integrable (fun x => a x * f x) ν)
    (hconv : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 1 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * F n x ∂ν) atTop
      (𝓝 (∫ x, a x * f x ∂ν)) := by
  have hsmall : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => F n x - f x) 1 μ < 1 :=
    hconv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hdiff : ∀ᶠ n : ℕ in atTop,
      MemLp (fun x => F n x - f x) 1 μ := by
    filter_upwards [hsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hbound : ∀ᶠ n : ℕ in atTop,
      eLpNorm (fun x => a x * (F n x - f x)) 1 μ ≤
        eLpNorm a ⊤ μ * eLpNorm (fun x => F n x - f x) 1 μ := by
    filter_upwards [hdiff] with n hn
    simpa using (eLpNorm_le_eLpNorm_top_mul_eLpNorm_of_pos
      (1 : ℝ≥0∞) (fun x y : ℝ => x * y) (1 : NNReal) continuous_mul
      (f := a) (g := fun x => F n x - f x)
      (Filter.Eventually.of_forall fun _ => by simp) (by norm_num))
  have hupper : Tendsto
      (fun n => eLpNorm a ⊤ μ * eLpNorm (fun x => F n x - f x) 1 μ)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hconv (Or.inr ha.eLpNorm_ne_top)
  have hscaled : Tendsto
      (fun n => eLpNorm (fun x => a x * (F n x - f x)) 1 μ)
      atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => bot_le) hbound
  have hconv' : Tendsto
      (fun n => eLpNorm ((fun x => a x * F n x) - (fun x => a x * f x)) 1 μ)
      atTop (𝓝 0) := by
    apply hscaled.congr'
    filter_upwards with n
    congr 1
    funext x
    rw [mul_sub]
    rfl
  exact localChainIntegralLimitOfL1 μ ν C hν (fun x => a x * f x)
    (fun n x => a x * F n x) hf hconv'

/-- A step in the proof of Lemma (ca:lem:local-chain-rule), from the limit passage in the local
chain rule proof. An (L^1(\mu))-convergent sequence remains convergent after multiplication by an
(L^\infty(\mu)) function and integration against any measure dominated by a fixed multiple of
\(\mu\). -/
theorem local_chain_integral_mul_tendsto_of_eLpNorm
    {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (C : NNReal)
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (a f : X → ℝ) (F : ℕ → X → ℝ)
    (ha : MemLp a (⊤ : ℝ≥0∞) μ)
    (hf : Integrable (fun x => a x * f x) ν)
    (hconv : Tendsto (fun n => eLpNorm (fun x => F n x - f x) 1 μ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * F n x ∂ν) atTop
      (𝓝 (∫ x, a x * f x ∂ν)) := by
  exact localChainIntegralLimitOfBoundedL1 μ ν C hν a f F ha hf hconv

end GKEK.Internal.Cauchy
