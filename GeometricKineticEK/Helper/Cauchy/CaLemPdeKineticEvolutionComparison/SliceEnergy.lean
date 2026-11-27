/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Continuity of the positive-part slice energy
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false

private theorem comparisonSliceEnergy_maxZero_memLp
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : MemLp f 2 μ) : MemLp (fun x => max (f x) 0) 2 μ := by
  apply (hf.sup (MemLp.zero : MemLp (fun _ : X => (0 : ℝ)) 2 μ)).ae_eq
  filter_upwards with x
  change f x ⊔ (0 : ℝ) = max (f x) 0
  rfl

private theorem comparisonSliceEnergy_integral_sq_eq_norm_sq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : MemLp f 2 μ) : (∫ x, f x ^ 2 ∂μ) = ‖hf.toLp f‖ ^ 2 := by
  letI instCauchyPdeKineticEvolutionComparisonSliceEnergyLpInnerProductSpace :
      InnerProductSpace ℝ (Lp ℝ 2 μ) := L2.innerProductSpace
  calc
    ∫ x, f x ^ 2 ∂μ = ∫ x, ‖(hf.toLp f) x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [← hx]
      simp
    _ = ∫ x, inner ℝ ((hf.toLp f) x) ((hf.toLp f) x) ∂μ := by
      congr 1
      funext x
      simp
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := by rw [L2.inner_def]
    _ = ‖hf.toLp f‖ ^ 2 := real_inner_self_eq_norm_sq _

private theorem comparisonSliceEnergy_dist_sq_eq_integral_sq
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f g : X → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ x, (f x - g x) ^ 2 ∂μ := by
  rw [dist_eq_norm, ← MemLp.toLp_sub hf hg]
  exact (comparisonSliceEnergy_integral_sq_eq_norm_sq μ (hf.sub hg)).symm

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the positive-part
energy continuity step in the kinetic comparison proof. -/
theorem comparisonSliceEnergy
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : ℝ) (w : ℝ → X → ℝ)
    (hw : ∀ t ∈ Icc 0 T, MemLp (w t) 2 μ)
    (hcont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => ∫ x, (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ∂μ)
        (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    ContinuousOn (fun t => ∫ x, max (w t x) 0 ^ 2 ∂μ) (Icc 0 T) := by
  let P : ℝ → X → ℝ := fun t x => max (w t x) 0
  let F : ℝ → Lp ℝ 2 μ := fun t =>
    if ht : t ∈ Icc 0 T then
      (comparisonSliceEnergy_maxZero_memLp μ (hw t ht)).toLp (P t)
    else 0
  intro t₀ ht₀
  have hEnergy (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ x, P t x ^ 2 ∂μ) = ‖F t‖ ^ 2 := by
    dsimp [F]
    rw [dite_eq_left ht]
    exact comparisonSliceEnergy_integral_sq_eq_norm_sq μ
      (comparisonSliceEnergy_maxZero_memLp μ (hw t ht))
  have hdistSqrt (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (F t) (F t₀) = Real.sqrt (∫ x, (P t x - P t₀ x) ^ 2 ∂μ) := by
    let hpt := comparisonSliceEnergy_maxZero_memLp μ (hw t ht)
    let hp0 := comparisonSliceEnergy_maxZero_memLp μ (hw t₀ ht₀)
    have hF : F t = hpt.toLp (P t) := by
      dsimp [F]
      rw [dite_eq_left ht]
    have hF₀ : F t₀ = hp0.toLp (P t₀) := by
      dsimp [F]
      rw [dite_eq_left ht₀]
    rw [hF, hF₀, ← Real.sqrt_sq dist_nonneg]
    rw [comparisonSliceEnergy_dist_sq_eq_integral_sq μ hpt hp0]
  have hsqrt : Tendsto
      (Real.sqrt ∘ fun t => ∫ x, (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ∂μ)
      (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt).tendsto.comp (hcont t₀ ht₀)
  have hdistEq :
      (Real.sqrt ∘ fun t => ∫ x, (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ∂μ) =ᶠ[𝓝[Icc 0 T] t₀]
      (fun t => dist (F t) (F t₀)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simpa [P] using (hdistSqrt t ht).symm
  have hdist : Tendsto (fun t => dist (F t) (F t₀))
      (𝓝[Icc 0 T] t₀) (𝓝 0) :=
    Filter.Tendsto.congr' hdistEq hsqrt
  have hF : Tendsto F (𝓝[Icc 0 T] t₀) (𝓝 (F t₀)) :=
    Metric.tendsto_nhds.mpr fun ε hε =>
      hdist.eventually (Iio_mem_nhds hε)
  have hnorm : Tendsto (fun t => ‖F t‖) (𝓝[Icc 0 T] t₀) (𝓝 ‖F t₀‖) :=
    (continuous_norm.continuousAt.tendsto.comp hF)
  have hnormSq : Tendsto (fun t => ‖F t‖ ^ 2) (𝓝[Icc 0 T] t₀)
      (𝓝 (‖F t₀‖ ^ 2)) :=
    (continuousAt_id.pow 2).tendsto.comp hnorm
  have hEnergyEventually :
      (fun t => ∫ x, P t x ^ 2 ∂μ) =ᶠ[𝓝[Icc 0 T] t₀] (fun t => ‖F t‖ ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hEnergy t ht
  have hEnergyTendsto : Tendsto (fun t => ∫ x, P t x ^ 2 ∂μ)
      (𝓝[Icc 0 T] t₀) (𝓝 (‖F t₀‖ ^ 2)) :=
    Filter.Tendsto.congr' hEnergyEventually.symm hnormSq
  change Tendsto (fun t => ∫ x, P t x ^ 2 ∂μ)
    (𝓝[Icc 0 T] t₀) (𝓝 (∫ x, P t₀ x ^ 2 ∂μ))
  rw [hEnergy t₀ ht₀]
  exact hEnergyTendsto

end GKEK.Internal.Cauchy
