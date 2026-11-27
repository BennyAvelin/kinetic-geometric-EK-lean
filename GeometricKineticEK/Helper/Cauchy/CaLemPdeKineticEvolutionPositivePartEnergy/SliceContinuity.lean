/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SliceEnergy

/-!
# Continuity of the positive-part energy for a difference of slices
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology

namespace GKEK.Internal.Cauchy

private theorem positivePartEnergySliceSqBound (a b c d : ℝ) :
    (max (a - b) 0 - max (c - d) 0) ^ 2 ≤
      2 * (a - c) ^ 2 + 2 * (b - d) ^ 2 := by
  have hmax := abs_max_sub_max_le_abs (a - b) (c - d) 0
  have hsquare :
      (max (a - b) 0 - max (c - d) 0) ^ 2 ≤ ((a - b) - (c - d)) ^ 2 := by
    have hsqabs :
        |max (a - b) 0 - max (c - d) 0| ^ 2 ≤ |(a - b) - (c - d)| ^ 2 := by
      exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmax
    simpa only [sq_abs] using hsqabs
  nlinarith [sq_nonneg ((a - c) + (b - d))]

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the
slice-continuity step in the positive-part comparison argument. -/
theorem positivePartEnergySliceContinuity
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : ℝ)
    (u v : ℝ → X → ℝ)
    (hu : ∀ t ∈ Icc 0 T, MemLp (u t) 2 μ)
    (hv : ∀ t ∈ Icc 0 T, MemLp (v t) 2 μ)
    (huc : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂μ) (𝓝[Icc 0 T] t₀) (𝓝 0))
    (hvc : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => ∫ x, (v t x - v t₀ x) ^ 2 ∂μ) (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    ContinuousOn (fun t => (1 / 2) * ∫ x, max (u t x - v t x) 0 ^ 2 ∂μ)
      (Icc 0 T) := by
  let w : ℝ → X → ℝ := fun t x => u t x - v t x
  have hw : ∀ t ∈ Icc 0 T, MemLp (w t) 2 μ := by
    intro t ht
    exact (hu t ht).sub (hv t ht)
  have hcont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => ∫ x, (max (w t x) 0 - max (w t₀ x) 0) ^ 2 ∂μ)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    intro t₀ ht₀
    let p : ℝ → X → ℝ := fun t x => max (w t x) 0
    let F : ℝ → ℝ := fun t => ∫ x, (p t x - p t₀ x) ^ 2 ∂μ
    let A : ℝ → ℝ := fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂μ
    let B : ℝ → ℝ := fun t => ∫ x, (v t x - v t₀ x) ^ 2 ∂μ
    have hA_tendsto : Tendsto A (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa [A] using huc t₀ ht₀
    have hB_tendsto : Tendsto B (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa [B] using hvc t₀ ht₀
    have hsum_tendsto : Tendsto (fun t => 2 * A t + 2 * B t)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa using (hA_tendsto.const_mul 2).add (hB_tendsto.const_mul 2)
    have hF_nonneg : ∀ᶠ t in 𝓝[Icc 0 T] t₀, 0 ≤ F t := by
      filter_upwards [self_mem_nhdsWithin] with t _
      exact integral_nonneg (fun x => sq_nonneg (p t x - p t₀ x))
    have hF_le : ∀ᶠ t in 𝓝[Icc 0 T] t₀, F t ≤ 2 * A t + 2 * B t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hAint : Integrable (fun x => (u t x - u t₀ x) ^ 2) μ :=
        ((hu t ht).sub (hu t₀ ht₀)).integrable_sq
      have hBint : Integrable (fun x => (v t x - v t₀ x) ^ 2) μ :=
        ((hv t ht).sub (hv t₀ ht₀)).integrable_sq
      have hmajor : Integrable (fun x =>
          2 * (u t x - u t₀ x) ^ 2 + 2 * (v t x - v t₀ x) ^ 2) μ :=
        (hAint.const_mul 2).add (hBint.const_mul 2)
      have hdiff_t : MemLp (fun x => u t x - v t x) 2 μ :=
        (hu t ht).sub (hv t ht)
      have hdiff_t₀ : MemLp (fun x => u t₀ x - v t₀ x) 2 μ :=
        (hu t₀ ht₀).sub (hv t₀ ht₀)
      have hp_t : AEStronglyMeasurable (p t) μ := by
        exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
          hdiff_t.aestronglyMeasurable
      have hp_t₀ : AEStronglyMeasurable (p t₀) μ := by
        exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
          hdiff_t₀.aestronglyMeasurable
      have hFmeas : AEStronglyMeasurable (fun x => (p t x - p t₀ x) ^ 2) μ :=
        (hp_t.sub hp_t₀).pow 2
      have hFint : Integrable (fun x => (p t x - p t₀ x) ^ 2) μ := by
        refine hmajor.mono' hFmeas (ae_of_all _ fun x => ?_)
        change ‖(p t x - p t₀ x) ^ 2‖ ≤
          2 * (u t x - u t₀ x) ^ 2 + 2 * (v t x - v t₀ x) ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact positivePartEnergySliceSqBound
          (u t x) (v t x) (u t₀ x) (v t₀ x)
      have hpoint (x : X) :
          (p t x - p t₀ x) ^ 2 ≤
            2 * (u t x - u t₀ x) ^ 2 + 2 * (v t x - v t₀ x) ^ 2 := by
        exact positivePartEnergySliceSqBound
          (u t x) (v t x) (u t₀ x) (v t₀ x)
      have hinter := integral_mono hFint hmajor hpoint
      have hsplit :
          (∫ x, 2 * (u t x - u t₀ x) ^ 2 + 2 * (v t x - v t₀ x) ^ 2 ∂μ) =
            2 * A t + 2 * B t := by
        rw [integral_add (hAint.const_mul 2) (hBint.const_mul 2)]
        simp [A, B, integral_const_mul]
      simpa [F, p, hsplit] using hinter
    change Tendsto F (𝓝[Icc 0 T] t₀) (𝓝 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hsum_tendsto hF_nonneg hF_le
  have henergy : ContinuousOn
      (fun t => ∫ x, max (w t x) 0 ^ 2 ∂μ) (Icc 0 T) :=
    comparisonSliceEnergy μ T w hw hcont
  convert continuousOn_const.mul henergy using 1

end GKEK.Internal.Cauchy
