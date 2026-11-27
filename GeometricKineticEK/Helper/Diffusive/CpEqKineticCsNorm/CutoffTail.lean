/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqTiltedTail

/-! # Vanishing mass beyond the kinetic cutoff -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace GKEK.Internal.Diffusive

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm), using the tilted-tail estimate. A
cutoff whose height is large compared with the temperature has vanishing normalized Gibbs mass. -/
theorem kineticCsNormCutoffTail {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKo : IsOpen K) (hKc : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hf : ConvexOn ℝ K f)
    (hfn : ∀ x ∈ K, 0 ≤ f x) (hf0 : f 0 = 0)
    (hZ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (∫ x in K, Real.exp (-f x / ε)))
    (t : ℝ → ℝ) (ht : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < t ε)
    (htRatio : Tendsto (fun ε => t ε / ε) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto
      (fun ε =>
        (∫ x in {x ∈ K | t ε < f x}, Real.exp (-f x / ε)) /
          (∫ x in K, Real.exp (-f x / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-f x / ε)
  let tail : ℝ → ℝ := fun ε =>
    ∫ x in {x ∈ K | t ε < f x}, Real.exp (-f x / ε)
  have hdecay :
      Tendsto (fun ε : ℝ => (4 : ℝ) ^ N * Real.exp (-((t ε / ε) / 4)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hquarter : Tendsto (fun ε => (t ε / ε) / 4)
        (𝓝[>] (0 : ℝ)) atTop := htRatio.atTop_div_const (by norm_num)
    have harg : Tendsto (fun ε => -((t ε / ε) / 4))
        (𝓝[>] (0 : ℝ)) atBot := tendsto_neg_atTop_atBot.comp hquarter
    have hexp := Real.tendsto_exp_atBot.comp harg
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hexp :
        Tendsto (fun ε : ℝ => (4 : ℝ) ^ N * Real.exp (-((t ε / ε) / 4)))
          (𝓝[>] (0 : ℝ)) (𝓝 ((4 : ℝ) ^ N * 0)))
  have htailBounds : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 ≤ tail ε / Z ε ∧
        tail ε / Z ε ≤ (4 : ℝ) ^ N * Real.exp (-((t ε / ε) / 4)) := by
    filter_upwards [hZ, ht, self_mem_nhdsWithin] with ε hZε htε hε
    have hZε' : 0 < Z ε := by simpa [Z] using hZε
    have htilted := tiltedTail K hKo hKc hK0 f hf hfn hf0 ε hε hZε' 0
      ⟨by norm_num, by norm_num⟩ (t ε) htε
    have hupper : tail ε / Z ε ≤ (4 : ℝ) ^ N * Real.exp (-(t ε) / (4 * ε)) := by
      simpa [tail, Z] using htilted.1.trans htilted.2
    constructor
    · exact div_nonneg (integral_nonneg (fun x => Real.exp_nonneg _)) hZε'.le
    · calc
        tail ε / Z ε ≤ (4 : ℝ) ^ N * Real.exp (-(t ε) / (4 * ε)) := hupper
        _ = (4 : ℝ) ^ N * Real.exp (-((t ε / ε) / 4)) := by
          apply congrArg (fun x : ℝ => (4 : ℝ) ^ N * Real.exp x)
          field_simp [ne_of_gt hε]
  change Tendsto (fun ε : ℝ => tail ε / Z ε) (𝓝[>] (0 : ℝ)) (𝓝 0)
  apply squeeze_zero'
  · filter_upwards [htailBounds] with ε hε
    exact hε.1
  · filter_upwards [htailBounds] with ε hε
    exact hε.2
  · exact hdecay

end GKEK.Internal.Diffusive
