/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparison

/-! The perturbation remainder in the kinetic Cauchy--Schwarz norm estimate. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Filter MeasureTheory Topology

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm). The fixed-neighborhood comparison gives
positivity of the unperturbed mass and vanishing of the normalized absolute perturbation error. -/
theorem kineticCsNormRemainderError {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N))) (hKo : IsOpen K) (hKb : Bornology.IsBounded K)
    (hKc : Convex ℝ K) (hK0 : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f R : EuclideanSpace ℝ (Fin N) → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (hfn : ∀ x, 0 ≤ f x) (hf0 : f 0 = 0) (hR : Measurable R)
    (hRb : ∀ x ∈ K, |R x| ≤ f x / 8)
    (hRs : ∀ η : ℝ, 0 < η → ∃ t : ℝ, 0 < t ∧
      ∀ x ∈ K, f x ≤ t → |R x| ≤ η * f x) :
    let Z := fun ε : ℝ => ∫ x in K, Real.exp (-f x / ε)
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
      Tendsto
        (fun ε =>
          (∫ x in K, |Real.exp (-R x / ε) - 1| * Real.exp (-f x / ε)) / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-f x / ε)
  let θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun ε x => Real.exp (-R x / ε)
  let A : ℝ → ℝ := fun ε =>
    (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε
  let B : ℝ → ℝ := fun ε =>
    (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε
  change (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
    Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 0)
  have hRstrong : AEStronglyMeasurable R (volume.restrict K) :=
    hR.aemeasurable.aestronglyMeasurable
  obtain ⟨c, ε₀, hc, hε₀, hmass, hfixed⟩ :=
    fixedComparison K Set.univ hKo hKb hKc hK0 isOpen_univ
      (by intro x hx; trivial) convex_univ f hf (fun x _ => hfn x) hf0
  have hcomparison := hfixed R hRstrong hRb hRs
  change (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
    Tendsto (fun ε => A ε + B ε) (𝓝[>] (0 : ℝ)) (𝓝 0) at hcomparison
  refine ⟨hcomparison.1, ?_⟩
  have hA_nonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ A ε := by
    filter_upwards [hcomparison.1] with ε hZ
    dsimp [A]
    exact div_nonneg (integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)))
      hZ.le
  have hA_le_sum : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε ≤ A ε + B ε := by
    filter_upwards [hcomparison.1] with ε hZ
    apply le_add_of_nonneg_right
    apply div_nonneg _ hZ.le
    apply integral_nonneg
    intro x
    change 0 ≤ (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)
    have hinv : (θ ε x)⁻¹ = Real.exp (R x / ε) := by
      dsimp [θ]
      rw [← Real.exp_neg]
      congr 1
      ring
    rw [hinv]
    dsimp [θ]
    have h₁ := Real.add_one_le_exp (-R x / ε)
    have h₂ := Real.add_one_le_exp (R x / ε)
    have hsum : 2 ≤ Real.exp (-R x / ε) + Real.exp (R x / ε) := by
      calc
        2 = (-R x / ε + 1) + (R x / ε + 1) := by ring
        _ ≤ Real.exp (-R x / ε) + Real.exp (R x / ε) := add_le_add h₁ h₂
    exact mul_nonneg (by linarith) (Real.exp_nonneg _)
  exact squeeze_zero' hA_nonneg hA_le_sum hcomparison.2

end GKEK.Internal.Diffusive
