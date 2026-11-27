/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparisonPolynomialLowerBound
public import GeometricKineticEK.Helper.Diffusive.CgEqFixedComparison

/-! The fixed-neighborhood Gibbs comparison lemma. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Topology

/-- Lemma (cg:lem:fixed-comparison). The fixed polynomial lower bound and the normalized
perturbation limit hold uniformly for each admissible perturbation on the same fixed neighborhood.
-/
theorem fixedComparison {N : ℕ}
    (K V : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (hVopen : IsOpen V) (hKclosure : closure K ⊆ V) (hVconvex : Convex ℝ V)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ V f)
    (hfnonneg : ∀ x ∈ V, 0 ≤ f x) (hfzero : f 0 = 0) :
    ∃ c_f ε₀ : ℝ, 0 < c_f ∧ 0 < ε₀ ∧
      (∀ ε, 0 < ε → ε < ε₀ →
        c_f * ε ^ N ≤ ∫ x in K, Real.exp (-f x / ε)) ∧
      ∀ R : EuclideanSpace ℝ (Fin N) → ℝ,
        AEStronglyMeasurable R (volume.restrict K) →
        (∀ x ∈ K, |R x| ≤ f x / 8) →
        (∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧
          ∀ x ∈ K, f x ≤ tδ → |R x| ≤ δ * f x) →
        let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-f x / ε)
        let θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ :=
          fun ε x => Real.exp (-R x / ε)
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
          Tendsto
            (fun ε =>
              (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε +
                (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨c_f, ε₀, hc, hε₀, hmass⟩ :=
    fixedComparison_polynomialLowerBound K V hKopen hKbounded hKconvex hKzero
      hVopen hKclosure hVconvex f hfconvex hfnonneg hfzero
  refine ⟨c_f, ε₀, hc, hε₀, hmass, ?_⟩
  intro R hRmeas hRbound hRsmall
  exact fixedComparison_limit K V hKopen hKbounded hKconvex hKzero hVopen hKclosure
    hVconvex f hfconvex hfnonneg hfzero R hRmeas hRbound hRsmall

end GKEK.Internal.Diffusive
