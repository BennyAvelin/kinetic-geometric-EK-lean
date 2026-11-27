/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqPdeLiftingSelection.CauchyWeakSub
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.DifferenceMomentum

/-! # Difference of finite-strip kinetic Cauchy solutions -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

/-- A step in the proof of equation (ca:eq:pde-lifting-selection): subtracting two finite-strip
Cauchy solutions with the same absorption preserves the full solution class. -/
theorem pde_lifting_cauchy_sub {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (f₁ f₂ : GKEK.Phase d → ℝ) (g₁ g₂ : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u₁ u₂ : ℝ → GKEK.Phase d → ℝ)
    (hu₁ : IsKineticCauchySolution direction U γ ε T f₁ g₁ κ u₁)
    (hu₂ : IsKineticCauchySolution direction U γ ε T f₂ g₂ κ u₂) :
    IsKineticCauchySolution direction U γ ε T
      (fun x => f₁ x - f₂ x) (fun z => g₁ z - g₂ z) κ
      (fun t x => u₁ t x - u₂ t x) := by
  classical
  have hdata : IsBoundedKineticCauchyData T (fun x => f₁ x - f₂ x)
      (fun z => g₁ z - g₂ z) κ := by
    rcases hu₁.data.2 with ⟨hf₁, hg₁, hκ, hκnonneg⟩
    rcases hu₂.data.2 with ⟨hf₂, hg₂, _, _⟩
    refine ⟨?_, ?_, hκ, hκnonneg⟩
    · change MemLp (fun x => f₁ x - f₂ x) ⊤
        (volume.restrict (Set.univ : Set (GKEK.Phase d)))
      exact hf₁.sub hf₂
    · change MemLp (fun z => g₁ z - g₂ z) ⊤
        (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
      exact hg₁.sub hg₂
  have hbounded : EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
      (Function.uncurry (fun t x => u₁ t x - u₂ t x)) := by
    change MemLp (Function.uncurry u₁ - Function.uncurry u₂) ⊤
      (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))))
    exact hu₁.bounded.sub hu₂.bounded
  have hinitial : (fun x => u₁ 0 x - u₂ 0 x) =ᵐ[GKEK.gibbs U ε]
      (fun x => f₁ x - f₂ x) := by
    filter_upwards [hu₁.initial, hu₂.initial] with x hx₁ hx₂
    rw [hx₁, hx₂]
  have hgraph : KineticCauchyGraphSpace U ε T (fun t x => u₁ t x - u₂ t x) := by
    rcases hu₁.graph with ⟨G₁, hu₁L2, hG₁L2, hG₁⟩
    rcases hu₂.graph with ⟨G₂, hu₂L2, hG₂L2, hG₂⟩
    refine ⟨fun z => G₁ z - G₂ z, ?_, hG₁L2.sub hG₂L2, ?_⟩
    · change MemLp (Function.uncurry u₁ - Function.uncurry u₂) 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
      exact hu₁L2.sub hu₂L2
    · change HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)))
        (Function.uncurry u₁ - Function.uncurry u₂) (fun z => G₁ z - G₂ z)
      exact GKEK.Internal.Cauchy.comparisonDifferenceMomentum _ _ _ _ _ hG₁ hG₂
  have hslice : ∀ t ∈ Icc 0 T,
      MemLp (fun x => u₁ t x - u₂ t x) 2 (GKEK.gibbs U ε) := by
    intro t ht
    exact (hu₁.slice_L2 t ht).sub (hu₂.slice_L2 t ht)
  have hcont : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => ∫ x,
        ((u₁ t x - u₂ t x) - (u₁ t₀ x - u₂ t₀ x)) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    intro t₀ ht₀
    let E₁ : ℝ → ℝ := fun t => ∫ x, (u₁ t x - u₁ t₀ x) ^ 2 ∂GKEK.gibbs U ε
    let E₂ : ℝ → ℝ := fun t => ∫ x, (u₂ t x - u₂ t₀ x) ^ 2 ∂GKEK.gibbs U ε
    let E : ℝ → ℝ := fun t => ∫ x,
      ((u₁ t x - u₂ t x) - (u₁ t₀ x - u₂ t₀ x)) ^ 2 ∂GKEK.gibbs U ε
    have hE₁ : Tendsto E₁ (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa only [E₁] using hu₁.cont_L2 t₀ ht₀
    have hE₂ : Tendsto E₂ (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa only [E₂] using hu₂.cont_L2 t₀ ht₀
    have hE₁two : Tendsto (fun t => (2 : ℝ) * E₁ t)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hE₁)
    have hE₂two : Tendsto (fun t => (2 : ℝ) * E₂ t)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul hE₂)
    have hupperTendsto : Tendsto (fun t => 2 * E₁ t + 2 * E₂ t)
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa using hE₁two.add hE₂two
    have hE₁int : ∀ t ∈ Icc 0 T,
        Integrable (fun x => (u₁ t x - u₁ t₀ x) ^ 2) (GKEK.gibbs U ε) := by
      intro t ht
      exact ((hu₁.slice_L2 t ht).sub (hu₁.slice_L2 t₀ ht₀)).integrable_sq
    have hE₂int : ∀ t ∈ Icc 0 T,
        Integrable (fun x => (u₂ t x - u₂ t₀ x) ^ 2) (GKEK.gibbs U ε) := by
      intro t ht
      exact ((hu₂.slice_L2 t ht).sub (hu₂.slice_L2 t₀ ht₀)).integrable_sq
    have hEint : ∀ t ∈ Icc 0 T,
        Integrable (fun x => ((u₁ t x - u₂ t x) - (u₁ t₀ x - u₂ t₀ x)) ^ 2)
          (GKEK.gibbs U ε) := by
      intro t ht
      have hmem : MemLp
          (fun x => (u₁ t x - u₁ t₀ x) - (u₂ t x - u₂ t₀ x)) 2
          (GKEK.gibbs U ε) := by
        exact ((hu₁.slice_L2 t ht).sub (hu₁.slice_L2 t₀ ht₀)).sub
          ((hu₂.slice_L2 t ht).sub (hu₂.slice_L2 t₀ ht₀))
      convert hmem.integrable_sq using 1
      funext x
      ring
    have hbounds : ∀ t ∈ Icc 0 T, 0 ≤ E t ∧ E t ≤ 2 * E₁ t + 2 * E₂ t := by
      intro t ht
      have hsumInt : Integrable
          (fun x => 2 * (u₁ t x - u₁ t₀ x) ^ 2 + 2 * (u₂ t x - u₂ t₀ x) ^ 2)
          (GKEK.gibbs U ε) := by
        exact ((hE₁int t ht).const_mul 2).add ((hE₂int t ht).const_mul 2)
      have hpoint : ∀ x,
          ((u₁ t x - u₂ t x) - (u₁ t₀ x - u₂ t₀ x)) ^ 2 ≤
            2 * (u₁ t x - u₁ t₀ x) ^ 2 + 2 * (u₂ t x - u₂ t₀ x) ^ 2 := by
        intro x
        nlinarith [sq_nonneg ((u₁ t x - u₁ t₀ x) + (u₂ t x - u₂ t₀ x))]
      refine ⟨integral_nonneg (fun x => sq_nonneg _), ?_⟩
      calc
        E t ≤ ∫ x, 2 * (u₁ t x - u₁ t₀ x) ^ 2 +
            2 * (u₂ t x - u₂ t₀ x) ^ 2 ∂GKEK.gibbs U ε :=
          integral_mono (hEint t ht) hsumInt hpoint
        _ = 2 * E₁ t + 2 * E₂ t := by
          rw [integral_add (by exact (hE₁int t ht).const_mul 2)
            (by exact (hE₂int t ht).const_mul 2)]
          simp only [integral_const_mul, E₁, E₂]
    have hnonneg : ∀ᶠ t in 𝓝[Icc 0 T] t₀, 0 ≤ E t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hbounds t ht).1
    have hle : ∀ᶠ t in 𝓝[Icc 0 T] t₀, E t ≤ 2 * E₁ t + 2 * E₂ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hbounds t ht).2
    simpa only [E] using squeeze_zero' hnonneg hle hupperTendsto
  exact
    { data := ⟨hu₁.data.1, hdata⟩
      bounded := hbounded
      initial := hinitial
      graph := hgraph
      slice_L2 := hslice
      cont_L2 := hcont
      weak := GKEK.Internal.Capacity.pde_lifting_cauchy_weak_sub
        direction U γ ε T hγ hε hUlip hU0 f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂ }

end GKEK.Internal.Capacity

end
