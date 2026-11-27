/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqCauchyEnergy.RatesIntegrable
public import GeometricKineticEK.Helper.Wells.EqCauchyEnergy.StripPrefix
public import GeometricKineticEK.Helper.Wells.EqCauchyEnergy.Subinterval

/-! # Cauchy energy identity between arbitrary times -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- For either kinetic operator, the whole-time Cauchy solution has one finite-strip
momentum-gradient witness giving the energy identity between any two times (equation
(eq:cauchy-energy). -/
theorem cauchy_energy {d : ℕ} (hd : 1 ≤ d)
    (direction : GKEK.KineticOperatorDirection) (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (κ : GKEK.Phase d → ℝ) (u : ℝ → GKEK.Phase d → ℝ)
    (hu : GKEK.Internal.Wells.kineticCauchySolution direction U hU_lip
      hU_nonneg hU_confined γ hγ ε hε f g κ u) :
    ∀ T : ℝ, 0 < T →
      ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
        MemLp (Function.uncurry u) (2 : ℝ≥0∞)
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
        MemLp G (2 : ℝ≥0∞)
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
        GKEK.HasWeakMomentumGradientSpacetimeOn
          (Ioo 0 T ×ˢ (univ : Set (GKEK.Phase d)))
          (Function.uncurry u) G ∧
        ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ T →
          (1 / 2) * ∫ x, (u t₂ x) ^ 2 ∂GKEK.gibbs U ε +
              ∫ t in Ioc t₁ t₂,
                (γ * ε * ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε +
                  ∫ x, κ x * (u t x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
            (1 / 2) * ∫ x, (u t₁ x) ^ 2 ∂GKEK.gibbs U ε +
              ∫ t in Ioc t₁ t₂,
                ∫ x, g (t, x) * u t x ∂GKEK.gibbs U ε ∂volume := by
  rcases hu with ⟨_, _, _, _, hκBound, hgBound, _, huStrip⟩
  intro T hT
  have hstrip := huStrip T hT
  rcases hstrip.graph with ⟨_, huMem, _, _⟩
  obtain ⟨G, hGMem, hGWeak, hPrefixRaw⟩ :=
    cauchy_energy_strip_prefix hd direction U hU_lip hU_nonneg hU_confined
      γ ε T hγ hε f g κ u hstrip
  have hgBoundStrip :
      GKEK.EssentiallyBoundedOn volume (Ioo 0 T ×ˢ (univ : Set (GKEK.Phase d))) g := by
    unfold GKEK.EssentiallyBoundedOn at hgBound ⊢
    apply hgBound.mono_measure
    apply Measure.restrict_mono_set volume
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨ht.1, hx⟩
  have hRates := cauchy_energy_rates_integrable U hU_lip hU_nonneg hU_confined
    (γ * ε) ε T hε g κ u G hgBoundStrip hκBound huMem hGMem
  let E : ℝ → ℝ := fun t => (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε
  let D : ℝ → ℝ := fun t =>
    γ * ε * ∫ x, ‖G (t, x)‖ ^ 2 ∂GKEK.gibbs U ε +
      ∫ x, κ x * (u t x) ^ 2 ∂GKEK.gibbs U ε
  let S : ℝ → ℝ := fun t => ∫ x, g (t, x) * u t x ∂GKEK.gibbs U ε
  let E₀ : ℝ := (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε
  have hD : IntegrableOn D (Ioo 0 T) volume := by
    simpa [D] using hRates.1
  have hS : IntegrableOn S (Ioo 0 T) volume := by
    simpa [S] using hRates.2
  have hPrefix : ∀ t, t ∈ Icc 0 T →
      E t + ∫ s in Ioo 0 t, D s ∂volume = E₀ + ∫ s in Ioo 0 t, S s ∂volume := by
    intro t ht
    simpa [E, D, S, E₀] using hPrefixRaw t ht
  refine ⟨G, huMem, hGMem, hGWeak, ?_⟩
  intro t₁ t₂ ht₁ ht₁₂ ht₂
  have hsub := cauchy_energy_subinterval T E D S E₀ hD hS hPrefix
    t₁ t₂ ht₁ ht₁₂.le ht₂
  simpa [E, D, S] using hsub

end GKEK.Internal.Wells
