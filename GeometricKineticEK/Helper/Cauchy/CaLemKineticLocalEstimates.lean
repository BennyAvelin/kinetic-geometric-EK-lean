/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesRegularityNoteRoute

/-! # Uniform local kinetic estimates -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- Lemma (ca:lem:kinetic-local-estimates): source-faithful local Hölder and upper estimates, with
constants uniform under common time translations. The regularity-note route supplies the shared
constants. -/
theorem kineticLocalEstimates {d : ℕ} (hd : 1 ≤ d)
    (r₁ r₀ γ ε M : ℝ) (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) (hr : r₁ < r₀)
    (hγε : 0 < γ * ε) (hM : 0 ≤ M) (z₀ : ℝ × Phase d) :
    ∃ α C Cupper : ℝ, 0 < α ∧ 0 < C ∧ 0 < Cupper ∧
      (∀ τ : ℝ, ∀ B : ℝ × Phase d → Pos d, ∀ s u : ℝ × Phase d → ℝ,
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))), ‖B z‖ ≤ M) →
        GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀ (z₀ + (τ, 0)) γ ε B s u →
        ∃ v : ℝ × Phase d → ℝ,
          ContinuousOn v (GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0))) ∧
          (∀ᵐ z ∂volume.restrict
            (GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0))), v z = u z) ∧
          (∀ z ∈ GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0)),
            |v z| ≤ C *
              (GKEK.Internal.Cauchy.localLpNorm u 2
                (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))) +
                GKEK.Internal.Cauchy.localLpNorm s ⊤
                  (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0)))) ∧
          ∀ z z', z ∈ GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0)) →
            z' ∈ GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0)) →
            |v z - v z'| ≤ C *
              (GKEK.Internal.Cauchy.localLpNorm u 2
                (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))) +
                GKEK.Internal.Cauchy.localLpNorm s ⊤
                  (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0)))) *
              ‖z - z'‖ ^ α)) ∧
      (∀ τ : ℝ, ∀ B : ℝ × Phase d → Pos d, ∀ u : ℝ × Phase d → ℝ,
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))), ‖B z‖ ≤ M) →
        GKEK.IsKineticCylinderUpperBoundSubsolution r₀ hr₀ (z₀ + (τ, 0))
          γ ε B u →
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0))),
          u z ≤ Cupper * GKEK.Internal.Cauchy.localLpNorm u 2
            (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0)))) := by
  exact kineticLocalEstimatesRegularityNoteRoute hd r₁ r₀ γ ε M hr₁ hr₀ hr hγε hM z₀

end GKEK.Internal.Cauchy

end
