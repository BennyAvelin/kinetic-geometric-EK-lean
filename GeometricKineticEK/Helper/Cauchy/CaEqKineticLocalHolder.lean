/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimates

/-! # Hölder estimate projection -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- Equation (ca:eq:kinetic-local-holder): project the local Hölder estimate from the uniform local
estimates lemma. -/
theorem kineticLocalHolder {d : ℕ} (hd : 1 ≤ d)
    (r₁ r₀ γ ε M : ℝ) (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) (hr : r₁ < r₀)
    (hγε : 0 < γ * ε) (hM : 0 ≤ M) (z₀ : ℝ × Phase d) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧
      ∀ τ : ℝ, ∀ B : ℝ × Phase d → Pos d, ∀ s u : ℝ × Phase d → ℝ,
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))), ‖B z‖ ≤ M) →
        GKEK.IsKineticCylinderLocalWeakSolution r₀ hr₀ (z₀ + (τ, 0))
          γ ε B s u →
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
              ‖z - z'‖ ^ α) := by
  obtain ⟨α, C, Cupper, hα, hC, hCupper, hHolder, _hUpper⟩ :=
    kineticLocalEstimates hd r₁ r₀ γ ε M hr₁ hr₀ hr hγε hM z₀
  exact ⟨α, C, hα, hC, hHolder⟩

end GKEK.Internal.Cauchy

end
