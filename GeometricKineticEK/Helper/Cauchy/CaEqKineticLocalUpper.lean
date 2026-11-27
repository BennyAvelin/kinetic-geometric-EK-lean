/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimates

/-! # Local upper estimate for kinetic subsolutions -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- Equation (ca:eq:kinetic-local-upper): the local upper estimate follows from the subsolution
branch of the shared cylinder estimates. -/
theorem kineticLocalUpper {d : ℕ} (hd : 1 ≤ d)
    (r₁ r₀ γ ε M : ℝ) (hr₁ : 0 < r₁) (hr₀ : 0 < r₀) (hr : r₁ < r₀)
    (hγε : 0 < γ * ε) (hM : 0 ≤ M) (z₀ : ℝ × Phase d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ τ : ℝ, ∀ B : ℝ × Phase d → Pos d, ∀ u : ℝ × Phase d → ℝ,
        (∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))), ‖B z‖ ≤ M) →
        GKEK.IsKineticCylinderUpperBoundSubsolution r₀ hr₀ (z₀ + (τ, 0))
          γ ε B u →
        ∀ᵐ z ∂volume.restrict
          (GKEK.kineticCylinder r₁ hr₁ (z₀ + (τ, 0))),
          u z ≤ C * GKEK.Internal.Cauchy.localLpNorm u 2
            (GKEK.kineticCylinder r₀ hr₀ (z₀ + (τ, 0))) := by
  obtain ⟨_, _, Cupper, _, _, hCupper, _, hUpper⟩ :=
    kineticLocalEstimates hd r₁ r₀ γ ε M hr₁ hr₀ hr hγε hM z₀
  exact ⟨Cupper, hCupper, hUpper⟩

end GKEK.Internal.Cauchy

end
