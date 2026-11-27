/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqCauchyTimeIntegral

/-! # Stationary equation for the absorbed time average -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Wells

/-- Equation (eq:absorbed-average-equation). Integrating the forward Cauchy equation over a finite
interval gives the stationary equation for its time integral. -/
theorem absorbed_average_equation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (κ : GKEK.Phase d → ℝ) (varpi : ℝ → GKEK.Phase d → ℝ)
    (hvarpi : GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip
      hU_nonneg hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0) κ varpi)
    (t τ : ℝ) (ht : 0 ≤ t) (hτ : 0 < τ) :
    let W : GKEK.Phase d → ℝ := fun x =>
      ∫ s in Set.Icc t (t + τ), varpi s x ∂volume
    GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε W
      (fun x => varpi t x - varpi (t + τ) x - κ x * W x) := by
  let T : ℝ := t + τ
  have hT : 0 < T := by
    dsimp [T]
    linarith
  have htT : t < T := by
    dsimp [T]
    linarith
  have havg := GKEK.Internal.Wells.cauchy_time_integral .forward U hU_lip
    hU_nonneg hU_confined γ ε T hγ hε hT (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ))
    κ varpi hvarpi t T ht htT le_rfl
  simpa only [T, integral_zero, add_zero] using havg.1

end GKEK.Internal.Wells

end
