/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqKineticUpper

/-! # Penalty-uniform local kinetic upper bound -/

@[expose] public section

open MeasureTheory Set Filter
open Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Lemma (lem:kinetic-upper): the physical supremum estimate, including its a.e. and
continuous-representative conclusions. -/
theorem kinetic_upper {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (D₀ D₁ : Set (GKEK.Phase d))
    (hD₀_open : IsOpen D₀) (hD₁_open : IsOpen D₁)
    (hD₀_bounded : Bornology.IsBounded D₀)
    (hD₁_bounded : Bornology.IsBounded D₁)
    (hD₀compact : IsCompact (closure D₀)) (hD₀D₁ : closure D₀ ⊆ D₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      ∀ (κ w : GKEK.Phase d → ℝ),
        GKEK.EssentiallyBoundedOn volume D₁ κ →
        GKEK.EssentiallyBoundedOn volume D₁ w →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ κ x) →
        (∀ᵐ x ∂(volume.restrict D₁), 0 ≤ w x) →
        GKEK.MomentumSobolevOn D₁ w →
        ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
          GKEK.WeakNegativeGeneratorEquationOn .adjoint D₁ U γ ε w
            (fun x => -κ x * w x) →
          let B := C * ε ^ (-(3 * (d : ℝ) / 2)) *
            Real.sqrt (∫ x in D₁, w x ^ 2 ∂volume)
          (∀ᵐ x ∂(volume.restrict D₀), w x ≤ B) ∧
            ∀ wrep : GKEK.Phase d → ℝ, ContinuousOn wrep D₀ →
              wrep =ᵐ[volume.restrict D₀] w → ∀ x ∈ D₀, wrep x ≤ B := by
  exact kinetic_upper_display U hU_lip γ hγ D₀ D₁ hD₀_open hD₁_open
    hD₀_bounded hD₁_bounded hD₀compact hD₀D₁

end GKEK.Internal.Wells

end
