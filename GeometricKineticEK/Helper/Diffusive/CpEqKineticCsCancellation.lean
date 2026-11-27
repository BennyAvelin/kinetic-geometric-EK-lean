/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Frozen.Defs.Mgamma
public import GeometricKineticEK.Frozen.Defs.Chart

/-!
# Kinetic Cauchy–Schwarz cancellation

The pointwise matrix identity used in the kinetic Cauchy–Schwarz estimate.
-/

@[expose] public section

open scoped InnerProductSpace

namespace GKEK.Internal.Diffusive

/-- The two kinetic pairings cancel as in equation (cp:eq:kinetic-cs-cancellation). -/
theorem kineticCsCancellation {d : ℕ} (γ a : ℝ) (hγ : 0 < γ)
    (n w : GKEK.Phase d) (_hn : ‖n‖ = 1) (_hnp : n.p ≠ 0)
    (_ha : a = γ * ‖n.p‖ ^ 2) (hchart : GKEK.Mγ γ n = a • w)
    (ξ : GKEK.Phase d) :
    a * inner ℝ w ξ + inner ℝ n (GKEK.Mγ γ ξ) =
        inner ℝ (GKEK.Mγ γ n) ξ + inner ℝ n (GKEK.Mγ γ ξ) ∧
      inner ℝ (GKEK.Mγ γ n) ξ + inner ℝ n (GKEK.Mγ γ ξ) =
        2 * inner ℝ n (GKEK.Sγ γ ξ) := by
  have _hγ_nonneg : 0 ≤ γ := hγ.le
  constructor
  · rw [hchart]
    simp [inner_smul_left]
  · simp [GKEK.Mγ, GKEK.Sγ, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      inner_add_left, inner_add_right, inner_neg_left, inner_neg_right,
      inner_smul_left, inner_smul_right, real_inner_comm]
    ring

end GKEK.Internal.Diffusive

end
