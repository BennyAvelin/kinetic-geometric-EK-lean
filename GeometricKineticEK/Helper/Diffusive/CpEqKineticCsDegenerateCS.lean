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
# Degenerate Cauchy--Schwarz estimate for the kinetic friction matrix
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

/-- The momentum-block Cauchy--Schwarz estimate for `Sγ`, equation (cp:eq:kinetic-cs-degenerate-CS).
-/
theorem kineticCsDegenerateCS {d : ℕ} (γ a : ℝ) (hγ : 0 < γ) (n : GKEK.Phase d)
    (_hn : ‖n‖ = 1) (_hnp : n.p ≠ 0) (ha : a = γ * ‖n.p‖ ^ 2)
    (ξ : GKEK.Phase d) :
    |inner ℝ n (GKEK.Sγ γ ξ)| ^ 2 ≤ a * inner ℝ ξ (GKEK.Sγ γ ξ) := by
  have hleft : inner ℝ n (GKEK.Sγ γ ξ) = γ * inner ℝ n.p ξ.p := by
    simp [GKEK.Sγ, GKEK.Phase.mk, GKEK.Phase.p, real_inner_smul_right]
  have hright : inner ℝ ξ (GKEK.Sγ γ ξ) = γ * ‖ξ.p‖ ^ 2 := by
    simp [GKEK.Sγ, GKEK.Phase.mk, GKEK.Phase.p, real_inner_smul_right]
  have hprod : 0 ≤ ‖n.p‖ * ‖ξ.p‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hcsSq : |inner ℝ n.p ξ.p| ^ 2 ≤ ‖n.p‖ ^ 2 * ‖ξ.p‖ ^ 2 := by
    calc
      |inner ℝ n.p ξ.p| ^ 2 ≤ (‖n.p‖ * ‖ξ.p‖) ^ 2 :=
        (sq_le_sq₀ (abs_nonneg _) hprod).2 (abs_real_inner_le_norm n.p ξ.p)
      _ = ‖n.p‖ ^ 2 * ‖ξ.p‖ ^ 2 := by rw [mul_pow]
  rw [hleft, hright, ha]
  calc
    |γ * inner ℝ n.p ξ.p| ^ 2 = γ ^ 2 * |inner ℝ n.p ξ.p| ^ 2 := by
      rw [abs_mul, abs_of_pos hγ]
      ring
    _ ≤ γ ^ 2 * (‖n.p‖ ^ 2 * ‖ξ.p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hcsSq (sq_nonneg γ)
    _ = (γ * ‖n.p‖ ^ 2) * (γ * ‖ξ.p‖ ^ 2) := by ring

end GKEK.Internal.Diffusive

end
