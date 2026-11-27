/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# Two-sided energy bounds on the fixed neck
-/

@[expose] public section

namespace GKEK.Internal.Assembly

/-- Equation (eq:ek-neck-bounds): the split and the modulus bound control the energy on the fixed
bridge. -/
theorem neckEnergy_bounds {d : ℕ} (U : GKEK.Pos d → ℝ)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (modulus : ℝ → ℝ) (r0 rstar Hstar : ℝ) (hr : 0 < rstar)
    (h4r : 4 * rstar < r0)
    (Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d)
    (hsplit : ∀ s y, g s < r0 → G y < r0 →
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) = Hstar - g s + G y + R s y)
    (hR : ∀ s y, g s < r0 → G y < r0 →
      |R s y| ≤ modulus (g s) + modulus (G y))
    (hmodulus : ∀ t, 0 ≤ t → t ≤ 4 * rstar → modulus t ≤ t / 8)
    {s : ℝ} {y : EuclideanSpace ℝ (Fin (2 * d - 1))}
    (hgs0 : 0 ≤ g s) (hgs : g s ≤ 4 * rstar)
    (hGy0 : 0 ≤ G y) (hGy : G y ≤ rstar) :
    Hstar - 9 * g s / 8 + 7 * G y / 8 ≤
        GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ∧
      GKEK.ham U (Φ (WithLp.toLp 2 (s, y))) ≤
        Hstar - 7 * g s / 8 + 9 * G y / 8 := by
  have hgs_lt : g s < r0 := lt_of_le_of_lt hgs h4r
  have hrstar_le : rstar ≤ 4 * rstar := by nlinarith [hr]
  have hGy_le : G y ≤ 4 * rstar := le_trans hGy hrstar_le
  have hGy_lt : G y < r0 := lt_of_le_of_lt hGy_le h4r
  have hmod_g := hmodulus (g s) hgs0 hgs
  have hmod_G := hmodulus (G y) hGy0 hGy_le
  have hR_bound : |R s y| ≤ g s / 8 + G y / 8 := by
    calc
      |R s y| ≤ modulus (g s) + modulus (G y) := hR s y hgs_lt hGy_lt
      _ ≤ g s / 8 + G y / 8 := add_le_add hmod_g hmod_G
  have hR_lower : -(g s / 8 + G y / 8) ≤ R s y :=
    (neg_le_neg hR_bound).trans (neg_abs_le (R s y))
  have hR_upper : R s y ≤ g s / 8 + G y / 8 :=
    (le_abs_self (R s y)).trans hR_bound
  rw [hsplit s y hgs_lt hGy_lt]
  constructor <;> linarith

end GKEK.Internal.Assembly
