/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds

/-!
# Lateral energy gap at the active cutoff
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

/-- Equation (cg:eq:component-lateral-gap): the neck lower bound gives a uniform energy gap on the
lateral boundary at the active cutoff. -/
theorem componentLateralGap {d : ℕ} (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (r0 rstar Hstar : ℝ) (hr : 0 < rstar)
    (h4r : 4 * rstar < r0) (hH : Hstar = GKEK.ham U z)
    (hsplit : ∀ s y, g s < r0 → G y < r0 →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) = Hstar - g s + G y + R s y)
    (hR : ∀ s y, g s < r0 → G y < r0 →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y))
    (homegaMod : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1)))
    (hgs0 : 0 ≤ g s) (hgs : g s ≤ rstar / 8)
    (hGy0 : 0 ≤ G y) (hGy : G y = rstar) :
    Hstar + 47 * rstar / 64 ≤ GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) := by
  have _hbase := hH
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  have hgs_le : g s ≤ 4 * rstar := by
    linarith [hr]
  have hGy_le : G y ≤ rstar := by
    rw [hGy]
  have hbounds := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod
    r0 rstar Hstar hr h4r Φ
    (by
      intro s' y' hs' hy'
      simpa [Φ] using hsplit s' y' hs' hy')
    hR homegaMod hgs0 hgs_le hGy0 hGy_le
  rcases hbounds with ⟨hlower, _⟩
  rw [hGy] at hlower
  have hnumeric : Hstar + 47 * rstar / 64 ≤
      Hstar - 9 * g s / 8 + 7 * rstar / 8 := by
    nlinarith [hgs]
  exact hnumeric.trans (by simpa [Φ] using hlower)

end GKEK.Internal.Diffusive
