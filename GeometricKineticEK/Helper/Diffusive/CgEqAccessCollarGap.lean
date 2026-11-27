/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkNeckBounds

/-!
# Energy bound on the access collars
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

/-- Equation (cg:eq:access-collar-gap): the neck upper bound persists on a transverse contraction
throughout either access collar. -/
theorem accessCollarGap {d : ℕ} (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (omegaMod : ℝ → ℝ) (r0 rstar rtilde Hstar : ℝ)
    (hrstar : 0 < rstar) (hrt : 0 < rtilde ∧ 100 * rtilde < rstar)
    (h4r : 4 * rstar < r0) (hH : Hstar = GKEK.ham U z)
    (hGconv : ConvexOn ℝ Set.univ G) (hGnonneg : ∀ y, 0 ≤ G y)
    (hGzero : G 0 = 0)
    (hsplit : ∀ s y, g s < r0 → G y < r0 →
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) = Hstar - g s + G y + R s y)
    (hR : ∀ s y, g s < r0 → G y < r0 →
      |R s y| ≤ omegaMod (g s) + omegaMod (G y))
    (homegaMod : ∀ t, 0 ≤ t → t ≤ 4 * rstar → omegaMod t ≤ t / 8)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) (α : ℝ)
    (hgs : 4 * rtilde ≤ g s ∧ g s ≤ 4 * rstar)
    (hGy : 0 ≤ G y ∧ G y ≤ rtilde)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    GKEK.ham U (z + P (WithLp.toLp 2 (s, α • y))) ≤ Hstar - 19 * rtilde / 8 := by
  have _hbase := hH
  have hcontract : G (α • y) ≤ α * G y := by
    have hconv := hGconv.2 (Set.mem_univ (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))
      (Set.mem_univ y) (by linarith [hα.2]) hα.1 (by ring : (1 - α) + α = 1)
    simpa [hGzero] using hconv
  have hGycontract : G (α • y) ≤ rtilde := by
    calc
      G (α • y) ≤ α * G y := hcontract
      _ ≤ α * rtilde := mul_le_mul_of_nonneg_left hGy.2 hα.1
      _ ≤ rtilde := by
        nlinarith [mul_nonneg hrt.1.le (sub_nonneg.mpr hα.2)]
  have hfour : 0 ≤ 4 * rtilde := by nlinarith [hrt.1]
  have hgs0 : 0 ≤ g s := hfour.trans hgs.1
  have hrtltstar : rtilde < rstar := by nlinarith [hrt.1, hrt.2]
  have hGyStar : G (α • y) ≤ rstar := hGycontract.trans hrtltstar.le
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  have hbounds := GKEK.Internal.Assembly.neckEnergy_bounds U g G R omegaMod
    r0 rstar Hstar hrstar h4r Φ
    (by
      intro s' y' hs' hy'
      exact hsplit s' y' hs' hy')
    hR homegaMod (s := s) (y := α • y) hgs0 hgs.2 (hGnonneg (α • y)) hGyStar
  calc
    GKEK.ham U (z + P (WithLp.toLp 2 (s, α • y))) ≤
        Hstar - 7 * g s / 8 + 9 * G (α • y) / 8 := by
      simpa [Φ] using hbounds.2
    _ ≤ Hstar - 19 * rtilde / 8 := by
      nlinarith [hgs.1, hGycontract]

end GKEK.Internal.Diffusive
