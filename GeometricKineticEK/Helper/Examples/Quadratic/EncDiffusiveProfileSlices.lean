/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# Axis comparison for two diffusive profile packages
-/

@[expose] public section

namespace GKEK.Internal.Examples.Quadratic

private theorem abs_sub_le_sum (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  calc
    |x - y| = |x + -y| := rfl
    _ ≤ |x| + |-y| := abs_add_le _ _
    _ = |x| + |y| := by rw [abs_neg]

/-- The two local split estimates compare the profiles on
the corresponding axes of their common domain. -/
theorem encDiffusiveProfileSlices {d : ℕ} (U : GKEK.Pos d → ℝ)
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ r₀' : ℝ) (g g' : ℝ → ℝ)
    (G G' : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω ω' : ℝ → ℝ)
    (hr₀ : 0 < r₀) (hr₀' : 0 < r₀')
    (hg₀ : g 0 = 0) (hg₀' : g' 0 = 0)
    (hG₀ : G 0 = 0) (hG₀' : G' 0 = 0)
    (hω₀ : ω 0 = 0) (hω₀' : ω' 0 = 0)
    (hI : I.1 ⊆ {s | g s < r₀} ∩ {s | g' s < r₀'})
    (hY : I.2 ⊆ {y | G y < r₀} ∩ {y | G' y < r₀'})
    (h : ∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        ω (g s) + ω (G y))
    (h' : ∀ s y, g' s < r₀' → G' y < r₀' →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g' s + G' y)| ≤
        ω' (g' s) + ω' (G' y)) :
    (∀ s ∈ I.1, |g s - g' s| ≤ ω (g s) + ω' (g' s)) ∧
      (∀ y ∈ I.2, |G y - G' y| ≤ ω (G y) + ω' (G' y)) := by
  constructor
  · intro s hs
    have hgs : g s < r₀ := (hI hs).1
    have hg's : g' s < r₀' := (hI hs).2
    have hG0r : G 0 < r₀ := by simpa only [hG₀] using hr₀
    have hG0r' : G' 0 < r₀' := by simpa only [hG₀'] using hr₀'
    let H : ℝ := GKEK.ham U (z + P (WithLp.toLp 2 (s, 0)))
    have hb : |H - (Hs - g s)| ≤ ω (g s) := by
      simpa only [H, hG₀, hω₀, add_zero] using h s 0 hgs hG0r
    have hb' : |H - (Hs - g' s)| ≤ ω' (g' s) := by
      simpa only [H, hG₀', hω₀', add_zero] using h' s 0 hg's hG0r'
    have harg : g s - g' s =
        (H - (Hs - g s)) - (H - (Hs - g' s)) := by
      ring
    calc
      |g s - g' s| = |(H - (Hs - g s)) - (H - (Hs - g' s))| := by
        rw [harg]
      _ ≤ |H - (Hs - g s)| + |H - (Hs - g' s)| := by
        exact abs_sub_le_sum _ _
      _ ≤ ω (g s) + ω' (g' s) := add_le_add hb hb'
  · intro y hy
    have hGy : G y < r₀ := (hY hy).1
    have hGy' : G' y < r₀' := (hY hy).2
    have hg0r : g 0 < r₀ := by simpa only [hg₀] using hr₀
    have hg0r' : g' 0 < r₀' := by simpa only [hg₀'] using hr₀'
    let H : ℝ := GKEK.ham U (z + P (WithLp.toLp 2 (0, y)))
    have hb : |H - (Hs + G y)| ≤ ω (G y) := by
      simpa only [H, hg₀, hω₀, sub_zero, zero_add] using h 0 y hg0r hGy
    have hb' : |H - (Hs + G' y)| ≤ ω' (G' y) := by
      simpa only [H, hg₀', hω₀', sub_zero, zero_add] using h' 0 y hg0r' hGy'
    have harg : G y - G' y =
        -((H - (Hs + G y)) - (H - (Hs + G' y))) := by
      ring
    calc
      |G y - G' y| = |(H - (Hs + G y)) - (H - (Hs + G' y))| := by
        rw [harg, abs_neg]
      _ ≤ |H - (Hs + G y)| + |H - (Hs + G' y)| := by
        exact abs_sub_le_sum _ _
      _ ≤ ω (G y) + ω' (G' y) := add_le_add hb hb'

end GKEK.Internal.Examples.Quadratic

end
