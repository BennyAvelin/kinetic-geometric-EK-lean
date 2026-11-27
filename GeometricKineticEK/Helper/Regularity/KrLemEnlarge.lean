/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemEnlargeShear

/-!
# Enlargement of intersecting covering cylinders
-/

@[expose] public section

namespace GKEK.Internal.Regularity

private theorem enlarge_mem_coordinates {d : ℕ} {s : ℝ} (hs : 0 < s)
    (c z : ℝ × GKEK.Phase d)
    (hz : z ∈ coveringCylinder s hs c) :
    c.1 - 2 * s ^ 2 < z.1 ∧ z.1 ≤ c.1 + 2 * s ^ 2 ∧
      ‖z.2.q - c.2.q - (z.1 - c.1) • c.2.p‖ < 8 * s ^ 3 ∧
      ‖z.2.p - c.2.p‖ < 2 * s := by
  simp only [coveringCylinder, GKEK.kineticCylinder, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_toLp, Set.mem_ofPred_eq] at hz
  rcases hz with ⟨ht, htop, hq, hp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · have hcancel :
        WithLp.fst z.2 - (WithLp.fst c.2 + (2 * s ^ 2) • WithLp.snd c.2) -
            (z.1 - (c.1 + 2 * s ^ 2)) • WithLp.snd c.2 =
          WithLp.fst z.2 - WithLp.fst c.2 - (z.1 - c.1) • WithLp.snd c.2 := by
      module
    simp only [add_zero] at hq
    rw [hcancel] at hq
    simpa [GKEK.Phase.q, GKEK.Phase.p,
      show (2 * s) ^ 3 = 8 * s ^ 3 by ring] using hq
  · simpa [zero_add, add_zero, GKEK.Phase.p] using hp

/-- The enlargement-under-intersection lemma: if two covering cylinders intersect and `s₁ ≤ 2 s₂`,
then the first lies in the fivefold enlargement of the second (the enlargement-under-intersection
lemma). -/
theorem enlargeCoveringCylinders {d : ℕ} (z₁ z₂ : ℝ × GKEK.Phase d)
    (s₁ s₂ : ℝ) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (hint : (coveringCylinder s₁ hs₁ z₁ ∩ coveringCylinder s₂ hs₂ z₂).Nonempty)
    (hscale : s₁ ≤ 2 * s₂) :
    coveringCylinder s₁ hs₁ z₁ ⊆ coveringCylinder (5 * s₂) (by positivity) z₂ := by
  obtain ⟨p, hp⟩ := hint
  have hp₁c := enlarge_mem_coordinates hs₁ z₁ p hp.1
  have hp₂c := enlarge_mem_coordinates hs₂ z₂ p hp.2
  intro z hz
  have hzc := enlarge_mem_coordinates hs₁ z₁ z hz
  have hshear := coveringCylinderShear z₁ z₂ s₁ s₂ hs₁ hs₂ p hp.1 hp.2 hscale z hz
  rcases hp₁c with ⟨hp₁lo, hp₁hi, _, hp₁v⟩
  rcases hp₂c with ⟨hp₂lo, hp₂hi, _, hp₂v⟩
  rcases hzc with ⟨hzlo, hzhi, _, hzv⟩
  have htimeZP : |z.1 - p.1| < 4 * s₁ ^ 2 := by
    rw [abs_lt]
    constructor <;> nlinarith
  have htimeP2 : |p.1 - z₂.1| ≤ 2 * s₂ ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have htime : |z.1 - z₂.1| < 18 * s₂ ^ 2 := by
    calc
      |z.1 - z₂.1| = |(z.1 - p.1) + (p.1 - z₂.1)| := by congr 1; ring
      _ ≤ |z.1 - p.1| + |p.1 - z₂.1| := abs_add_le _ _
      _ < 4 * s₁ ^ 2 + 2 * s₂ ^ 2 := add_lt_add_of_lt_of_le htimeZP htimeP2
      _ ≤ 18 * s₂ ^ 2 := by nlinarith [sq_nonneg s₂]
  have hvel1 : ‖z.2.p - z₁.2.p‖ < 2 * s₁ := by
    simpa [norm_sub_rev] using hzv
  have hpvel1 : ‖z₁.2.p - p.2.p‖ < 2 * s₁ := by
    simpa [norm_sub_rev] using hp₁v
  have hpvel2 : ‖p.2.p - z₂.2.p‖ < 2 * s₂ := hp₂v
  have hvel : ‖z.2.p - z₂.2.p‖ < 10 * s₂ := by
    calc
      ‖z.2.p - z₂.2.p‖ =
          ‖(z.2.p - z₁.2.p) + (z₁.2.p - p.2.p) + (p.2.p - z₂.2.p)‖ := by
            congr 1; abel
      _ ≤ ‖z.2.p - z₁.2.p‖ + ‖z₁.2.p - p.2.p‖ + ‖p.2.p - z₂.2.p‖ := by
            calc
              _ ≤ ‖(z.2.p - z₁.2.p) + (z₁.2.p - p.2.p)‖ +
                  ‖p.2.p - z₂.2.p‖ := norm_add_le _ _
              _ ≤ ‖z.2.p - z₁.2.p‖ + ‖z₁.2.p - p.2.p‖ +
                  ‖p.2.p - z₂.2.p‖ := by gcongr; exact norm_add_le _ _
      _ < 2 * s₁ + 2 * s₁ + 2 * s₂ := by linarith
      _ ≤ 10 * s₂ := by nlinarith
  have htimeLo : z₂.1 - 2 * (5 * s₂) ^ 2 < z.1 := by
    rw [abs_lt] at htime
    nlinarith [sq_nonneg s₂]
  have htimeHi : z.1 ≤ z₂.1 + 2 * (5 * s₂) ^ 2 := by
    rw [abs_lt] at htime
    nlinarith [sq_nonneg s₂]
  have hpos : ‖z.2.q - z₂.2.q - (z.1 - z₂.1) • z₂.2.p‖ <
      ((2 * (5 * s₂)) ^ 3) := by
    calc
      ‖z.2.q - z₂.2.q - (z.1 - z₂.1) • z₂.2.p‖ < 232 * s₂ ^ 3 := by
        simpa only [sub_add_eq_sub_sub] using hshear
      _ < (2 * (5 * s₂)) ^ 3 := by nlinarith [sq_pos_of_pos hs₂]
  change z ∈ coveringCylinder (5 * s₂) (by positivity) z₂
  simp only [coveringCylinder, GKEK.kineticCylinder, GKEK.kolmogorovMul,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_fst,
    WithLp.ofLp_snd, WithLp.ofLp_toLp, Set.mem_ofPred_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [htimeLo]
  · nlinarith [htimeHi]
  · have hcancel :
        WithLp.fst z.2 - (WithLp.fst z₂.2 + (2 * (5 * s₂) ^ 2) • WithLp.snd z₂.2) -
            (z.1 - (z₂.1 + 2 * (5 * s₂) ^ 2)) • WithLp.snd z₂.2 =
          WithLp.fst z.2 - WithLp.fst z₂.2 - (z.1 - z₂.1) • WithLp.snd z₂.2 := by
      module
    simp only [add_zero] at *
    rw [hcancel]
    simpa [GKEK.Phase.q, GKEK.Phase.p, show (2 * (5 * s₂)) ^ 3 =
      1000 * s₂ ^ 3 by ring] using hpos
  · rw [show 2 * (5 * s₂) = 10 * s₂ by ring]
    simpa [zero_add, add_zero, GKEK.Phase.p] using hvel

end GKEK.Internal.Regularity

end
