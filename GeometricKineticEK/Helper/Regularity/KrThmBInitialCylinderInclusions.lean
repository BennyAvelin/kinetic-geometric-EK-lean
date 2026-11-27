/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders

/-!
# Initial cylinder inclusions for the Hölder estimate
-/

@[expose] public section

namespace GKEK.Internal.Regularity

/-- The initial cylinder inclusions step in the proof of the Hölder regularity of kinetic weak
solutions: the initial backward cylinders centered in `Q₁` lie in the indicated cylinders centered
at the origin. -/
theorem initialCylinderInclusions {d : ℕ} (z₀ : ℝ × GKEK.Phase d)
    (hz₀ : z₀ ∈ GKEK.kineticCylinder (d := d) 1 (by norm_num)
      (0, GKEK.Phase.mk 0 0)) :
    GKEK.kineticCylinder (d := d) 1 (by norm_num) z₀ ⊆
        GKEK.kineticCylinder (d := d) 2 (by norm_num)
          (0, GKEK.Phase.mk 0 0) ∧
      GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num) z₀ ⊆
        GKEK.kineticCylinder (d := d) (3 / 2) (by norm_num)
          (0, GKEK.Phase.mk 0 0) := by
  constructor
  · intro z hz
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, GKEK.Phase.mk,
      WithLp.ofLp_toLp, sub_zero, zero_sub, smul_zero, one_pow] at hz₀ hz ⊢
    rcases hz₀ with ⟨ht₀, ht₀top, hq₀, hp₀⟩
    rcases hz with ⟨ht, htop, hq, hp⟩
    norm_num at *
    have hdt : |z.1 - z₀.1| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    have hshear : ‖(z.1 - z₀.1) • WithLp.snd z₀.2‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |z.1 - z₀.1| * ‖WithLp.snd z₀.2‖ ≤ 1 * ‖WithLp.snd z₀.2‖ :=
          mul_le_mul_of_nonneg_right hdt (norm_nonneg _)
        _ ≤ 1 := by nlinarith [norm_nonneg (WithLp.snd z₀.2)]
    have hqout : ‖WithLp.fst z.2‖ < 3 := by
      calc
        ‖WithLp.fst z.2‖ = ‖(WithLp.fst z.2 - WithLp.fst z₀.2 -
            (z.1 - z₀.1) • WithLp.snd z₀.2) +
            (WithLp.fst z₀.2 + (z.1 - z₀.1) • WithLp.snd z₀.2)‖ := by
              congr 1
              abel
        _ ≤ ‖WithLp.fst z.2 - WithLp.fst z₀.2 -
            (z.1 - z₀.1) • WithLp.snd z₀.2‖ +
            ‖WithLp.fst z₀.2 + (z.1 - z₀.1) • WithLp.snd z₀.2‖ := norm_add_le _ _
        _ ≤ ‖WithLp.fst z.2 - WithLp.fst z₀.2 -
            (z.1 - z₀.1) • WithLp.snd z₀.2‖ +
            (‖WithLp.fst z₀.2‖ + ‖(z.1 - z₀.1) • WithLp.snd z₀.2‖) := by
              gcongr
              exact norm_add_le _ _
        _ < 3 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · calc
        ‖WithLp.snd z.2‖ = ‖(WithLp.snd z.2 - WithLp.snd z₀.2) +
            WithLp.snd z₀.2‖ := by
              congr 1
              abel
        _ ≤ ‖WithLp.snd z.2 - WithLp.snd z₀.2‖ +
            ‖WithLp.snd z₀.2‖ := norm_add_le _ _
        _ < 2 := by linarith
  · intro z hz
    simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.Phase.q,
      GKEK.Phase.p, WithLp.ofLp_fst, WithLp.ofLp_snd, GKEK.Phase.mk,
      WithLp.ofLp_toLp, sub_zero, zero_sub, smul_zero, one_pow] at hz₀ hz ⊢
    rcases hz₀ with ⟨ht₀, ht₀top, hq₀, hp₀⟩
    rcases hz with ⟨ht, htop, hq, hp⟩
    norm_num at *
    have hdt : |z.1 - z₀.1| ≤ 1 / 4 := by
      apply abs_le.mpr
      constructor <;> norm_num at * <;> linarith
    have hshear : ‖(z.1 - z₀.1) • WithLp.snd z₀.2‖ ≤ 1 / 4 := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |z.1 - z₀.1| * ‖WithLp.snd z₀.2‖ ≤ (1 / 4) * ‖WithLp.snd z₀.2‖ :=
          mul_le_mul_of_nonneg_right hdt (norm_nonneg _)
        _ ≤ 1 / 4 := by nlinarith [norm_nonneg (WithLp.snd z₀.2)]
    have hqout : ‖WithLp.fst z.2‖ < 11 / 8 := by
      calc
        ‖WithLp.fst z.2‖ = ‖(WithLp.fst z.2 - WithLp.fst z₀.2 -
            (z.1 - z₀.1) • WithLp.snd z₀.2) +
            (WithLp.fst z₀.2 + (z.1 - z₀.1) • WithLp.snd z₀.2)‖ := by
              congr 1
              abel
        _ ≤ ‖WithLp.fst z.2 - WithLp.fst z₀.2 -
            (z.1 - z₀.1) • WithLp.snd z₀.2‖ +
            ‖WithLp.fst z₀.2 + (z.1 - z₀.1) • WithLp.snd z₀.2‖ := norm_add_le _ _
        _ ≤ ‖WithLp.fst z.2 - WithLp.fst z₀.2 -
            (z.1 - z₀.1) • WithLp.snd z₀.2‖ +
            (‖WithLp.fst z₀.2‖ + ‖(z.1 - z₀.1) • WithLp.snd z₀.2‖) := by
              gcongr
              exact norm_add_le _ _
        _ < 11 / 8 := by linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · calc
        ‖WithLp.snd z.2‖ = ‖(WithLp.snd z.2 - WithLp.snd z₀.2) +
            WithLp.snd z₀.2‖ := by
              congr 1
              abel
        _ ≤ ‖WithLp.snd z.2 - WithLp.snd z₀.2‖ +
            ‖WithLp.snd z₀.2‖ := norm_add_le _ _
        _ < 3 / 2 := by linarith

end GKEK.Internal.Regularity
