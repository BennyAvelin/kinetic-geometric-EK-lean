/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # Dilation of the rescaled Poincaré windows -/

@[expose] public section

namespace GKEK.Internal.Regularity

private def ivlDWPullback {d : ℕ} (r : ℝ) (hr : 0 < r) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
  GKEK.kolmogorovMul (0, GKEK.Phase.mk 0 0) (GKEK.kineticDilation r hr z)

private theorem ivlDWPullback_eq_dilation {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z : ℝ × GKEK.Phase d) :
    ivlDWPullback r hr z = GKEK.kineticDilation r hr z := by
  simp [ivlDWPullback, GKEK.kolmogorovMul, GKEK.kineticDilation,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]

private theorem ivlDWPreimageCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (s : ℝ) (hs : 0 < s) (a : ℝ) :
    ivlDWPullback r hr ⁻¹'
        GKEK.kineticCylinder (d := d) (s * r) (mul_pos hs hr)
          (a * r ^ 2, GKEK.Phase.mk 0 0) =
      GKEK.kineticCylinder (d := d) s hs (a, GKEK.Phase.mk 0 0) := by
  ext z
  rw [Set.mem_preimage]
  rw [ivlDWPullback_eq_dilation]
  simp only [GKEK.kineticCylinder, Set.mem_ofPred_eq, GKEK.kineticDilation,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_toLp]
  simp only [WithLp.ofLp_fst, sub_zero, smul_zero, WithLp.ofLp_snd] at *
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hs2 : (s * r) ^ 2 = s ^ 2 * r ^ 2 := by ring
  have hs3 : (s * r) ^ 3 = r ^ 3 * s ^ 3 := by ring
  have hsr : s * r = r * s := mul_comm _ _
  constructor
  · rintro ⟨ht, ht0, hq, hp⟩
    have hq' : r ^ 3 * ‖z.2.ofLp.1‖ < (s * r) ^ 3 := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hq
    have hp' : r * ‖z.2.ofLp.2‖ < s * r := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hs2]
    · nlinarith [hs2]
    · rw [hs3] at hq'
      exact lt_of_mul_lt_mul_left hq' (le_of_lt hr3)
    · rw [hsr] at hp'
      exact lt_of_mul_lt_mul_left hp' (le_of_lt hr)
  · rintro ⟨ht, ht0, hq, hp⟩
    have hq' : r ^ 3 * ‖z.2.ofLp.1‖ < r ^ 3 * s ^ 3 :=
      mul_lt_mul_of_pos_left hq hr3
    have hp' : r * ‖z.2.ofLp.2‖ < r * s :=
      mul_lt_mul_of_pos_left hp hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hs2]
    · nlinarith [hs2]
    · calc
        ‖r ^ 3 • z.2.ofLp.1‖ = r ^ 3 * ‖z.2.ofLp.1‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ < r ^ 3 * s ^ 3 := hq'
        _ = (s * r) ^ 3 := hs3.symm
    · calc
        ‖r • z.2.ofLp.2‖ = r * ‖z.2.ofLp.2‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ < r * s := hp'
        _ = s * r := mul_comm _ _

private theorem ivlDWPreimageOpenCylinder {d : ℕ} (r : ℝ) (hr : 0 < r)
    (s : ℝ) (hs : 0 < s) :
    ivlDWPullback r hr ⁻¹'
        GKEK.kineticOpenCylinder (d := d) (s * r) (mul_pos hs hr)
          (0, GKEK.Phase.mk 0 0) =
      GKEK.kineticOpenCylinder (d := d) s hs (0, GKEK.Phase.mk 0 0) := by
  ext z
  rw [Set.mem_preimage]
  rw [ivlDWPullback_eq_dilation]
  simp only [GKEK.kineticOpenCylinder, Set.mem_ofPred_eq, GKEK.kineticDilation,
    GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  simp only [WithLp.ofLp_fst, sub_zero, smul_zero, WithLp.ofLp_snd] at *
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hr3 : 0 < r ^ 3 := pow_pos hr 3
  have hs2 : (s * r) ^ 2 = s ^ 2 * r ^ 2 := by ring
  have hs3 : (s * r) ^ 3 = r ^ 3 * s ^ 3 := by ring
  have hsr : s * r = r * s := mul_comm _ _
  constructor
  · rintro ⟨ht, ht0, hq, hp⟩
    have hq' : r ^ 3 * ‖z.2.ofLp.1‖ < (s * r) ^ 3 := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hq
    have hp' : r * ‖z.2.ofLp.2‖ < s * r := by
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] using hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hs2]
    · nlinarith [hs2]
    · rw [hs3] at hq'
      exact lt_of_mul_lt_mul_left hq' (le_of_lt hr3)
    · rw [hsr] at hp'
      exact lt_of_mul_lt_mul_left hp' (le_of_lt hr)
  · rintro ⟨ht, ht0, hq, hp⟩
    have hq' : r ^ 3 * ‖z.2.ofLp.1‖ < r ^ 3 * s ^ 3 :=
      mul_lt_mul_of_pos_left hq hr3
    have hp' : r * ‖z.2.ofLp.2‖ < r * s :=
      mul_lt_mul_of_pos_left hp hr
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith [hs2]
    · nlinarith [hs2]
    · calc
        ‖r ^ 3 • z.2.ofLp.1‖ = r ^ 3 * ‖z.2.ofLp.1‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ < r ^ 3 * s ^ 3 := hq'
        _ = (s * r) ^ 3 := hs3.symm
    · calc
        ‖r • z.2.ofLp.2‖ = r * ‖z.2.ofLp.2‖ := by
          simp [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
        _ < r * s := hp'
        _ = s * r := mul_comm _ _

/-- The rescaled poincare step in the proof of the kinetic intermediate value lemma, following the
rescaling step: the dilation pulls the large, present, and past windows back to their unit windows,
and both physical windows lie in the large cylinder. -/
theorem ivlDilationWindows {d : ℕ} (r : ℝ) (hr : 0 < r) :
    let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
    let Q₅r := GKEK.kineticCylinder (5 * r) (by positivity) z₀
    let U₅r := GKEK.kineticOpenCylinder (5 * r) (by positivity) z₀
    let Qr := GKEK.kineticCylinder r hr z₀
    let Qpast := GKEK.kineticCylinder r hr
      (-2 * r ^ 2, GKEK.Phase.mk 0 0)
    Φ ⁻¹' Q₅r = GKEK.kineticCylinder 5 (by norm_num) z₀ ∧
      Φ ⁻¹' U₅r = GKEK.kineticOpenCylinder 5 (by norm_num) z₀ ∧
      Φ ⁻¹' Qr = GKEK.kineticCylinder 1 (by norm_num) z₀ ∧
      Φ ⁻¹' Qpast = GKEK.kineticCylinder 1 (by norm_num)
        (-2, GKEK.Phase.mk 0 0) ∧
      Qr ⊆ Q₅r ∧ Qpast ⊆ Q₅r := by
  dsimp only
  let zero : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0)
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
    ivlDWPullback r hr
  let Q₅r := GKEK.kineticCylinder (5 * r) (by positivity) zero
  let U₅r := GKEK.kineticOpenCylinder (5 * r) (by positivity) zero
  let Qr := GKEK.kineticCylinder r hr zero
  let Qpast : Set (ℝ × GKEK.Phase d) := GKEK.kineticCylinder (d := d) r hr
    (-2 * r ^ 2, GKEK.Phase.mk 0 0)
  change Φ ⁻¹' Q₅r = GKEK.kineticCylinder 5 (by norm_num) zero ∧
    Φ ⁻¹' U₅r = GKEK.kineticOpenCylinder 5 (by norm_num) zero ∧
    Φ ⁻¹' Qr = GKEK.kineticCylinder 1 (by norm_num) zero ∧
    Φ ⁻¹' Qpast = GKEK.kineticCylinder 1 (by norm_num)
      (-2, GKEK.Phase.mk 0 0) ∧ Qr ⊆ Q₅r ∧ Qpast ⊆ Q₅r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Φ, Q₅r, zero, ivlDWPullback] using
      (ivlDWPreimageCylinder (d := d) r hr 5 (by norm_num) 0)
  · simpa [Φ, U₅r, zero, ivlDWPullback] using
      (ivlDWPreimageOpenCylinder (d := d) r hr 5 (by norm_num))
  · simpa [Φ, Qr, zero, ivlDWPullback] using
      (ivlDWPreimageCylinder (d := d) r hr 1 (by norm_num) 0)
  · simpa [Φ, Qpast, zero, ivlDWPullback] using
      (ivlDWPreimageCylinder (d := d) r hr 1 (by norm_num) (-2))
  · intro z hz
    have hz' : -r ^ 2 < z.1 ∧ z.1 ≤ 0 ∧
        ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
      simpa [Qr, zero, GKEK.kineticCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hz
    rcases hz' with ⟨ht, ht0, hq, hp⟩
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    have hr3 : 0 < r ^ 3 := pow_pos hr 3
    have hq5 : r ^ 3 < (5 * r) ^ 3 := by nlinarith [hr3]
    have hp5 : r < 5 * r := by nlinarith
    simp only [Q₅r, zero, GKEK.kineticCylinder, Set.mem_ofPred_eq,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, zero_sub, sub_zero,
      smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        -((5 * r) ^ 2) < -r ^ 2 := by nlinarith [hr2]
        _ < z.1 := ht
    · exact ht0
    · exact lt_trans hq hq5
    · exact lt_trans hp hp5
  · intro z hz
    have hz' : -2 * r ^ 2 - r ^ 2 < z.1 ∧ z.1 ≤ -2 * r ^ 2 ∧
        ‖z.2.q‖ < r ^ 3 ∧ ‖z.2.p‖ < r := by
      simpa [Qpast, GKEK.kineticCylinder, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p] using hz
    rcases hz' with ⟨ht, ht0, hq, hp⟩
    have ht' : -3 * r ^ 2 < z.1 := by nlinarith [ht]
    have hr2 : 0 < r ^ 2 := pow_pos hr 2
    have hr3 : 0 < r ^ 3 := pow_pos hr 3
    have hq5 : r ^ 3 < (5 * r) ^ 3 := by nlinarith [hr3]
    have hp5 : r < 5 * r := by nlinarith
    simp only [Q₅r, zero, GKEK.kineticCylinder, Set.mem_ofPred_eq,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, zero_sub, sub_zero,
      smul_zero]
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc
        -((5 * r) ^ 2) < -3 * r ^ 2 := by nlinarith [hr2]
        _ < z.1 := ht'
    · calc
        z.1 ≤ -2 * r ^ 2 := ht0
        _ ≤ 0 := by nlinarith [sq_nonneg r]
    · exact lt_trans hq hq5
    · exact lt_trans hp hp5

end GKEK.Internal.Regularity

end
