/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Mass and positivity of the stationary phase mollifier
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution), : every
positive rescaling of the phase mollifier remains nonnegative and has unit mass. -/
theorem stationary_phase_mollifier_mass {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    (∀ x, 0 ≤ phaseMollifier φ δ x) ∧
      (∫ x, phaseMollifier φ δ x ∂volume) = 1 := by
  let a : ℝ := δ.1⁻¹
  have ha : 0 < a := by simp [a, δ.2]
  have hnonneg : ∀ x, 0 ≤ phaseMollifier φ δ x := by
    intro x
    simp only [phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _)
      (hφ.2.1 ((δ.1⁻¹) • x))
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  have hmass : ∫ x, phaseMollifier φ δ x ∂volume = 1 := by
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) φ a
    have hpow : 0 < a ^ (2 * d) := pow_pos ha _
    rw [show (∫ x, phaseMollifier φ δ x ∂volume) =
        a ^ (2 * d) * ∫ x, φ (a • x) ∂volume by
          simp [phaseMollifier, a, ← integral_const_mul]]
    rw [hscale, hfinrank, hφ.2.2.2.2]
    simp only [smul_eq_mul]
    rw [abs_of_pos (inv_pos.mpr hpow)]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
  exact ⟨hnonneg, hmass⟩

end GKEK.Internal.Cauchy
