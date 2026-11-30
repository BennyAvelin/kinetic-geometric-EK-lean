/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.QuadMin

/-!
# Local coercive lower bound at a quadratic minimum
-/

@[expose] public noncomputable section

open scoped Matrix

namespace GKEK.Internal.Examples.WellMass

private def quadMinQuadraticForm {d : ℕ} (Qa : Matrix (Fin d) (Fin d) ℝ)
    (z : GKEK.Pos d) : ℝ :=
  WithLp.ofLp z ⬝ᵥ Qa *ᵥ WithLp.ofLp z

private def quadMinRemainder {d : ℕ} (U : GKEK.Pos d → ℝ) (qa : GKEK.Pos d)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (z : GKEK.Pos d) : ℝ :=
  U (qa + z) - U qa - (1 / 2) * quadMinQuadraticForm Qa z

private theorem quadMinQuadraticForm_smul {d : ℕ} (Qa : Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ) (z : GKEK.Pos d) :
    quadMinQuadraticForm Qa (a • z) = a ^ 2 * quadMinQuadraticForm Qa z := by
  simp [quadMinQuadraticForm, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
  ring

private theorem quadMinQuadraticForm_lower_bound {d : ℕ}
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : Qa.PosDef) :
    ∃ m : ℝ, 0 < m ∧ ∀ z : GKEK.Pos d,
      m * ‖z‖ ^ 2 ≤ quadMinQuadraticForm Qa z := by
  let q := quadMinQuadraticForm Qa
  have hcont : Continuous fun z : GKEK.Pos d => q z := by
    dsimp [q, quadMinQuadraticForm]
    fun_prop
  obtain ⟨m, hm, hmin⟩ :=
    (isCompact_sphere (0 : GKEK.Pos d) 1).exists_forall_le' hcont.continuousOn
      (fun z hz => by
        have hzNorm : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
        have hzNe : z ≠ 0 := by
          intro heq
          subst z
          simp at hzNorm
        have hvecNe : WithLp.ofLp z ≠ 0 := by
          intro heq
          exact hzNe (WithLp.ofLp_injective 2 heq)
        change 0 < WithLp.ofLp z ⬝ᵥ Qa *ᵥ WithLp.ofLp z
        exact hQa.dotProduct_mulVec_pos hvecNe)
  refine ⟨m, hm, ?_⟩
  intro z
  by_cases hz : z = 0
  · simp [hz, quadMinQuadraticForm]
  · let u : GKEK.Pos d := ‖z‖⁻¹ • z
    have huNorm : ‖u‖ = 1 := by
      change ‖‖z‖⁻¹ • z‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_nonneg (norm_nonneg z)]
      exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
    have huSphere : u ∈ Metric.sphere (0 : GKEK.Pos d) 1 := by
      simp [huNorm]
    have hmu := hmin u huSphere
    have hzEq : z = ‖z‖ • u := by
      simp [u, hz]
    calc
      m * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 * q u := by
        have hmul := mul_le_mul_of_nonneg_left hmu (sq_nonneg ‖z‖)
        nlinarith only [hmul]
      _ = q z := by
        calc
          ‖z‖ ^ 2 * q u = q (‖z‖ • u) := by
            dsimp [q]
            rw [← quadMinQuadraticForm_smul Qa ‖z‖ u]
          _ = q z := congrArg q hzEq.symm

/-- The quadratic lower bound step in the proof of equation (eq:laplace-mass). -/
theorem eqLaplaceMassQuadraticLowerBound {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa : GKEK.Pos d) (Qa : Matrix (Fin d) (Fin d) ℝ)
    (hQa : GKEK.QuadMin U qa Qa) :
    ∃ c ρ : ℝ, 0 < c ∧ 0 < ρ ∧
      ∀ z : GKEK.Pos d, ‖z‖ < ρ → c * ‖z‖ ^ 2 ≤ U (qa + z) - U qa := by
  obtain ⟨m, hm, hq⟩ := quadMinQuadraticForm_lower_bound Qa hQa.1
  have hsmall := hQa.2.def (by positivity : 0 < m / 4)
  obtain ⟨ρ, hρ, hrem⟩ := Metric.eventually_nhds_iff.mp hsmall
  refine ⟨m / 4, ρ, by positivity, hρ, ?_⟩
  intro z hz
  have hqz := hq z
  have hrz : ‖quadMinRemainder U qa Qa z‖ ≤ (m / 4) * ‖z‖ ^ 2 := by
    simpa [quadMinRemainder, quadMinQuadraticForm, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (‖z‖))] using
      (hrem (y := z) (by simpa [dist_eq_norm] using hz))
  have hrzLower : -(m / 4) * ‖z‖ ^ 2 ≤ quadMinRemainder U qa Qa z := by
    have habs : |quadMinRemainder U qa Qa z| ≤ (m / 4) * ‖z‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using hrz
    nlinarith only [(abs_le.mp habs).1]
  have hhalf : (m / 2) * ‖z‖ ^ 2 ≤ (1 / 2) * quadMinQuadraticForm Qa z := by
    calc
      (m / 2) * ‖z‖ ^ 2 = (1 / 2) * (m * ‖z‖ ^ 2) := by ring
      _ ≤ (1 / 2) * quadMinQuadraticForm Qa z :=
        mul_le_mul_of_nonneg_left hqz (by norm_num)
  have hdecomp : U (qa + z) - U qa =
      (1 / 2) * quadMinQuadraticForm Qa z + quadMinRemainder U qa Qa z := by
    dsimp [quadMinRemainder]
    ring
  linarith only [hhalf, hrzLower, hdecomp]

end GKEK.Internal.Examples.WellMass

end
