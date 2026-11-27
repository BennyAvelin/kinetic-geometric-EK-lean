/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Existence of a phase mollifier
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem localPairing_phaseFinrank (d : ℕ) :
    Module.finrank ℝ (Phase d) = 2 * d := by
  calc
    Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
    _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
    _ = 2 * d := by simp [Pos, two_mul]

/-- A step in the proof of equation (ca:eq:local-pairing): a smooth, symmetric, nonnegative,
unit-mass phase mollifier supported in the unit ball exists in every dimension. -/
theorem localPairing_existsPhaseMollifier (d : ℕ) :
    ∃ φ : Phase d → ℝ, IsPhaseMollifier φ := by
  let β : ContDiffBump (0 : Phase d) := ⟨(1 / 2 : ℝ), 1, by norm_num, by norm_num⟩
  let φ : Phase d → ℝ := β.normed volume
  refine ⟨φ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [φ] using β.contDiff_normed,
      by simpa [φ] using β.hasCompactSupport_normed⟩
  · intro x
    simpa [φ] using β.nonneg_normed (μ := volume) x
  · intro x
    simpa [φ] using β.normed_neg (μ := volume) x
  · simpa [φ, β] using (β.tsupport_normed_eq (μ := volume)).subset
  · simpa [φ] using β.integral_normed (μ := volume)

end GKEK.Internal.Cauchy

end
