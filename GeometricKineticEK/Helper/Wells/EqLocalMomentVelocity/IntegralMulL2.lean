/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# L² estimate for a momentum bump

An integral pairing is bounded by the L² norms of its two factors.
-/

@[expose] public noncomputable section

open Filter MeasureTheory ENNReal

namespace GKEK.Internal.Wells

local instance instWellsIntegralMulL2HolderTriple :
    HolderTriple (2 : ℝ≥0∞) 2 1 := ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

/-- A step in the proof of equation (eq:local-moment-velocity). -/
theorem eNorm_integral_mul_le_eLpNorm_two {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {f ζ : β → ℝ} (hf : MemLp f 2 ν) (hζ : MemLp ζ 2 ν) :
    ‖∫ p, f p * ζ p ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm ζ 2 ν := by
  have hmul : MemLp (fun p => f p * ζ p) 1 ν := hf.mul hζ
  have hmul_integrable : Integrable (fun p => f p * ζ p) ν :=
    memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ p, f p * ζ p ∂ν‖ₑ ≤ ∫⁻ p, ‖f p * ζ p‖ₑ ∂ν :=
      eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun p => f p * ζ p) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmul_integrable.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f 2 ν * eLpNorm ζ 2 ν := by
      exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hζ.aestronglyMeasurable
        (Eventually.of_forall fun _ => by simp)
    _ = eLpNorm f 2 ν * eLpNorm ζ 2 ν := by simp

end GKEK.Internal.Wells
