/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Base-variable multiplier for thermal rescaling
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Wells

/-- **A step in the proof of equation (eq:thermal-rescaled)**. If all smooth compactly supported
multipliers in the base variable annihilate an integrable product function, then every integrable
base-variable multiplier does as well. -/
theorem integral_prod_mul_base_eq_zero {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace F] {μ : Measure E} [SFinite μ] {ν : Measure F} [SFinite ν]
    (f : E × F → ℝ) (hf : Integrable f (μ.prod ν)) (a : E → ℝ)
    (ha : Integrable (fun z => a z.1 * f z) (μ.prod ν))
    (hzero : ∀ b : E → ℝ, ContDiff ℝ ∞ b → HasCompactSupport b →
      (∫ z, b z.1 * f z ∂(μ.prod ν)) = 0) :
    (∫ z, a z.1 * f z ∂(μ.prod ν)) = 0 := by
  let m : E → ℝ := fun x => ∫ y, f (x, y) ∂ν
  have hm : Integrable m μ := hf.integral_prod_left
  have hmzero : ∀ᵐ x ∂μ, m x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hm.locallyIntegrable
    intro b hb hbc
    obtain ⟨C, hC⟩ := hb.continuous.bounded_above_of_compact_support hbc
    have hbound : ∀ x, ‖b x‖ ≤ max C 0 := fun x => (hC x).trans (le_max_left _ _)
    have hbf : Integrable (fun z : E × F => b z.1 * f z) (μ.prod ν) := by
      exact hf.bdd_mul
        ((hb.continuous.measurable.comp measurable_fst).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => hbound z.1)
    calc
      (∫ x, b x * m x ∂μ) =
          ∫ x, ∫ y, b x * f (x, y) ∂ν ∂μ := by
            congr 1
            funext x
            simp [m, integral_const_mul]
      _ = ∫ z, b z.1 * f z ∂(μ.prod ν) := (integral_prod _ hbf).symm
      _ = 0 := hzero b hb hbc
  calc
    (∫ z, a z.1 * f z ∂(μ.prod ν)) =
        ∫ x, ∫ y, a x * f (x, y) ∂ν ∂μ := integral_prod _ ha
    _ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hmzero] with x hx
      calc
        (∫ y, a x * f (x, y) ∂ν) = a x * m x := by
          simp [m, integral_const_mul]
        _ = 0 := by simp [hx]

end GKEK.Internal.Wells
