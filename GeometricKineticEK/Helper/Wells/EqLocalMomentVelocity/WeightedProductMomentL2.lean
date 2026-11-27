/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity.IntegralMulL2
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# L² bound for a weighted product moment

Integrating a product-measurable L² function against a fixed L² weight gives an L² function
of the remaining variable.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- A step in the proof of equation (eq:local-moment-velocity). -/
theorem memLp_integral_mul_prod_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {f : α × β → ℝ} {ζ : β → ℝ}
    (hf : MemLp f 2 (μ.prod ν)) (hζ : MemLp ζ 2 ν) :
    MemLp (fun q => ∫ p, f (q, p) * ζ p ∂ν) 2 μ := by
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun p => f (q, p)) 2 ν
  let moment : α → ℝ := fun q => ∫ p, f (q, p) * ζ p ∂ν
  have hprod : AEStronglyMeasurable (fun z : α × β => f z * ζ z.2) (μ.prod ν) :=
    hf.aestronglyMeasurable.mul hζ.aestronglyMeasurable.comp_snd
  have hmoment : AEStronglyMeasurable moment μ := by
    exact hprod.integral_prod_right'
  have hsectionNorm : AEStronglyMeasurable sectionNorm μ := by
    exact hf.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm 2 μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun p => f (q, p)) 2 ν) 2 μ < ∞
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hf.aestronglyMeasurable]
    exact hf
  have hmajorantLp : MemLp (fun q => sectionNorm q * eLpNorm ζ 2 ν) 2 μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * eLpNorm ζ 2 ν) =
        fun q => eLpNorm ζ 2 ν * sectionNorm q := by
      funext q
      exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal hsectionNorm]
    exact ENNReal.mul_lt_top hζ.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun p => f (q, p)) 2 ν :=
    hf.ae_memLp_prod_right
  have hbound : ∀ᵐ q ∂μ,
      ‖moment q‖ₑ ≤ sectionNorm q * eLpNorm ζ 2 ν := by
    filter_upwards [hsection] with q hq
    exact eNorm_integral_mul_le_eLpNorm_two hq hζ
  exact hmajorantLp.of_le_eNorm hmoment hbound

end GKEK.Internal.Wells
