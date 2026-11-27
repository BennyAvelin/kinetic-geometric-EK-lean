/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqLocalMomentVelocity.WeightedProductMomentL2

/-!
# Integrability of the centered fluctuation

The weighted position moment and the original function are both square integrable on the product.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate. -/
theorem bc_moment_centered_memLp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure ν]
    (u : α × β → ℝ) (hu : MemLp u 2 (μ.prod ν)) (ζ : β → ℝ) (hζ : MemLp ζ 2 ν) :
    MemLp (fun y => u y - ∫ p, u (y.1, p) * ζ p ∂ν) 2 (μ.prod ν) := by
  have hmoment : MemLp (fun q => ∫ p, u (q, p) * ζ p ∂ν) 2 μ :=
    memLp_integral_mul_prod_right hu hζ
  have hmomentProd : MemLp (fun y : α × β => ∫ p, u (y.1, p) * ζ p ∂ν) 2 (μ.prod ν) :=
    hmoment.comp_fst ν
  exact hu.sub hmomentProd

end GKEK.Internal.Wells
