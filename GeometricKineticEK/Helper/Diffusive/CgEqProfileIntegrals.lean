/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.Defs

/-! # The longitudinal profile integral -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory

/-- Equation (cg:eq:profile-integrals). The profile mass is its Lebesgue integral on the fixed
bridge interval, and the integrand is integrable there. -/
theorem profileIntegrals (g : ℝ → ℝ) (r₀ ε : ℝ) (hε : 0 < ε) (_hr₀ : 0 < r₀)
    (hgconv : ConvexOn ℝ Set.univ g) (hgnonneg : ∀ x, 0 ≤ g x) (_hgzero : g 0 = 0)
    (hbounded : Bornology.IsBounded {x : ℝ | g x < r₀}) (I : Set ℝ)
    (hI : I = {x | g x < r₀}) :
    GKEK.Internal.Diffusive.profileIntegral g I ε =
        ∫ x in I, Real.exp (-g x / ε) ∧
      IntegrableOn (fun x => Real.exp (-g x / ε)) I := by
  constructor
  · rfl
  · have hIbounded : Bornology.IsBounded I := by
      rw [hI]
      exact hbounded
    have hgcont : Continuous g :=
      continuousOn_univ.mp (hgconv.continuousOn isOpen_univ)
    have hcont : Continuous (fun x : ℝ => Real.exp (-g x / ε)) := by
      fun_prop
    have hmeas : AEStronglyMeasurable (fun x : ℝ => Real.exp (-g x / ε))
        (volume.restrict I) := hcont.aestronglyMeasurable
    have hbound : ∀ᵐ x ∂(volume.restrict I),
        ‖Real.exp (-g x / ε)‖ ≤ 1 := by
      filter_upwards with x
      have harg : -g x / ε ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hgnonneg x)) hε.le
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using
        (Real.exp_le_one_iff.mpr harg)
    exact IntegrableOn.of_bound hIbounded.measure_lt_top hmeas 1 hbound

end GKEK.Internal.Diffusive
