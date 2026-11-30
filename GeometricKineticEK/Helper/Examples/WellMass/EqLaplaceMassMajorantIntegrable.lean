/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! # Gaussian majorant integrability for the local Laplace asymptotic -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Examples.WellMass

/-- The majorant integrable step in the proof of equation (eq:laplace-mass) (manuscript theorem
proof): for `c > 0`, the Gaussian majorant is Lebesgue integrable on `GKEK.Pos d`, including
dimension zero. -/
theorem eqLaplaceMassMajorantIntegrable {d : ℕ} (c : ℝ) (hc : 0 < c) :
    Integrable (fun y : GKEK.Pos d => Real.exp (-c * ‖y‖ ^ 2)) volume := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hc]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hc) _).ne'

end GKEK.Internal.Examples.WellMass
