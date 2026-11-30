/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.powerKappa
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Helper.Examples.Std.StdGammaPowerIntegral

/-! # Product formula for the anisotropic power integral -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Examples.WellMass

/-- The kappa product step in the proof of Corollary (cor:ek-power): the anisotropic power integral
factors into its one-dimensional coordinate integrals. -/
theorem corEkPowerKappaProduct {d : ℕ} (c β : Fin d → ℝ)
    (hc : ∀ j, 0 < c j) (hβ : ∀ j, 1 ≤ β j) :
    (∫ z : GKEK.Pos d,
      Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j))) =
        (∏ j, ∫ t : ℝ, Real.exp (-(c j * |t| ^ β j))) ∧
      (∏ j, ∫ t : ℝ, Real.exp (-(c j * |t| ^ β j))) = GKEK.powerKappa c β := by
  have hfactor (z : GKEK.Pos d) :
      Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j)) =
        ∏ j, Real.exp (-(c j * |WithLp.ofLp z j| ^ β j)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib]
  have hproduct :
      (∫ z : GKEK.Pos d,
        Real.exp (-(∑ j, c j * |WithLp.ofLp z j| ^ β j))) =
          ∏ j, ∫ t : ℝ, Real.exp (-(c j * |t| ^ β j)) := by
    calc
      _ = ∫ z : GKEK.Pos d,
          ∏ j, Real.exp (-(c j * |WithLp.ofLp z j| ^ β j)) := by
        apply integral_congr_ae
        filter_upwards [] with z
        exact hfactor z
      _ = ∫ x : Fin d → ℝ, ∏ j, Real.exp (-(c j * |x j| ^ β j)) := by
        rw [← (PiLp.volume_preserving_toLp (Fin d)).integral_comp
          (MeasurableEquiv.toLp 2 _).measurableEmbedding]
      _ = ∏ j, ∫ t : ℝ, Real.exp (-(c j * |t| ^ β j)) := by
        simpa only using (integral_fin_nat_prod_volume_eq_prod
          (f := fun j : Fin d => fun t : ℝ => Real.exp (-(c j * |t| ^ β j))))
  refine ⟨hproduct, ?_⟩
  unfold GKEK.powerKappa
  apply Finset.prod_congr rfl
  intro j hj
  have hβpos : 0 < β j := lt_of_lt_of_le zero_lt_one (hβ j)
  have hvalue := (GKEK.Internal.Examples.Std.gammaPowerIntegral (hc j) hβpos).2.2.1
  have hexp : (-1 : ℝ) / β j = -((β j)⁻¹) := by ring
  rw [hexp] at hvalue
  calc
    (∫ t : ℝ, Real.exp (-(c j * |t| ^ β j))) =
        ∫ t : ℝ, Real.exp (-c j * |t| ^ β j) := by
      apply integral_congr_ae
      filter_upwards [] with t
      congr 1
      ring
    _ = 2 * c j ^ (-(β j)⁻¹) * Real.Gamma (1 + (β j)⁻¹) := by
      simpa only [← Real.rpow_eq_pow, one_div] using hvalue
    _ = 2 * Real.Gamma (1 + (β j)⁻¹) * c j ^ (-(β j)⁻¹) := by ring

end GKEK.Internal.Examples.WellMass

end
