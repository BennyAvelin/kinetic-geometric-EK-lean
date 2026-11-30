/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.MeasureTheory.Group.Measure

/-! # Whole-line Gamma power integral -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Examples.Std

/-- Mathlib's Gamma integral gives the whole-line
integral and integrability of `exp (-c * |t|^β)`, including positivity. -/
theorem gammaPowerIntegral {c β : ℝ} (hc : 0 < c) (hβ : 0 < β) :
    (∀ t : ℝ, 0 < Real.exp (-c * Real.rpow |t| β)) ∧
    Integrable (fun t : ℝ => Real.exp (-c * Real.rpow |t| β)) volume ∧
    (∫ t : ℝ, Real.exp (-c * Real.rpow |t| β)) =
      2 * Real.rpow c (-1 / β) * Real.Gamma (1 + 1 / β) ∧
    0 < 2 * Real.rpow c (-1 / β) * Real.Gamma (1 + 1 / β) := by
  let f : ℝ → ℝ := fun t => Real.exp (-c * |t| ^ β)
  let g : ℝ → ℝ := fun t => Real.exp (-c * t ^ β)
  have hg : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hβ hc
    refine h.congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [g, Real.rpow_zero]
  have hfIoi : IntegrableOn f (Ioi 0) := by
    refine hg.congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [f, g, abs_of_nonneg (le_of_lt hx)]
  have hfIci : IntegrableOn f (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hfIoi
  have hfIic : IntegrableOn f (Iic 0) := by
    have hneg :=
      (MeasurePreserving.integrableOn_comp_preimage
        (Measure.measurePreserving_neg (volume : Measure ℝ))
        (Homeomorph.neg ℝ).measurableEmbedding (f := f) (s := Ici (0 : ℝ))).2 hfIci
    simpa only [Function.comp_def, f, abs_neg, neg_preimage, neg_Ici, neg_zero] using hneg
  have hf : Integrable f volume := by
    rw [← integrableOn_univ]
    rw [← Iic_union_Ici (a := (0 : ℝ)), integrableOn_union]
    exact ⟨hfIic, hfIci⟩
  have hval : (∫ t : ℝ, f t) = 2 * Real.rpow c (-1 / β) * Real.Gamma (1 + 1 / β) := by
    rw [show (∫ t : ℝ, f t) = 2 * ∫ x in Ioi (0 : ℝ), g x by
      simpa only [f, g] using (integral_comp_abs (f := g))]
    simp only [g]
    rw [integral_exp_neg_mul_rpow hβ hc]
    rw [add_comm (1 / β) 1]
    change 2 * (Real.rpow c (-1 / β) * Real.Gamma (1 + 1 / β)) = _
    ring
  refine ⟨?_, hf, hval, ?_⟩
  · intro t
    exact Real.exp_pos _
  · have hpow : 0 < Real.rpow c (-1 / β) := Real.rpow_pos_of_pos hc _
    have hgamma : 0 < Real.Gamma (1 + 1 / β) :=
      Real.Gamma_pos_of_pos (by positivity)
    positivity

end GKEK.Internal.Examples.Std
