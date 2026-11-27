/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Cutoff-weighted product differences -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem dualityCutoffProductDifference_support_mul_left_subset
    {X : Type*} {χ f : X → ℝ} {K : Set X}
    (hχK : Function.support χ ⊆ K) :
    Function.support (fun x => χ x * f x) ⊆ K := by
  intro x hx
  apply hχK
  apply Function.mem_support.mpr
  intro hχx
  exact (Function.mem_support.mp hx) (by simp [hχx])

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality): a cutoff-weighted
difference of products is integrable, and its integral splits into the difference of the two product
integrals. -/
theorem dualityCutoffProductDifference {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (K : Set X) (χ a b c d : X → ℝ)
    (hχ : MemLp χ ∞ (μ.restrict K)) (hχK : Function.support χ ⊆ K)
    (ha : MemLp a 2 (μ.restrict K)) (hb : MemLp b 2 (μ.restrict K))
    (hc : MemLp c 2 (μ.restrict K)) (hd : MemLp d 2 (μ.restrict K)) :
    Integrable (fun x => χ x * (a x * b x - c x * d x)) μ ∧
      (∫ x, χ x * (a x * b x - c x * d x) ∂μ) =
        (∫ x, χ x * (a x * b x) ∂μ) - (∫ x, χ x * (c x * d x) ∂μ) := by
  let μK := μ.restrict K
  have hab : MemLp (fun x => a x * b x) 1 μK := ha.mul hb
  have hcd : MemLp (fun x => c x * d x) 1 μK := hc.mul hd
  have hχab : MemLp (fun x => χ x * (a x * b x)) 1 μK := hχ.mul hab
  have hχcd : MemLp (fun x => χ x * (c x * d x)) 1 μK := hχ.mul hcd
  have hχdiff : MemLp (fun x => χ x * (a x * b x - c x * d x)) 1 μK := by
    have hdiff : MemLp (fun x => a x * b x - c x * d x) 1 μK := hab.sub hcd
    exact hχ.mul hdiff
  have hχabK : Integrable (fun x => χ x * (a x * b x)) μK :=
    memLp_one_iff_integrable.mp hχab
  have hχcdK : Integrable (fun x => χ x * (c x * d x)) μK :=
    memLp_one_iff_integrable.mp hχcd
  have hχdiffK : Integrable (fun x => χ x * (a x * b x - c x * d x)) μK :=
    memLp_one_iff_integrable.mp hχdiff
  have habSupport : Function.support (fun x => χ x * (a x * b x)) ⊆ K :=
    dualityCutoffProductDifference_support_mul_left_subset hχK
  have hcdSupport : Function.support (fun x => χ x * (c x * d x)) ⊆ K :=
    dualityCutoffProductDifference_support_mul_left_subset hχK
  have hdiffSupport :
      Function.support (fun x => χ x * (a x * b x - c x * d x)) ⊆ K :=
    dualityCutoffProductDifference_support_mul_left_subset hχK
  have hχabInt : Integrable (fun x => χ x * (a x * b x)) μ :=
    (integrableOn_iff_integrable_of_support_subset habSupport).mp hχabK
  have hχcdInt : Integrable (fun x => χ x * (c x * d x)) μ :=
    (integrableOn_iff_integrable_of_support_subset hcdSupport).mp hχcdK
  have hχdiffInt : Integrable (fun x => χ x * (a x * b x - c x * d x)) μ :=
    (integrableOn_iff_integrable_of_support_subset hdiffSupport).mp hχdiffK
  refine ⟨hχdiffInt, ?_⟩
  rw [← integral_sub hχabInt hχcdInt]
  apply integral_congr_ae
  filter_upwards [] with x
  ring

end GKEK.Internal.Cauchy

end
