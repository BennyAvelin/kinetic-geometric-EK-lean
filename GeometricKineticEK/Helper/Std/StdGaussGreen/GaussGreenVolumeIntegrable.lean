/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Integrability of the divergence for compactly supported fields
-/

@[expose] public noncomputable section

open MeasureTheory

namespace GKEK.Internal.Std

/-- The divergence of a compactly supported `C¹` vector field is integrable on every set. A step in
the proof of the divergence theorem on one-sided C¹ domains. -/
theorem gaussGreenVolumeIntegrable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {X : E → E} (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) (O : Set E) :
    IntegrableOn (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) O volume := by
  let b := stdOrthonormalBasis ℝ E
  have htr (x : E) :
      LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap =
        ∑ i, inner ℝ (b i) ((fderiv ℝ X x) (b i)) := by
    simpa using LinearMap.trace_eq_sum_inner (fderiv ℝ X x).toLinearMap b
  have hcont : Continuous
      (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) := by
    simp_rw [htr]
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.inner
      ((hX.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  have hsupp : HasCompactSupport
      (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) := by
    exact (hXs.fderiv ℝ).comp_left (g := fun A : E →L[ℝ] E ↦
      LinearMap.trace ℝ E A.toLinearMap) (by simp)
  exact (hcont.integrable_of_hasCompactSupport hsupp).integrableOn

end GKEK.Internal.Std

end
