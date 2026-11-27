/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgLemConvexScalingDilateInward
public import GeometricKineticEK.Helper.Diffusive.CgLemConvexScalingRestrictToDilation

/-! Convex scaling estimates for Gibbs integrals. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory
open scoped Pointwise

/-- Lemma (cg:lem:convex-scaling). The Gibbs integral of a nonnegative convex profile obeys the
two-sided scaling bounds. -/
theorem convexScaling {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ K f)
    (hfnonneg : ∀ x ∈ K, 0 ≤ f x) (hfzero : f 0 = 0)
    (ε : ℝ) (hε : 0 < ε) (hZ : 0 < (∫ x in K, Real.exp (-f x / ε))) :
    let Z : ℝ → ℝ := fun c => ∫ x in K, Real.exp (-c * f x / ε)
    (∀ c, 0 < c → c ≤ 1 → Z 1 ≤ Z c ∧ Z c ≤ c⁻¹ ^ N * Z 1) ∧
      (∀ c, 1 ≤ c → c⁻¹ ^ N * Z 1 ≤ Z c ∧ Z c ≤ Z 1) := by
  let Z : ℝ → ℝ := fun c => ∫ x in K, Real.exp (-c * f x / ε)
  change (∀ c, 0 < c → c ≤ 1 → Z 1 ≤ Z c ∧ Z c ≤ c⁻¹ ^ N * Z 1) ∧
    (∀ c, 1 ≤ c → c⁻¹ ^ N * Z 1 ≤ Z c ∧ Z c ≤ Z 1)
  have hbaseInt : IntegrableOn (fun x => Real.exp (-f x / ε)) K volume := by
    apply Integrable.of_integral_ne_zero
    exact ne_of_gt hZ
  constructor
  · intro c hcPos hcLe
    have hD := convexScaling_dilateInward K hKopen hKconvex hKzero f hfconvex
      hfnonneg hfzero ε hε hZ c ⟨hcPos, hcLe⟩
    have hUpper : Z c ≤ c⁻¹ ^ N * Z 1 := by
      simpa [Z] using hD.1.trans hD.2
    have hKsmul : ∀ x ∈ K, c • x ∈ K := fun x hx =>
      hKconvex.smul_mem_of_zero_mem hKzero hx ⟨hcPos.le, hcLe⟩
    let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-f x / ε)
    have hScaledInt : IntegrableOn (fun x => g (c • x)) K volume := by
      have hGlobal : Integrable (fun x => K.indicator g (c • x)) volume :=
        (hbaseInt.integrable_indicator hKopen.measurableSet).comp_smul hcPos.ne'
      exact hGlobal.integrableOn.congr_fun (fun x hx => by simp [hKsmul x hx])
        hKopen.measurableSet
    have hPoint : ∀ x ∈ K, Real.exp (-c * f x / ε) ≤ g (c • x) := by
      intro x hx
      have hConv : f (c • x) ≤ c * f x := by
        have hseg := hfconvex.2 hKzero hx (sub_nonneg.mpr hcLe) hcPos.le (by ring)
        simpa [hfzero, smul_eq_mul] using hseg
      apply Real.exp_le_exp.mpr
      calc
        -c * f x / ε = -(c * f x) / ε := by ring
        _ ≤ -(f (c • x)) / ε :=
          div_le_div_of_nonneg_right (neg_le_neg hConv) hε.le
        _ = -f (c • x) / ε := rfl
    have hScaledBound : ∀ᵐ x ∂(volume.restrict K),
        ‖Real.exp (-c * f x / ε)‖ ≤ g (c • x) := by
      filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hPoint x hx
    have hScaledMeas : AEStronglyMeasurable (fun x => Real.exp (-c * f x / ε))
        (volume.restrict K) := by
      apply (Real.continuous_exp.comp_continuousOn ?_).aestronglyMeasurable
        hKopen.measurableSet
      exact (continuousOn_const.mul (hfconvex.continuousOn hKopen)).div_const ε
    have hScaledInt' : IntegrableOn (fun x => Real.exp (-c * f x / ε)) K volume :=
      hScaledInt.mono' hScaledMeas hScaledBound
    have hLower : Z 1 ≤ Z c := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun _ => Real.exp_nonneg _
      · exact hScaledInt'
      · filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
        apply Real.exp_le_exp.mpr
        have hmul : -1 * f x ≤ -c * f x :=
          mul_le_mul_of_nonneg_right (neg_le_neg hcLe) (hfnonneg x hx)
        exact div_le_div_of_nonneg_right hmul hε.le
    exact ⟨hLower, hUpper⟩
  · intro c hc
    have hR := convexScaling_restrictToDilation K hKopen hKconvex hKzero f hfconvex
      hfnonneg hfzero ε hε hZ c hc
    have hLower : c⁻¹ ^ N * Z 1 ≤ Z c := by
      simpa [Z] using hR.2.trans hR.1
    have hUpper : Z c ≤ Z 1 := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun _ => Real.exp_nonneg _
      · simpa only [IntegrableOn, neg_one_mul] using hbaseInt
      · filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
        apply Real.exp_le_exp.mpr
        have hmul : -c * f x ≤ -1 * f x :=
          mul_le_mul_of_nonneg_right (neg_le_neg hc) (hfnonneg x hx)
        exact div_le_div_of_nonneg_right hmul hε.le
    exact ⟨hLower, hUpper⟩

end GKEK.Internal.Diffusive
