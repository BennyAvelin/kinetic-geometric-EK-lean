/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-! Convex scaling estimates for Gibbs integrals. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory
open scoped Pointwise

/-- The restrict to dilation step in the proof of Lemma (cg:lem:convex-scaling). For `c ≥ 1`,
restricting the integral to the contracted copy of `K` and using convexity gives the two lower
bounds. -/
theorem convexScaling_restrictToDilation {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ K f)
    (hfnonneg : ∀ x ∈ K, 0 ≤ f x) (hfzero : f 0 = 0)
    (ε : ℝ) (hε : 0 < ε) (hZ : 0 < (∫ x in K, Real.exp (-f x / ε)))
    (c : ℝ) (hc : 1 ≤ c) :
    (∫ x in K, Real.exp (-c * f x / ε)) ≥
        c⁻¹ ^ N * (∫ x in K, Real.exp (-c * f (c⁻¹ • x) / ε)) ∧
      c⁻¹ ^ N * (∫ x in K, Real.exp (-c * f (c⁻¹ • x) / ε)) ≥
        c⁻¹ ^ N * (∫ x in K, Real.exp (-f x / ε)) := by
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-c * f x / ε)
  let q : ℝ := c⁻¹
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hqpos : 0 < q := by
    dsimp [q]
    exact inv_pos.mpr hcpos
  have hqle : q ≤ 1 := by
    dsimp [q]
    exact inv_le_one_of_one_le₀ hc
  have hKq : ∀ x ∈ K, q • x ∈ K := fun x hx =>
    hKconvex.smul_mem_of_zero_mem hKzero hx ⟨hqpos.le, hqle⟩
  have hbaseInt : IntegrableOn (fun x => Real.exp (-f x / ε)) K volume := by
    apply Integrable.of_integral_ne_zero
    exact ne_of_gt hZ
  have hgCont : ContinuousOn g K := by
    apply Real.continuous_exp.comp_continuousOn
    exact (continuousOn_const.mul (hfconvex.continuousOn hKopen)).div_const ε
  have hgMeas : AEStronglyMeasurable g (volume.restrict K) :=
    hgCont.aestronglyMeasurable hKopen.measurableSet
  have hgBound : ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ Real.exp (-f x / ε) := by
    filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
    have hmul : -c * f x ≤ -f x := by
      calc
        -c * f x ≤ -1 * f x := mul_le_mul_of_nonneg_right (neg_le_neg hc) (hfnonneg x hx)
        _ = -f x := by ring
    have hexp : Real.exp (-c * f x / ε) ≤ Real.exp (-f x / ε) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hmul hε.le)
    simpa only [g, Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hexp
  have hgInt : IntegrableOn g K volume := hbaseInt.mono' hgMeas hgBound
  have hcompInt : IntegrableOn (fun x => g (q • x)) K volume := by
    have hglobal : Integrable (fun x => K.indicator g (q • x)) volume :=
      (hgInt.integrable_indicator hKopen.measurableSet).comp_smul hqpos.ne'
    exact hglobal.integrableOn.congr_fun (fun x hx => by simp [hKq x hx])
      hKopen.measurableSet
  have hchangeRaw :
      (∫ x in K, g (q • x)) =
        q⁻¹ ^ N * (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K, g x) := by
    have himageSet : q • K = Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K := rfl
    rw [MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (μ := volume) (f := g) (s := K) hqpos]
    rw [himageSet]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow]
  have hchange :
      c⁻¹ ^ N * (∫ x in K, g (q • x)) =
        (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K, g x) := by
    rw [hchangeRaw]
    have hcoeff : c⁻¹ ^ N * q⁻¹ ^ N = 1 := by
      rw [show q⁻¹ = c by simp [q], ← mul_pow]
      simp [hcpos.ne']
    calc
      c⁻¹ ^ N * (q⁻¹ ^ N * (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K, g x)) =
          (c⁻¹ ^ N * q⁻¹ ^ N) *
            (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K, g x) := by ring
      _ = (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K, g x) := by
        rw [hcoeff, one_mul]
  have hqimage : Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K ⊆ K := by
    rintro y ⟨x, hx, rfl⟩
    exact hKq x hx
  have hset :
      (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K, g x) ≤
        (∫ x in K, g x) := by
    apply setIntegral_mono_set hgInt
    · exact ae_of_all _ fun _ => Real.exp_nonneg _
    · exact ae_of_all _ fun x hx => hqimage hx
  have hfirst :
      c⁻¹ ^ N * (∫ x in K, g (q • x)) ≤ (∫ x in K, g x) := by
    calc
      c⁻¹ ^ N * (∫ x in K, g (q • x)) =
          (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => q • x) K, g x) := hchange
      _ ≤ (∫ x in K, g x) := hset
  have hpoint : ∀ x ∈ K, Real.exp (-f x / ε) ≤ g (q • x) := by
    intro x hx
    have hconv : f (q • x) ≤ q * f x := by
      have hseg := hfconvex.2 hKzero hx (sub_nonneg.mpr hqle) hqpos.le (by ring)
      simpa [hfzero, smul_eq_mul] using hseg
    have hprod : c * f (q • x) ≤ f x := by
      calc
        c * f (q • x) ≤ c * (q * f x) := mul_le_mul_of_nonneg_left hconv hcpos.le
        _ = f x := by rw [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul]
    apply Real.exp_le_exp.mpr
    calc
      -f x / ε = -(f x) / ε := by ring
      _ ≤ -(c * f (q • x)) / ε :=
        div_le_div_of_nonneg_right (neg_le_neg hprod) hε.le
      _ = -c * f (q • x) / ε := by ring
  have hsecond :
      (∫ x in K, Real.exp (-f x / ε)) ≤ (∫ x in K, g (q • x)) := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun _ => Real.exp_nonneg _
    · exact hcompInt
    · filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
      exact hpoint x hx
  refine ⟨?_, mul_le_mul_of_nonneg_left hsecond
    (pow_nonneg (inv_nonneg.mpr hcpos.le) N)⟩
  simpa [g, q] using hfirst

end GKEK.Internal.Diffusive
