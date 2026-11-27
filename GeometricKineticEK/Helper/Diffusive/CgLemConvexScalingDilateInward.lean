/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Convex profile scaling

The inward dilation estimate for convex Laplace integrals.
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory
open scoped Pointwise

/-- The dilate inward step in the proof of Lemma (cg:lem:convex-scaling). For a convex profile,
dilating the domain inward gives the stated change-of-variables bound. -/
theorem convexScaling_dilateInward {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ K f)
    (hfnonneg : ∀ x ∈ K, 0 ≤ f x) (hfzero : f 0 = 0)
    (ε : ℝ) (hε : 0 < ε) (hZ : 0 < (∫ x in K, Real.exp (-f x / ε)))
    (c : ℝ) (hc : 0 < c ∧ c ≤ 1) :
    (∫ x in K, Real.exp (-c * f x / ε)) ≤
        c⁻¹ ^ N * (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => c • x) K,
          Real.exp (-f x / ε)) ∧
      c⁻¹ ^ N * (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => c • x) K,
          Real.exp (-f x / ε)) ≤ c⁻¹ ^ N * (∫ x in K, Real.exp (-f x / ε)) := by
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-f x / ε)
  have _ := hfnonneg
  have hKsmul : ∀ x ∈ K, c • x ∈ K := fun x hx =>
    hKconvex.smul_mem_of_zero_mem hKzero hx ⟨hc.1.le, hc.2⟩
  have hInt : IntegrableOn g K volume := by
    apply Integrable.of_integral_ne_zero
    exact ne_of_gt (by simpa [g] using hZ)
  have hscaledInt : IntegrableOn (fun x => g (c • x)) K volume := by
    have hglobal : Integrable (fun x => K.indicator g (c • x)) volume :=
      (hInt.integrable_indicator hKopen.measurableSet).comp_smul hc.1.ne'
    exact hglobal.integrableOn.congr_fun (fun x hx => by simp [hKsmul x hx])
      hKopen.measurableSet
  have hpoint : ∀ x ∈ K, Real.exp (-c * f x / ε) ≤ g (c • x) := by
    intro x hx
    have hconv : f (c • x) ≤ c * f x := by
      have hseg := hfconvex.2 hKzero hx (sub_nonneg.mpr hc.2) hc.1.le (by ring)
      simpa [hfzero, smul_eq_mul] using hseg
    apply Real.exp_le_exp.mpr
    calc
      -c * f x / ε = -(c * f x) / ε := by ring
      _ ≤ -(f (c • x)) / ε :=
        div_le_div_of_nonneg_right (neg_le_neg hconv) hε.le
      _ = -f (c • x) / ε := rfl
  have hfirst :
      (∫ x in K, Real.exp (-c * f x / ε)) ≤ (∫ x in K, g (c • x)) := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun _ => Real.exp_nonneg _
    · exact hscaledInt
    · filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
      exact hpoint x hx
  have hchange :
      (∫ x in K, g (c • x)) =
        c⁻¹ ^ N * (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => c • x) K,
          g x) := by
    have himageSet : c • K = Set.image (fun x : EuclideanSpace ℝ (Fin N) => c • x) K := rfl
    rw [MeasureTheory.Measure.setIntegral_comp_smul_of_pos
      (μ := volume) (f := g) (s := K) hc.1]
    rw [himageSet]
    simp only [finrank_euclideanSpace_fin, smul_eq_mul, inv_pow]
  have himage : Set.image (fun x : EuclideanSpace ℝ (Fin N) => c • x) K ⊆ K := by
    rintro y ⟨x, hx, rfl⟩
    exact hKsmul x hx
  have hset :
      (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => c • x) K, g x) ≤
        (∫ x in K, g x) := by
    apply setIntegral_mono_set hInt
    · exact ae_of_all _ fun _ => Real.exp_nonneg _
    · exact ae_of_all _ fun x hx => himage hx
  refine ⟨?_, mul_le_mul_of_nonneg_left hset
    (pow_nonneg (inv_nonneg.mpr hc.1.le) N)⟩
  calc
    (∫ x in K, Real.exp (-c * f x / ε)) ≤ (∫ x in K, g (c • x)) := hfirst
    _ = c⁻¹ ^ N * (∫ x in Set.image (fun x : EuclideanSpace ℝ (Fin N) => c • x) K,
        Real.exp (-f x / ε)) := by simpa [g] using hchange

end GKEK.Internal.Diffusive
