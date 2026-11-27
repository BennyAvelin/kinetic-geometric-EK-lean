/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgLemConvexScaling

/-!
# Exponentially tilted tail estimate

The Gibbs mass above a positive profile level has an exponentially small upper bound.
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory

/-- Equation (cg:eq:tilted-tail). The exponentially tilted Gibbs mass above height `t` is bounded by
a quarter-scale Laplace integral, and convex scaling bounds that integral by `4^N Z(1)`. -/
theorem tiltedTail {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) (hKopen : IsOpen K)
    (hKconvex : Convex ℝ K) (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ K f)
    (hfnonneg : ∀ x ∈ K, 0 ≤ f x) (hfzero : f 0 = 0) (ε : ℝ) (hε : 0 < ε)
    (hZ : 0 < (∫ x in K, Real.exp (-f x / ε))) (β : ℝ)
    (hβ : 0 ≤ β ∧ β ≤ 1 / 2) (t : ℝ) (ht : 0 < t) :
    let Z : ℝ → ℝ := fun c => ∫ x in K, Real.exp (-c * f x / ε)
    (∫ x in {x ∈ K | t < f x}, Real.exp (-(1 - β) * f x / ε)) / Z 1 ≤
        Real.exp (-t / (4 * ε)) * Z (1 / 4) / Z 1 ∧
      Real.exp (-t / (4 * ε)) * Z (1 / 4) / Z 1 ≤
        (4 : ℝ) ^ N * Real.exp (-t / (4 * ε)) := by
  let Z : ℝ → ℝ := fun c => ∫ x in K, Real.exp (-c * f x / ε)
  change
    ((∫ x in {x ∈ K | t < f x}, Real.exp (-(1 - β) * f x / ε)) / Z 1 ≤
        Real.exp (-t / (4 * ε)) * Z (1 / 4) / Z 1) ∧
      (Real.exp (-t / (4 * ε)) * Z (1 / 4) / Z 1 ≤
        (4 : ℝ) ^ N * Real.exp (-t / (4 * ε)))
  have hZpos : 0 < Z 1 := by
    simpa [Z] using hZ
  have hscale := convexScaling K hKopen hKconvex hKzero f hfconvex hfnonneg hfzero ε hε hZ
  have hquarter := hscale.1 (1 / 4) (by norm_num) (by norm_num)
  have hZquarter : 0 < Z (1 / 4) := lt_of_lt_of_le hZpos hquarter.1
  have hinv : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
  have hscaleUpper : Z (1 / 4) ≤ (4 : ℝ) ^ N * Z 1 := by
    simpa [Z, hinv] using hquarter.2
  let tail : Set (EuclideanSpace ℝ (Fin N)) := {x ∈ K | t < f x}
  let q : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-(1 / 4) * f x / ε)
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-(1 - β) * f x / ε)
  let A : ℝ := Real.exp (-t / (4 * ε))
  have hqInt : IntegrableOn q K volume := by
    apply Integrable.of_integral_ne_zero
    simpa [q, Z] using ne_of_gt hZquarter
  have hqTail : (∫ x in tail, q x) ≤ ∫ x in K, q x := by
    apply setIntegral_mono_set hqInt
    · filter_upwards with x
      exact Real.exp_nonneg _
    · exact Filter.Eventually.of_forall fun x hx => hx.1
  have hpoint : ∀ x ∈ tail, g x ≤ A * q x := by
    intro x hx
    have hfx : 0 < f x := lt_trans ht hx.2
    have hcoeff : (1 : ℝ) / 2 ≤ 1 - β := by linarith [hβ.2]
    have hhalf : f x / 2 ≤ (1 - β) * f x := by
      calc
        f x / 2 = (1 / 2 : ℝ) * f x := by ring
        _ ≤ (1 - β) * f x := mul_le_mul_of_nonneg_right hcoeff hfx.le
    have hsum : (t + f x) / 4 ≤ f x / 2 := by linarith [hx.2]
    have hnum : -(1 - β) * f x ≤ -(t + f x) / 4 := by
      nlinarith [hsum, hhalf]
    have harg : -(1 - β) * f x / ε ≤ -(t + f x) / (4 * ε) := by
      calc
        -(1 - β) * f x / ε ≤ (-(t + f x) / 4) / ε :=
          (div_le_div_iff_of_pos_right hε).2 hnum
        _ = -(t + f x) / (4 * ε) := by field_simp [ne_of_gt hε]
    calc
      g x = Real.exp (-(1 - β) * f x / ε) := rfl
      _ ≤ Real.exp (-(t + f x) / (4 * ε)) := Real.exp_le_exp.mpr harg
      _ = A * q x := by
        dsimp [A, q]
        rw [← Real.exp_add]
        congr 1
        field_simp [ne_of_gt hε]
        ring
  have hqTailInt : IntegrableOn q tail volume := hqInt.mono_set (by
    intro x hx
    exact hx.1)
  have hmajorInt : IntegrableOn (fun x => A * q x) tail volume := hqTailInt.const_mul A
  have htailIntegral : (∫ x in tail, g x) ≤ A * Z (1 / 4) := by
    calc
      (∫ x in tail, g x) ≤ ∫ x in tail, A * q x :=
        setIntegral_mono_of_nonneg (fun x hx => Real.exp_nonneg _) hpoint hmajorInt
      _ = A * (∫ x in tail, q x) := by simp only [integral_const_mul]
      _ ≤ A * (∫ x in K, q x) := mul_le_mul_of_nonneg_left hqTail (Real.exp_nonneg _)
      _ = A * Z (1 / 4) := by rfl
  have hratio₁ :
      (∫ x in tail, g x) / Z 1 ≤ A * Z (1 / 4) / Z 1 :=
    (div_le_div_iff_of_pos_right hZpos).2 htailIntegral
  have hratio₂ : A * Z (1 / 4) / Z 1 ≤ (4 : ℝ) ^ N * A := by
    rw [div_le_iff₀ hZpos]
    calc
      A * Z (1 / 4) ≤ A * ((4 : ℝ) ^ N * Z 1) :=
        mul_le_mul_of_nonneg_left hscaleUpper (Real.exp_nonneg _)
      _ = ((4 : ℝ) ^ N * A) * Z 1 := by ring
  constructor
  · simpa [tail, g, A] using hratio₁
  · simpa [A] using hratio₂

end GKEK.Internal.Diffusive
