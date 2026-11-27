/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Diffusive.CgLemFixedComparisonSublevelTailSplit

/-! The fixed Gibbs probability comparison tends to zero with the perturbation scale. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Topology

private lemma fixedComparison_terms_integrable {N : ℕ}
    (K : Set (EuclideanSpace ℝ (Fin N))) (hKopen : IsOpen K)
    (hKbounded : Bornology.IsBounded K) (f : EuclideanSpace ℝ (Fin N) → ℝ)
    (hfcont : ContinuousOn f K) (hfnonneg : ∀ x ∈ K, 0 ≤ f x)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (hRmeas : AEStronglyMeasurable R (volume.restrict K))
    (hRbound : ∀ x ∈ K, |R x| ≤ f x / 8) (ε : ℝ) (hε : 0 < ε) :
    IntegrableOn (fun x => |Real.exp (-R x / ε) - 1| * Real.exp (-f x / ε)) K volume ∧
      IntegrableOn
        (fun x => (Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2) *
          Real.exp (-f x / ε)) K volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin N)) := volume.restrict K
  have hR : AEStronglyMeasurable R μ := hRmeas
  have hθ : AEStronglyMeasurable (fun x => Real.exp (-R x / ε)) μ := by
    have hcont : Continuous (fun r : ℝ => Real.exp (-r / ε)) := by fun_prop
    exact hcont.comp_aestronglyMeasurable hR
  have hθinv : AEStronglyMeasurable (fun x => (Real.exp (-R x / ε))⁻¹) μ := by
    change AEStronglyMeasurable ((fun x => Real.exp (-R x / ε))⁻¹) μ
    exact hθ.inv₀
  have hB : AEStronglyMeasurable (fun x => Real.exp (-f x / ε)) μ := by
    exact (Real.continuous_exp.comp_continuousOn (hfcont.neg.div_const ε)).aestronglyMeasurable
      hKopen.measurableSet
  have hA : AEStronglyMeasurable
      (fun x => |Real.exp (-R x / ε) - 1| * Real.exp (-f x / ε)) μ := by
    exact (continuous_abs.comp_aestronglyMeasurable
      (hθ.sub aestronglyMeasurable_const)).mul hB
  have hC : AEStronglyMeasurable
      (fun x => (Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2) *
        Real.exp (-f x / ε)) μ := by
    exact ((hθ.add hθinv).sub aestronglyMeasurable_const).mul hB
  have hKfinite : volume K ≠ ⊤ := (hKbounded.measure_lt_top).ne
  have hAint : IntegrableOn
      (fun x => |Real.exp (-R x / ε) - 1| * Real.exp (-f x / ε)) K volume := by
    apply IntegrableOn.of_bound hKfinite.lt_top hA 2
    filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
    have hfx : 0 ≤ f x := hfnonneg x hx
    have hy : 0 ≤ f x / (8 * ε) := by positivity [hfx, hε]
    have hu : |(-R x) / ε| ≤ f x / (8 * ε) := by
      calc
        |(-R x) / ε| = |R x| / ε := by simp [abs_div, abs_neg, abs_of_pos hε]
        _ ≤ (f x / 8) / ε := div_le_div_of_nonneg_right (hRbound x hx) hε.le
        _ = f x / (8 * ε) := by ring
    have hu₁ : Real.exp ((-R x) / ε) ≤ Real.exp (f x / (8 * ε)) :=
      Real.exp_le_exp.mpr (abs_le.mp hu).2
    have hw : Real.exp (-f x / ε) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      apply div_nonpos_of_nonpos_of_nonneg _ hε.le
      exact neg_nonpos.mpr (hfnonneg x hx)
    have hbase : Real.exp (f x / (8 * ε)) * Real.exp (-f x / ε) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have harg : f x / (8 * ε) + -f x / ε ≤ 0 := by
        field_simp [ne_of_gt hε]
        nlinarith [hfnonneg x hx]
      exact harg
    have habs : |Real.exp ((-R x) / ε) - 1| ≤ Real.exp (f x / (8 * ε)) + 1 := by
      rw [abs_le]
      constructor
      · have he := Real.exp_nonneg ((-R x) / ε)
        linarith
      · have he := Real.exp_nonneg (f x / (8 * ε))
        linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _))]
    calc
      |Real.exp ((-R x) / ε) - 1| * Real.exp (-f x / ε) ≤
          (Real.exp (f x / (8 * ε)) + 1) * Real.exp (-f x / ε) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_nonneg _)
      _ = Real.exp (f x / (8 * ε)) * Real.exp (-f x / ε) + Real.exp (-f x / ε) := by ring
      _ ≤ 2 := by linarith
  have hCint : IntegrableOn
      (fun x => (Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2) *
        Real.exp (-f x / ε)) K volume := by
    apply IntegrableOn.of_bound hKfinite.lt_top hC 2
    filter_upwards [ae_restrict_mem hKopen.measurableSet] with x hx
    have hfx : 0 ≤ f x := hfnonneg x hx
    have hy : 0 ≤ f x / (8 * ε) := by positivity [hfx, hε]
    have hu : |(-R x) / ε| ≤ f x / (8 * ε) := by
      calc
        |(-R x) / ε| = |R x| / ε := by simp [abs_div, abs_neg, abs_of_pos hε]
        _ ≤ (f x / 8) / ε := div_le_div_of_nonneg_right (hRbound x hx) hε.le
        _ = f x / (8 * ε) := by ring
    have hu₁ : Real.exp ((-R x) / ε) ≤ Real.exp (f x / (8 * ε)) :=
      Real.exp_le_exp.mpr (abs_le.mp hu).2
    have hnegu : Real.exp (-((-R x) / ε)) ≤ Real.exp (f x / (8 * ε)) := by
      apply Real.exp_le_exp.mpr
      linarith [abs_le.mp hu]
    have hinv : (Real.exp ((-R x) / ε))⁻¹ = Real.exp (-((-R x) / ε)) :=
      (Real.exp_neg _).symm
    have hcoeff_nonneg :
        0 ≤ Real.exp ((-R x) / ε) + (Real.exp ((-R x) / ε))⁻¹ - 2 := by
      rw [hinv]
      have h₁ := Real.add_one_le_exp ((-R x) / ε)
      have h₂ := Real.add_one_le_exp (-((-R x) / ε))
      linarith
    have hcoeff_le :
        Real.exp ((-R x) / ε) + (Real.exp ((-R x) / ε))⁻¹ - 2 ≤
          2 * Real.exp (f x / (8 * ε)) := by
      rw [hinv]
      linarith
    have hw : Real.exp (-f x / ε) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      apply div_nonpos_of_nonpos_of_nonneg _ hε.le
      exact neg_nonpos.mpr (hfnonneg x hx)
    have hbase : Real.exp (f x / (8 * ε)) * Real.exp (-f x / ε) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have harg : f x / (8 * ε) + -f x / ε ≤ 0 := by
        field_simp [ne_of_gt hε]
        nlinarith [hfnonneg x hx]
      exact harg
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcoeff_nonneg (Real.exp_nonneg _))]
    calc
      (Real.exp ((-R x) / ε) + (Real.exp ((-R x) / ε))⁻¹ - 2) *
          Real.exp (-f x / ε) ≤
        (2 * Real.exp (f x / (8 * ε))) * Real.exp (-f x / ε) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.exp_nonneg _)
      _ = 2 * (Real.exp (f x / (8 * ε)) * Real.exp (-f x / ε)) := by ring
      _ ≤ 2 := by nlinarith
  exact ⟨hAint, hCint⟩

private lemma fixedComparison_splitBound {N : ℕ}
    (K V : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (hVopen : IsOpen V) (hKclosure : closure K ⊆ V) (hVconvex : Convex ℝ V)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ V f)
    (hfnonneg : ∀ x ∈ V, 0 ≤ f x) (hfzero : f 0 = 0)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (hRmeas : AEStronglyMeasurable R (volume.restrict K))
    (hRbound : ∀ x ∈ K, |R x| ≤ f x / 8)
    (δ tδ ε : ℝ) (hδ : 0 < δ ∧ δ < 1 / 8) (htδ : 0 < tδ) (hε : 0 < ε)
    (hRsmall : ∀ x ∈ K, f x ≤ tδ → |R x| ≤ δ * f x) :
    ((∫ x in K, |Real.exp (-R x / ε) - 1| * Real.exp (-f x / ε)) /
        (∫ x in K, Real.exp (-f x / ε))) +
      ((∫ x in K, (Real.exp (-R x / ε) + (Real.exp (-R x / ε))⁻¹ - 2) *
        Real.exp (-f x / ε)) / (∫ x in K, Real.exp (-f x / ε))) ≤
      3 * ((1 - δ)⁻¹ ^ N - 1) +
        (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)) := by
  have hKV : K ⊆ V := subset_closure.trans hKclosure
  have hfcont : ContinuousOn f K := (hfconvex.continuousOn hVopen).mono hKV
  have hterms := fixedComparison_terms_integrable K hKopen hKbounded f hfcont
    (fun x hx => hfnonneg x (hKV hx)) R hRmeas hRbound ε hε
  let B : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-f x / ε)
  let θ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => Real.exp (-R x / ε)
  let A : EuclideanSpace ℝ (Fin N) → ℝ := fun x => |θ x - 1| * B x
  let C : EuclideanSpace ℝ (Fin N) → ℝ := fun x => (θ x + (θ x)⁻¹ - 2) * B x
  have hsum_integral : (∫ x in K, A x) + (∫ x in K, C x) =
      ∫ x in K, (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * B x := by
    calc
      (∫ x in K, A x) + (∫ x in K, C x) = ∫ x in K, A x + C x :=
        (integral_add hterms.1 hterms.2).symm
      _ = ∫ x in K, (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * B x := by
        congr 1
        funext x
        dsimp [A, C]
        ring
  have hdep := fixedComparison_sublevelTailSplit K V hKopen hKbounded hKconvex hKzero
    hVopen hKclosure hVconvex f hfconvex hfnonneg hfzero R hRmeas hRbound δ tδ ε
    hδ htδ hε hRsmall
  have hdepBound :
      (∫ x in K, (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * B x) /
          (∫ x in K, B x) ≤
        3 * ((1 - δ)⁻¹ ^ N - 1) + (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)) := by
    simpa [B, θ] using hdep.2
  calc
    (∫ x in K, A x) / (∫ x in K, B x) + (∫ x in K, C x) / (∫ x in K, B x) =
        ((∫ x in K, A x) + (∫ x in K, C x)) / (∫ x in K, B x) := by rw [← add_div]
    _ = (∫ x in K, (|θ x - 1| + θ x + (θ x)⁻¹ - 2) * B x) / (∫ x in K, B x) := by
      rw [hsum_integral]
    _ ≤ 3 * ((1 - δ)⁻¹ ^ N - 1) + (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)) :=
      hdepBound

private lemma fixedComparison_expTail_tendsto (t : ℝ) (ht : 0 < t) :
    Tendsto (fun ε : ℝ => Real.exp (-t / (4 * ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmul : Tendsto (fun ε : ℝ => (t / 4) * ε⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop' (by positivity)
  have heq : (fun ε : ℝ => t / (4 * ε)) = fun ε => (t / 4) * ε⁻¹ := by
    funext ε
    by_cases hε : ε = 0
    · simp [hε]
    · field_simp [hε]
  have harg : Tendsto (fun ε : ℝ => t / (4 * ε)) (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [heq] using hmul
  have hcomp := Real.tendsto_exp_neg_atTop_nhds_zero.comp harg
  change Tendsto (fun ε : ℝ => Real.exp (-(t / (4 * ε))))
    (𝓝[>] (0 : ℝ)) (𝓝 0) at hcomp
  have hexpEq : (fun ε : ℝ => Real.exp (-t / (4 * ε))) =
      fun ε => Real.exp (-(t / (4 * ε))) := by
    funext ε
    congr 1
    by_cases hε : ε = 0
    · simp [hε]
    · field_simp [hε]
  simpa only [hexpEq] using hcomp

/-- Equation (cg:eq:fixed-comparison). The fixed sublevel/tail estimate is used at fixed `δ`, then
`ε` tends to zero, and finally `δ` tends to zero. -/
theorem fixedComparison_limit {N : ℕ}
    (K V : Set (EuclideanSpace ℝ (Fin N)))
    (hKopen : IsOpen K) (hKbounded : Bornology.IsBounded K) (hKconvex : Convex ℝ K)
    (hKzero : (0 : EuclideanSpace ℝ (Fin N)) ∈ K)
    (hVopen : IsOpen V) (hKclosure : closure K ⊆ V) (hVconvex : Convex ℝ V)
    (f : EuclideanSpace ℝ (Fin N) → ℝ) (hfconvex : ConvexOn ℝ V f)
    (hfnonneg : ∀ x ∈ V, 0 ≤ f x) (hfzero : f 0 = 0)
    (R : EuclideanSpace ℝ (Fin N) → ℝ)
    (hRmeas : AEStronglyMeasurable R (volume.restrict K))
    (hRbound : ∀ x ∈ K, |R x| ≤ f x / 8)
    (hRsmall : ∀ δ, 0 < δ → ∃ tδ, 0 < tδ ∧ ∀ x ∈ K, f x ≤ tδ → |R x| ≤ δ * f x) :
    let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-f x / ε)
    let θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun ε x => Real.exp (-R x / ε)
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
      Tendsto
        (fun ε =>
          (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε +
            (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let Z : ℝ → ℝ := fun ε => ∫ x in K, Real.exp (-f x / ε)
  let θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun ε x => Real.exp (-R x / ε)
  change (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < Z ε) ∧
    Tendsto
      (fun ε =>
        (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε +
          (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0)
  have hRsmallPos := hRsmall (1 / 16 : ℝ) (by norm_num)
  obtain ⟨tPos, htPos, hRsmallPos⟩ := hRsmallPos
  have hZpos : ∀ ε, 0 < ε → 0 < Z ε := by
    intro ε hε
    have hdep := fixedComparison_sublevelTailSplit K V hKopen hKbounded hKconvex hKzero
      hVopen hKclosure hVconvex f hfconvex hfnonneg hfzero R hRmeas hRbound
      (1 / 16 : ℝ) tPos ε (by norm_num) htPos hε hRsmallPos
    simpa [Z] using hdep.1
  constructor
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact hZpos ε hε
  · refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a ha
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hI₁ : 0 ≤ ∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε) := by
        apply integral_nonneg
        intro x
        change 0 ≤ |θ ε x - 1| * Real.exp (-f x / ε)
        exact mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
      have hI₂ : 0 ≤ ∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε) := by
        apply integral_nonneg
        intro x
        change 0 ≤ (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)
        have hinv : (θ ε x)⁻¹ = Real.exp (R x / ε) := by
          dsimp [θ]
          rw [← Real.exp_neg]
          congr 1
          ring
        rw [hinv]
        dsimp [θ]
        have h₁ := Real.add_one_le_exp (-R x / ε)
        have h₂ := Real.add_one_le_exp (R x / ε)
        have hsum : 2 ≤ Real.exp (-R x / ε) + Real.exp (R x / ε) := by
          calc
            2 = (-R x / ε + 1) + (R x / ε + 1) := by ring
            _ ≤ Real.exp (-R x / ε) + Real.exp (R x / ε) := add_le_add h₁ h₂
        exact mul_nonneg (by linarith) (Real.exp_nonneg _)
      have hvalue : 0 ≤
          (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε +
            (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε := by
        apply add_nonneg <;> exact div_nonneg ‹_› (hZpos ε hε).le
      exact lt_of_lt_of_le ha hvalue
    · intro a ha
      have hGcont : ContinuousAt (fun δ : ℝ => 3 * ((1 - δ)⁻¹ ^ N - 1)) 0 := by
        have hbase : ContinuousAt (fun δ : ℝ => (1 - δ)⁻¹) 0 :=
          (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
        have houter : ContinuousAt (fun x : ℝ => 3 * (x ^ N - 1)) 1 := by fun_prop
        have hcomp : ContinuousAt
            ((fun x : ℝ => 3 * (x ^ N - 1)) ∘ (fun δ : ℝ => (1 - δ)⁻¹)) 0 :=
          houter.comp_of_eq hbase (by norm_num)
        convert hcomp using 1
        funext δ
        rfl
      have hGlim : Tendsto (fun δ : ℝ => 3 * ((1 - δ)⁻¹ ^ N - 1))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hGcont.tendsto.mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Set.Ioi 0))
      have hδlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 8 := by
        exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
          (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8))
      have hGsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          3 * ((1 - δ)⁻¹ ^ N - 1) < a / 2 :=
        hGlim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < a / 2))
      have hδgood : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          0 < δ ∧ δ < 1 / 8 ∧ 3 * ((1 - δ)⁻¹ ^ N - 1) < a / 2 := by
        filter_upwards [self_mem_nhdsWithin, hδlt, hGsmall] with δ hδpos hδlt hGδ
        exact ⟨hδpos, hδlt, hGδ⟩
      obtain ⟨δ, hδpos, hδlt, hGδ⟩ := hδgood.exists
      obtain ⟨tδ, htδ, hRsmallδ⟩ := hRsmall δ hδpos
      have htailLim : Tendsto
          (fun ε : ℝ => (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_const_nhds.mul (fixedComparison_expTail_tendsto tδ htδ))
      have htailSmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)) < a / 2 :=
        htailLim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < a / 2))
      filter_upwards [self_mem_nhdsWithin, htailSmall] with ε hε htail
      have hbound := fixedComparison_splitBound K V hKopen hKbounded hKconvex hKzero
        hVopen hKclosure hVconvex f hfconvex hfnonneg hfzero R hRmeas hRbound
        δ tδ ε ⟨hδpos, hδlt⟩ htδ hε hRsmallδ
      have hvalue :
          (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε +
              (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε < a := by
        have hbound' :
            (∫ x in K, |θ ε x - 1| * Real.exp (-f x / ε)) / Z ε +
                (∫ x in K, (θ ε x + (θ ε x)⁻¹ - 2) * Real.exp (-f x / ε)) / Z ε ≤
              3 * ((1 - δ)⁻¹ ^ N - 1) +
                (4 : ℝ) ^ (N + 1) * Real.exp (-tδ / (4 * ε)) := by
          simpa [Z, θ] using hbound
        exact lt_of_le_of_lt hbound' (by linarith)
      exact hvalue

end GKEK.Internal.Diffusive
