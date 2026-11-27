/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Integrability of the localized quadratic pairings -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff NNReal

namespace GKEK.Internal.Cauchy

private theorem localDeltaBetaPrimeLipschitz {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    LipschitzOnWith 1 (deriv β) Set.univ := by
  have hbound : ∀ x ∈ (Set.univ : Set ℝ),
      ‖deriv (deriv β) x‖₊ ≤ (1 : ℝ≥0) := by
    intro x _
    apply NNReal.coe_le_coe.mp
    change ‖deriv (deriv β) x‖ ≤ 1
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hβ'' x).1], (hβ'' x).2⟩
  exact Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ => (hβ.differentiable_deriv_two).differentiableAt)
    hbound convex_univ

private theorem localDeltaBetaPrimeAbs {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |deriv β x| ≤ |x| := by
  have h := (localDeltaBetaPrimeLipschitz hβ hβ'').dist_le_mul x (by simp) 0 (by simp)
  simpa [Real.dist_eq, hβ'0] using h

private theorem localDeltaBetaAbs {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β) (hβ0 : β 0 = 0) (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (x : ℝ) : |β x| ≤ x ^ 2 := by
  have hβ'bound := localDeltaBetaPrimeAbs hβ hβ'0 hβ''
  by_cases hx0 : x = 0
  · simp [hx0, hβ0]
  by_cases hxpos : 0 < x
  · obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope β hxpos
      hβ.continuous.continuousOn
      ((hβ.differentiable (by norm_num)).differentiableOn)
    have hcAbs : |c| ≤ |x| := by
      rw [abs_of_pos hc.1, abs_of_pos hxpos]
      exact hc.2.le
    have hβeq : β x = deriv β c * x := by
      have hs : deriv β c = β x / x := by simpa [hβ0] using hSlope
      have hmul := (div_eq_iff (ne_of_gt hxpos)).mp hs.symm
      nlinarith
    calc
      |β x| = |deriv β c * x| := by rw [hβeq]
      _ = |deriv β c| * |x| := abs_mul _ _
      _ ≤ |c| * |x| := mul_le_mul_of_nonneg_right (hβ'bound c) (abs_nonneg x)
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hcAbs (abs_nonneg x)
      _ = x ^ 2 := by rw [← sq_abs]; ring
  · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
    obtain ⟨c, hc, hSlope⟩ := exists_deriv_eq_slope β hxneg
      hβ.continuous.continuousOn
      ((hβ.differentiable (by norm_num)).differentiableOn)
    have hcAbs : |c| ≤ |x| := by
      rw [abs_of_neg hc.2, abs_of_neg hxneg]
      exact neg_le_neg hc.1.le
    have hβeq : β x = deriv β c * x := by
      have hs : deriv β c = β x / x := by simpa [hβ0] using hSlope
      have hmul := (div_eq_iff (ne_of_lt hxneg)).mp hs.symm
      nlinarith
    calc
      |β x| = |deriv β c * x| := by rw [hβeq]
      _ = |deriv β c| * |x| := abs_mul _ _
      _ ≤ |c| * |x| := mul_le_mul_of_nonneg_right (hβ'bound c) (abs_nonneg x)
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hcAbs (abs_nonneg x)
      _ = x ^ 2 := by rw [← sq_abs]; ring

/-- The two compactly supported quadratic pairings are integrable (a step in the proof of the
localized identity for smooth phase slices). -/
theorem lionsLocalDeltaQuadraticPairings {d : ℕ}
    (τ : Measure ℝ) [SFinite τ] (μ : Measure (Phase d)) [SFinite μ]
    (χ : Phase d → ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (A : Phase d → ℝ) (hA : Measurable A) (hAs : Function.support A ⊆ tsupport χ)
    (hAb : ∃ C : ℝ, ∀ x, ‖A x‖ ≤ C)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : β 0 = 0)
    (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1)
    (v : ℝ × Phase d → ℝ) (P : ℝ × Phase d → Pos d)
    (hv : MemLp v 2 (τ.prod (μ.restrict (tsupport χ))))
    (hP : MemLp P 2 (τ.prod (μ.restrict (tsupport χ)))) :
    Integrable (fun z => χ z.2 * deriv (deriv β) (v z) * ‖P z‖ ^ 2) (τ.prod μ) ∧
      Integrable (fun z => β (v z) * A z.2) (τ.prod μ) := by
  classical
  let K : Set (Phase d) := tsupport χ
  let μK : Measure (ℝ × Phase d) := τ.prod (μ.restrict K)
  obtain ⟨Cχ, hCχraw⟩ :=
    (continuous_norm.comp hχ).bounded_above_of_compact_support hχc.norm
  have hCχ : ∀ x, ‖χ x‖ ≤ Cχ := by
    intro x
    simpa [Real.norm_eq_abs, abs_abs] using hCχraw x
  have hCχ_nonneg : 0 ≤ Cχ := le_trans (norm_nonneg (χ 0)) (hCχ 0)
  obtain ⟨CA, hCA⟩ := hAb
  have hCA_nonneg : 0 ≤ CA := le_trans (norm_nonneg (A 0)) (hCA 0)
  have hβ' : ContDiff ℝ 1 (deriv β) := hβ.deriv'
  have hβ''cont : Continuous (deriv (deriv β)) :=
    hβ'.continuous_deriv (by norm_num)
  have hPnormSq : Integrable (fun z : ℝ × Phase d => ‖P z‖ ^ 2) μK :=
    (memLp_two_iff_integrable_sq_norm hP.aestronglyMeasurable).1 hP
  have hvnormSq : Integrable (fun z : ℝ × Phase d => ‖v z‖ ^ 2) μK :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).1 hv
  have hfirstAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => χ z.2 * deriv (deriv β) (v z) * ‖P z‖ ^ 2) μK := by
    exact (((hχ.comp continuous_snd).aestronglyMeasurable).mul
      (hβ''cont.comp_aestronglyMeasurable hv.aestronglyMeasurable)).mul
        hPnormSq.aestronglyMeasurable
  have hfirstBound : ∀ᵐ z ∂μK,
      ‖χ z.2 * deriv (deriv β) (v z) * ‖P z‖ ^ 2‖ ≤ Cχ * ‖P z‖ ^ 2 := by
    filter_upwards [] with z
    have hχz : ‖χ z.2‖ ≤ Cχ := hCχ z.2
    have hβz : ‖deriv (deriv β) (v z)‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [(hβ'' (v z)).1], (hβ'' (v z)).2⟩
    calc
      ‖χ z.2 * deriv (deriv β) (v z) * ‖P z‖ ^ 2‖ =
          ‖χ z.2‖ * ‖deriv (deriv β) (v z)‖ * ‖P z‖ ^ 2 := by
            rw [norm_mul, norm_mul]
            congr 1
            simp
      _ ≤ Cχ * 1 * ‖P z‖ ^ 2 := by
        exact mul_le_mul (mul_le_mul hχz hβz (norm_nonneg _) (by positivity))
          (le_of_eq rfl) (by positivity) (by positivity)
      _ = Cχ * ‖P z‖ ^ 2 := by ring
  have hfirst : Integrable
      (fun z : ℝ × Phase d => χ z.2 * deriv (deriv β) (v z) * ‖P z‖ ^ 2) μK := by
    apply Integrable.mono' (by simpa [μK] using hPnormSq.const_mul Cχ) hfirstAEM
    filter_upwards [hfirstBound] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hCχ_nonneg (sq_nonneg (‖P z‖)))] using hz
  have hfirstOn : IntegrableOn
      (fun z : ℝ × Phase d => χ z.2 * deriv (deriv β) (v z) * ‖P z‖ ^ 2)
      (Set.univ ×ˢ K) (τ.prod μ) := by
    change Integrable _ ((τ.prod μ).restrict (Set.univ ×ˢ K))
    rw [← Measure.prod_restrict (μ := τ) (ν := μ) Set.univ K]
    simpa [μK] using hfirst
  have hχzero : ∀ x ∉ K, χ x = 0 := by
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (by simpa [K] using hx)
  have hfirstGlobal : Integrable
      (fun z : ℝ × Phase d => χ z.2 * deriv (deriv β) (v z) * ‖P z‖ ^ 2)
      (τ.prod μ) :=
    hfirstOn.integrable_of_forall_notMem_eq_zero (fun z hz => by
      have hzK : z.2 ∉ K := by
        intro hzK
        exact hz ⟨Set.mem_univ _, hzK⟩
      simp [hχzero z.2 hzK])
  have hsecondAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => β (v z) * A z.2) μK := by
    exact (hβ.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable).mul
      (hA.comp measurable_snd).aestronglyMeasurable
  have hsecondBound : ∀ᵐ z ∂μK,
      ‖β (v z) * A z.2‖ ≤ CA * ‖v z‖ ^ 2 := by
    filter_upwards [] with z
    have hβz : ‖β (v z)‖ ≤ ‖v z‖ ^ 2 := by
      simpa [Real.norm_eq_abs, ← sq_abs] using
        localDeltaBetaAbs hβ hβ0 hβ'0 hβ'' (v z)
    calc
      ‖β (v z) * A z.2‖ = ‖β (v z)‖ * ‖A z.2‖ := norm_mul _ _
      _ ≤ ‖v z‖ ^ 2 * CA :=
        mul_le_mul hβz (hCA z.2) (norm_nonneg _) (sq_nonneg _)
      _ = CA * ‖v z‖ ^ 2 := by ring
  have hsecond : Integrable (fun z : ℝ × Phase d => β (v z) * A z.2) μK := by
    apply Integrable.mono' (by simpa [μK] using hvnormSq.const_mul CA) hsecondAEM
    filter_upwards [hsecondBound] with z hz
    simpa [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg hCA_nonneg (sq_nonneg (‖v z‖)))] using hz
  have hsecondOn : IntegrableOn (fun z : ℝ × Phase d => β (v z) * A z.2)
      (Set.univ ×ˢ K) (τ.prod μ) := by
    change Integrable _ ((τ.prod μ).restrict (Set.univ ×ˢ K))
    rw [← Measure.prod_restrict (μ := τ) (ν := μ) Set.univ K]
    simpa [μK] using hsecond
  have hAzero : ∀ x ∉ K, A x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hAs (by simpa [Function.mem_support] using hne))
  have hsecondGlobal : Integrable (fun z : ℝ × Phase d => β (v z) * A z.2)
      (τ.prod μ) :=
    hsecondOn.integrable_of_forall_notMem_eq_zero (fun z hz => by
      have hzK : z.2 ∉ K := by
        intro hzK
        exact hz ⟨Set.mem_univ _, hzK⟩
      simp [hAzero z.2 hzK])
  exact ⟨hfirstGlobal, hsecondGlobal⟩

end GKEK.Internal.Cauchy

end
