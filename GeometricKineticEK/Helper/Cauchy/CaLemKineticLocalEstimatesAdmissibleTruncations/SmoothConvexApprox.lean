/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Smooth convex approximations of kinetic truncations -/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/- These scalar approximation lemmas are copied, with attribution, from Tau Ceti's
`Analysis/Sobolev/W1p/ChainRule.lean` (Apache-2.0). -/
private noncomputable def kineticTruncationSmoothPrimitive (δ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)

private theorem kineticTruncationContinuousTransitionDiv (δ : ℝ) :
    Continuous (fun s : ℝ => Real.smoothTransition (s / δ)) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const _)

private theorem kineticTruncationPrimitiveHasDerivAt (δ t : ℝ) :
    HasDerivAt (kineticTruncationSmoothPrimitive δ)
      (Real.smoothTransition (t / δ)) t :=
  intervalIntegral.integral_hasDerivAt_right
    (hf := by
      change IntervalIntegrable (fun s => Real.smoothTransition (s / δ)) volume 0 t
      exact (kineticTruncationContinuousTransitionDiv δ).intervalIntegrable 0 t)
    (hmeas := Continuous.stronglyMeasurableAtFilter
      (f := fun s : ℝ => Real.smoothTransition (s / δ))
      (kineticTruncationContinuousTransitionDiv δ) volume (𝓝 t))
    (hb := (kineticTruncationContinuousTransitionDiv δ).continuousAt)

private theorem kineticTruncationPrimitiveNonneg (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ kineticTruncationSmoothPrimitive δ t :=
  intervalIntegral.integral_nonneg ht fun _s _ => Real.smoothTransition.nonneg _

private theorem kineticTruncationPrimitiveLe (δ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    kineticTruncationSmoothPrimitive δ t ≤ t := by
  have hcontInt :
      IntervalIntegrable (fun s => Real.smoothTransition (s / δ)) volume 0 t := by
    exact (kineticTruncationContinuousTransitionDiv δ).intervalIntegrable 0 t
  have h := intervalIntegral.integral_mono_on ht hcontInt
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun _s _ => Real.smoothTransition.le_one _
  simpa [kineticTruncationSmoothPrimitive] using h

private theorem kineticTruncationPrimitiveError {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |kineticTruncationSmoothPrimitive δ t - max t 0| ≤ δ := by
  rcases le_or_gt t 0 with ht | ht
  · have hzero : kineticTruncationSmoothPrimitive δ t = 0 := by
      unfold kineticTruncationSmoothPrimitive
      have hcongr :
          (∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)) =
            ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_ge ht] at hs
        refine Real.smoothTransition.zero_of_nonpos ?_
        rw [div_nonpos_iff]
        exact Or.inr ⟨hs.2, hδ.le⟩
      rw [hcongr, intervalIntegral.integral_zero]
    rw [hzero, max_eq_right ht]
    simpa using hδ.le
  · rw [max_eq_left ht.le]
    have h1 : kineticTruncationSmoothPrimitive δ t ≤ t :=
      kineticTruncationPrimitiveLe δ ht.le
    have h2 : t - δ ≤ kineticTruncationSmoothPrimitive δ t := by
      rcases le_or_gt t δ with htd | htd
      · have hnonneg := kineticTruncationPrimitiveNonneg δ ht.le
        linarith
      · have hsplit :
            (∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ)) +
              (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) =
                kineticTruncationSmoothPrimitive δ t :=
          intervalIntegral.integral_add_adjacent_intervals
            (by exact (kineticTruncationContinuousTransitionDiv δ).intervalIntegrable 0 δ)
            (by exact (kineticTruncationContinuousTransitionDiv δ).intervalIntegrable δ t)
        have hone :
            (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) =
              ∫ _s in (δ : ℝ)..t, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le htd.le] at hs
          exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hs.1)
        have h3 :
            (∫ s in (δ : ℝ)..t, Real.smoothTransition (s / δ)) = t - δ := by
          rw [hone]
          simp
        have h4 : 0 ≤ ∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ) :=
          intervalIntegral.integral_nonneg hδ.le fun _s _ => Real.smoothTransition.nonneg _
        linarith
    rw [abs_le]
    constructor <;> linarith

private noncomputable def kineticTruncationSmoothApprox (C : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  kineticTruncationSmoothPrimitive (1 / ((n : ℝ) + 1)) (t - C)

private theorem kineticTruncationApproxDeltaPos (n : ℕ) :
    0 < 1 / ((n : ℝ) + 1) := by
  positivity

private theorem kineticTruncationApproxDeriv (C : ℝ) (n : ℕ) (t : ℝ) :
    deriv (kineticTruncationSmoothApprox C n) t =
      Real.smoothTransition ((t - C) / (1 / ((n : ℝ) + 1))) := by
  change deriv (fun t => kineticTruncationSmoothPrimitive
      (1 / ((n : ℝ) + 1)) (t - C)) t = _
  simpa [Function.comp_def] using
    ((kineticTruncationPrimitiveHasDerivAt (1 / ((n : ℝ) + 1)) (t - C)).comp t
      (HasDerivAt.sub_const C (hasDerivAt_id t))).deriv

private theorem kineticTruncationApproxContDiffTwo (C : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (kineticTruncationSmoothApprox C n) := by
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨?_, by simp, ?_⟩
  · intro t
    exact (kineticTruncationPrimitiveHasDerivAt
      (1 / ((n : ℝ) + 1)) (t - C)).comp t
        (HasDerivAt.sub_const C (hasDerivAt_id t)) |>.differentiableAt
  · have hderiv : deriv (kineticTruncationSmoothApprox C n) =
        fun t => Real.smoothTransition ((t - C) / (1 / ((n : ℝ) + 1))) :=
      funext (kineticTruncationApproxDeriv C n)
    rw [hderiv]
    have horder : (1 : ℕ∞ω) ≤ ∞ := by norm_num
    exact (Real.smoothTransition.contDiff.comp
      ((contDiff_id.sub contDiff_const).div_const (1 / ((n : ℝ) + 1)))).of_le horder

private theorem kineticTruncationApproxDerivNonneg (C : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ deriv (kineticTruncationSmoothApprox C n) t := by
  rw [kineticTruncationApproxDeriv]
  exact Real.smoothTransition.nonneg _

private theorem kineticTruncationApproxDerivZero (C : ℝ) (n : ℕ) {t : ℝ}
    (ht : t ≤ C) : deriv (kineticTruncationSmoothApprox C n) t = 0 := by
  rw [kineticTruncationApproxDeriv]
  apply Real.smoothTransition.zero_of_nonpos
  rw [div_nonpos_iff]
  exact Or.inr ⟨sub_nonpos.mpr ht, (kineticTruncationApproxDeltaPos n).le⟩

private theorem kineticTruncationApproxSecondDerivNonneg (C : ℝ) (n : ℕ) (t : ℝ) :
    0 ≤ deriv (deriv (kineticTruncationSmoothApprox C n)) t := by
  have hmono : Monotone (fun t : ℝ =>
      Real.smoothTransition ((t - C) / (1 / ((n : ℝ) + 1)))) := by
    intro x y hxy
    apply Real.smoothTransition.monotone
    apply (div_le_div_iff_of_pos_right (kineticTruncationApproxDeltaPos n)).2
    exact sub_le_sub_right hxy C
  rw [show deriv (kineticTruncationSmoothApprox C n) =
      fun t => Real.smoothTransition ((t - C) / (1 / ((n : ℝ) + 1))) by
        funext t
        exact kineticTruncationApproxDeriv C n t]
  exact hmono.deriv_nonneg

private theorem kineticTruncationApproxError (C : ℝ) (n : ℕ) (t : ℝ) :
    |kineticTruncationSmoothApprox C n t - max (t - C) 0| ≤ 1 / ((n : ℝ) + 1) := by
  exact kineticTruncationPrimitiveError (kineticTruncationApproxDeltaPos n) (t - C)

/-- Smooth convex approximations of the positive-part truncation (the admissible truncations step in
the proof of Lemma (ca:lem:kinetic-local-estimates)). -/
theorem kineticTruncation_exists_smoothConvexApprox (C : ℝ) :
    ∃ β : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 2 (β n)) ∧
      (∀ n t, 0 ≤ deriv (β n) t) ∧
      (∀ n t, t ≤ C → deriv (β n) t = 0) ∧
      (∀ n t, 0 ≤ deriv (deriv (β n)) t) ∧
      ∀ n t, |β n t - max (t - C) 0| ≤ 1 / ((n : ℝ) + 1) := by
  refine ⟨kineticTruncationSmoothApprox C, ?_, ?_, ?_, ?_, ?_⟩
  · exact kineticTruncationApproxContDiffTwo C
  · exact kineticTruncationApproxDerivNonneg C
  · exact fun n t ht => kineticTruncationApproxDerivZero C n ht
  · exact kineticTruncationApproxSecondDerivNonneg C
  · exact kineticTruncationApproxError C

end GKEK.Internal.Cauchy
