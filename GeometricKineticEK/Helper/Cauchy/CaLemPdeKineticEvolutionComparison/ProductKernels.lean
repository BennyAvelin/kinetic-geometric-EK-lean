/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Product kernels for kinetic comparison
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): a fixed phase
mollifier and normalized time kernels with support shrinking to zero. -/
theorem comparisonProductKernels {d : ℕ} (a : ℝ) (ha : 0 < a) :
    ∃ (φ : Phase d → ℝ) (θ : ℕ → ℝ → ℝ)
      (δ : ℕ → {δ : ℝ // 0 < δ}),
      IsPhaseMollifier φ ∧
        (∀ n, (δ n).1 < a) ∧
        Tendsto (fun n => (δ n).1) atTop (𝓝 0) ∧
        ∀ n,
          ContDiff ℝ ∞ (θ n) ∧
            HasCompactSupport (θ n) ∧
            (∀ t, 0 ≤ θ n t) ∧
            tsupport (θ n) ⊆ Metric.closedBall 0 (δ n).1 ∧
            (∫ t, θ n t) = 1 := by
  let φB : ContDiffBump (0 : Phase d) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : Phase d → ℝ := φB.normed volume
  let δ : ℕ → {δ : ℝ // 0 < δ} := fun n =>
    ⟨a / ((n : ℝ) + 2), by positivity⟩
  let θB : ℕ → ContDiffBump (0 : ℝ) := fun n =>
    ⟨(δ n).1 / 2, (δ n).1, by positivity, by linarith [(δ n).2]⟩
  let θ : ℕ → ℝ → ℝ := fun n => (θB n).normed volume
  have hφts : tsupport φ = Metric.closedBall (0 : Phase d) 1 := by
    change tsupport (φB.normed volume) = _
    rw [ContDiffBump.tsupport_normed_eq]
  have hδlim : Tendsto (fun n => (δ n).1) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    simpa [δ] using (tendsto_const_nhds.div_atTop hden :
      Tendsto (fun n : ℕ => a / ((n : ℝ) + 2)) atTop (𝓝 0))
  refine ⟨φ, θ, δ, ?_, ?_, hδlim, ?_⟩
  · change GKEK.IsPhaseTest φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
      tsupport φ ⊆ Metric.closedBall 0 1 ∧ (∫ x, φ x ∂volume) = 1
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change ContDiff ℝ ∞ φ ∧ HasCompactSupport φ
      exact ⟨ContDiffBump.contDiff_normed φB, ContDiffBump.hasCompactSupport_normed φB⟩
    · intro x
      exact ContDiffBump.nonneg_normed φB x
    · intro x
      exact ContDiffBump.normed_neg φB x
    · rw [hφts]
    · exact ContDiffBump.integral_normed φB
  · intro n
    dsimp [δ]
    apply (div_lt_iff₀ (by positivity)).2
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg ha.le hn]
  · intro n
    refine ⟨ContDiffBump.contDiff_normed (θB n),
      ContDiffBump.hasCompactSupport_normed (θB n), ?_, ?_, ?_⟩
    · intro t
      exact ContDiffBump.nonneg_normed (θB n) t
    · change tsupport ((θB n).normed volume) ⊆
        Metric.closedBall (0 : ℝ) (δ n).1
      rw [ContDiffBump.tsupport_normed_eq]
    · exact ContDiffBump.integral_normed (θB n)

end GKEK.Internal.Cauchy
