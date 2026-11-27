/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Smoothness and support of the rescaled phase mollifier
-/

@[expose] public noncomputable section

open Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem phaseMollifier_tsupport_subset {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
  have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
  have hsupport : tsupport (fun y : Phase d => φ (a • y)) ⊆
      (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hcomp
  intro x hx
  have hx' : a • x ∈ tsupport φ := hsupport
    (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
  have hnorm : ‖a • x‖ ≤ 1 := by
    have := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
    simpa only [dist_zero_right] using this
  have ha : 0 < a := by simp [a, δ.2]
  have hnorm' : a * ‖x‖ ≤ 1 := by
    simpa [norm_smul, abs_of_pos ha] using hnorm
  have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
    simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
  have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
  have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)

private theorem phaseMollifier_contDiff {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem phaseMollifier_even {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    phaseMollifier φ δ (-x) = phaseMollifier φ δ x := by
  simp [phaseMollifier, hφ.2.2.1]

/-- The rescaled phase mollifier is a smooth compactly supported even phase test, with support in
the closed ball of radius `δ` (the spatial algebra step in the proof of Lemma (ca:lem:commutator)).
-/
theorem phaseMollifier_isPhaseTest_and_support {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    GKEK.IsPhaseTest (phaseMollifier φ δ) ∧
      tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 ∧
      ∀ x, phaseMollifier φ δ (-x) = phaseMollifier φ δ x := by
  refine ⟨?_, phaseMollifier_tsupport_subset φ hφ δ, ?_⟩
  · refine ⟨phaseMollifier_contDiff φ hφ δ, ?_⟩
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (phaseMollifier_tsupport_subset φ hφ δ)
  · intro x
    exact phaseMollifier_even φ hφ δ x

end GKEK.Internal.Cauchy
