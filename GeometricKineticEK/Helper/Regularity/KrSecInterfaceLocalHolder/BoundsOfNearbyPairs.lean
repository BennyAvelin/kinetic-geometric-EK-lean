/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Bounds from nearby-pair estimates

A step in the proof of the Hölder estimate on strict cylinder pairs. -/

@[expose] public section

namespace GKEK.Internal.Regularity

/-- A step in the proof of the Hölder estimate on strict cylinder pairs; the near/far pair estimate.
-/
theorem holderBoundsOfNearbyPairs {X : Type*} [MetricSpace X] (Q : Set X) (g : X → ℝ)
    (α K L P N : ℝ) (hα : 0 < α) (hK : 0 ≤ K) (hL : 0 ≤ L) (hP : 1 ≤ P) (hN : 0 ≤ N)
    (hsup : ∀ z ∈ Q, |g z| ≤ K * N)
    (hnear : ∀ z ∈ Q, ∀ z' ∈ Q, L * P * dist z z' < 1 →
      |g z - g z'| ≤ K * P ^ α * N * dist z z' ^ α) :
    let C := max K (2 * K * L ^ α)
    ContinuousOn g Q ∧ (∀ z ∈ Q, |g z| ≤ C * P ^ α * N) ∧
      ∀ z ∈ Q, ∀ z' ∈ Q, |g z - g z'| ≤ C * P ^ α * N * dist z z' ^ α := by
  dsimp only
  let C : ℝ := max K (2 * K * L ^ α)
  have hα0 : 0 ≤ α := hα.le
  have hP0 : 0 ≤ P := le_trans zero_le_one hP
  have hPα : 1 ≤ P ^ α := Real.one_le_rpow hP hα0
  have hKleC : K ≤ C := le_max_left K (2 * K * L ^ α)
  have hfarC : 2 * K * L ^ α ≤ C := le_max_right K (2 * K * L ^ α)
  have hC : 0 ≤ C := le_trans hK hKleC
  have hCoeff : 0 ≤ C * P ^ α * N :=
    mul_nonneg (mul_nonneg hC (Real.rpow_nonneg hP0 α)) hN
  have hsup' : ∀ z ∈ Q, |g z| ≤ C * P ^ α * N := by
    intro z hz
    calc
      |g z| ≤ K * N := hsup z hz
      _ ≤ C * N := mul_le_mul_of_nonneg_right hKleC hN
      _ = C * N * 1 := by ring
      _ ≤ C * N * P ^ α := mul_le_mul_of_nonneg_left hPα (mul_nonneg hC hN)
      _ = C * P ^ α * N := by ring
  have hglobal : ∀ z ∈ Q, ∀ z' ∈ Q,
      |g z - g z'| ≤ C * P ^ α * N * dist z z' ^ α := by
    intro z hz z' hz'
    by_cases hnear' : L * P * dist z z' < 1
    · calc
        |g z - g z'| ≤ K * P ^ α * N * dist z z' ^ α := hnear z hz z' hz' hnear'
        _ ≤ C * P ^ α * N * dist z z' ^ α := by
          gcongr
    · have hthreshold : 1 ≤ L * P * dist z z' := le_of_not_gt hnear'
      have hpower : 1 ≤ L ^ α * P ^ α * dist z z' ^ α := by
        have h := Real.one_le_rpow hthreshold hα0
        rw [show L * P * dist z z' = (L * P) * dist z z' by ring,
          Real.mul_rpow (mul_nonneg hL hP0) (dist_nonneg),
          Real.mul_rpow hL hP0] at h
        exact h
      calc
        |g z - g z'| ≤ |g z| + |g z'| := by
          simpa using abs_sub_le (g z) 0 (g z')
        _ ≤ K * N + K * N := add_le_add (hsup z hz) (hsup z' hz')
        _ = (2 * K * N) * 1 := by ring
        _ ≤ (2 * K * N) * (L ^ α * P ^ α * dist z z' ^ α) :=
          mul_le_mul_of_nonneg_left hpower (by positivity)
        _ = (2 * K * L ^ α) * (P ^ α * N * dist z z' ^ α) := by ring
        _ ≤ C * (P ^ α * N * dist z z' ^ α) :=
          mul_le_mul_of_nonneg_right hfarC (by positivity)
        _ = C * P ^ α * N * dist z z' ^ α := by ring
  have hHolder :
      HolderOnWith (NNReal.mk (C * P ^ α * N) hCoeff) (NNReal.mk α hα.le) g Q := by
    intro z hz z' hz'
    simp only [edist_dist, Real.dist_eq, ENNReal.coe_nnreal_eq, NNReal.coe_mk,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα.le]
    rw [← ENNReal.ofReal_mul hCoeff]
    exact ENNReal.ofReal_le_ofReal (hglobal z hz z' hz')
  have hαNN : (0 : NNReal) < NNReal.mk α hα.le := by
    exact_mod_cast hα
  exact ⟨hHolder.continuousOn hαNN, hsup', hglobal⟩

end GKEK.Internal.Regularity
