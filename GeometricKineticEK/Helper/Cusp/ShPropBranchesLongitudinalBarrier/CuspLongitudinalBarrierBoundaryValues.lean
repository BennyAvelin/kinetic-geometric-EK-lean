/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Longitudinal barrier boundary values

The longitudinal barrier step in the proof of Proposition (sh:prop:branches). -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cusp

/-- Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches): the
nonnegativity and energy-face bound for the longitudinal barrier. -/
theorem cuspLongitudinalBarrierBoundaryValues
    {f F k Ebar : ℝ → ℝ} {C C_R b ε θ K δ : ℝ}
    (hε : 0 < ε) (hθ : 0 < θ)
    (hfnonneg : ∀ t ∈ Icc 0 δ, 0 ≤ f t) :
    let j := fun t : ℝ =>
      C * ε / (θ ^ 2 * (ε + f t) ^ (3 / 2 : ℝ)) +
        C * (F t + C_R * K ^ b * (ε ^ b + k t ^ b)) / (θ * (ε + f t))
    IntervalIntegrable j volume 0 δ →
    (∀ t ∈ Icc 0 δ, 0 ≤ j t) →
    ∀ s ∈ Icc 0 δ, ∀ p : ℝ,
      0 ≤ cuspLongitudinalBarrier f F k C C_R b ε θ K δ Ebar s p ∧
        (|p ^ 2 / 2 - f s - Ebar s| = θ * (ε + f s) →
          1 ≤ cuspLongitudinalBarrier f F k C C_R b ε θ K δ Ebar s p) := by
  intro j hjint hjnonneg s hs p
  have hΩ : 0 < ε + f s := add_pos_of_pos_of_nonneg hε (hfnonneg s hs)
  have hden : 0 < θ ^ 2 * (ε + f s) ^ 2 :=
    mul_pos (sq_pos_of_pos hθ) (sq_pos_of_pos hΩ)
  have hcorr : 0 ≤ ∫ t in s..δ, j t ∂volume :=
    intervalIntegral.integral_nonneg hs.2 fun t ht =>
      hjnonneg t ⟨hs.1.trans ht.1, ht.2⟩
  have hbar : cuspLongitudinalBarrier f F k C C_R b ε θ K δ Ebar s p =
      (p ^ 2 / 2 - f s - Ebar s) ^ 2 / (θ ^ 2 * (ε + f s) ^ 2) +
        ∫ t in s..δ, j t ∂volume := by
    simp [cuspLongitudinalBarrier, j]
  have hsq : 0 ≤ (p ^ 2 / 2 - f s - Ebar s) ^ 2 := sq_nonneg _
  have hbase : 0 ≤
      (p ^ 2 / 2 - f s - Ebar s) ^ 2 / (θ ^ 2 * (ε + f s) ^ 2) :=
    div_nonneg hsq hden.le
  constructor
  · rw [hbar]
    exact add_nonneg hbase hcorr
  · intro hface
    have hface_sq : (p ^ 2 / 2 - f s - Ebar s) ^ 2 =
        (θ * (ε + f s)) ^ 2 := by
      calc
        (p ^ 2 / 2 - f s - Ebar s) ^ 2 =
            |p ^ 2 / 2 - f s - Ebar s| ^ 2 := by rw [← sq_abs]
        _ = (θ * (ε + f s)) ^ 2 := congrArg (fun x : ℝ => x ^ 2) hface
    have hfrac :
        (p ^ 2 / 2 - f s - Ebar s) ^ 2 / (θ ^ 2 * (ε + f s) ^ 2) = 1 := by
      rw [hface_sq, mul_pow, div_self (ne_of_gt hden)]
    rw [hbar, hfrac]
    linarith

end GKEK.Internal.Cusp
