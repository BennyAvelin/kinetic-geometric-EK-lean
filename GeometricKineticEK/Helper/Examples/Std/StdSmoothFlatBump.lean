/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Order.OrderClosed

/-! # A smooth flat bump on a symmetric interval -/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Std

private theorem iteratedDeriv_eq_zero_of_not_mem_tsupport {f : ℝ → ℝ} (k : ℕ) {x : ℝ}
    (hx : x ∉ tsupport f) : iteratedDeriv k f x = 0 := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  have hxSupport : x ∉ Function.support (iteratedFDeriv ℝ k f) := by
    intro h
    exact hx ((support_iteratedFDeriv_subset k) h)
  have hzero : iteratedFDeriv ℝ k f x = 0 := by
    by_contra hne
    exact hxSupport ((Function.mem_support).2 hne)
  rw [hzero]
  simp

/-- A smooth bump on an interval with all derivatives vanishing at its endpoints. -/
theorem smoothFlatBump {b : ℝ} (hb : 0 < b) :
    ∃ η : ℝ → ℝ, Function.Even η ∧ ContDiff ℝ (⊤ : ℕ∞) η ∧
      tsupport η ⊆ Set.Icc (-b) b ∧
      (∀ x ∈ Set.Ioo (-b) b, 0 < η x) ∧
      (∀ k : ℕ, iteratedDeriv k η b = 0 ∧ iteratedDeriv k η (-b) = 0) := by
  let η : ℝ → ℝ := fun x => expNegInvGlue (b + x) * expNegInvGlue (b - x)
  have hleft : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => expNegInvGlue (b + x)) := by
    exact expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)
  have hright : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ => expNegInvGlue (b - x)) := by
    exact expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hη : ContDiff ℝ (⊤ : ℕ∞) η := by
    exact hleft.mul hright
  have hηeven : Function.Even η := by
    intro x
    change expNegInvGlue (b + -x) * expNegInvGlue (b - -x) =
      expNegInvGlue (b + x) * expNegInvGlue (b - x)
    rw [show b + -x = b - x by ring, show b - -x = b + x by ring]
    ring
  have hzeroOutside : ∀ x : ℝ, x ∉ Set.Icc (-b) b → η x = 0 := by
    intro x hx
    rcases lt_or_ge x (-b) with hleft' | hleft'
    · have harg : b + x ≤ 0 := by linarith
      simp [η, expNegInvGlue.zero_of_nonpos harg]
    · have hright' : b < x := by
        have hnot : ¬ x ≤ b := fun hxb => hx ⟨hleft', hxb⟩
        exact not_le.mp hnot
      have harg : b - x ≤ 0 := by linarith
      simp [η, expNegInvGlue.zero_of_nonpos harg]
  have htsupport : tsupport η ⊆ Set.Icc (-b) b := by
    rw [tsupport]
    apply closure_minimal
    · intro x hx
      change η x ≠ 0 at hx
      by_contra h
      exact hx (hzeroOutside x h)
    · exact isClosed_Icc
  have hpositive : ∀ x ∈ Set.Ioo (-b) b, 0 < η x := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      dsimp [η]
      exact mul_pos (expNegInvGlue.pos_of_pos (by simpa using hb))
        (expNegInvGlue.pos_of_pos (by simpa using hb))
    · have hxleft : 0 < b + x := by
        have := hx.1
        linarith
      have hxright : 0 < b - x := by
        have := hx.2
        linarith
      dsimp [η]
      exact mul_pos (expNegInvGlue.pos_of_pos hxleft) (expNegInvGlue.pos_of_pos hxright)
  have hflatRight : ∀ k : ℕ, iteratedDeriv k η b = 0 := by
    intro k
    have hEq : EqOn (iteratedDeriv k η) (fun _ : ℝ => 0) (Set.Ioi b) := by
      intro x hx
      apply iteratedDeriv_eq_zero_of_not_mem_tsupport
      intro h
      exact (not_le_of_gt hx) (htsupport h).2
    have hcontinuous := hη.continuous_iteratedDeriv k (by simp)
    have hEqClosure := hEq.closure hcontinuous continuous_const
    have hbClosure : b ∈ closure (Set.Ioi b) := by
      rw [closure_Ioi]
      exact le_rfl
    exact hEqClosure hbClosure
  have hflatLeft : ∀ k : ℕ, iteratedDeriv k η (-b) = 0 := by
    intro k
    have hEq : EqOn (iteratedDeriv k η) (fun _ : ℝ => 0) (Set.Iio (-b)) := by
      intro x hx
      apply iteratedDeriv_eq_zero_of_not_mem_tsupport
      intro h
      exact (not_le_of_gt hx) (htsupport h).1
    have hcontinuous := hη.continuous_iteratedDeriv k (by simp)
    have hEqClosure := hEq.closure hcontinuous continuous_const
    have hbClosure : -b ∈ closure (Set.Iio (-b)) := by
      rw [closure_Iio]
      exact le_rfl
    exact hEqClosure hbClosure
  exact ⟨η, hηeven, hη, htsupport, hpositive,
    fun k => ⟨hflatRight k, hflatLeft k⟩⟩

end GKEK.Internal.Examples.Std
