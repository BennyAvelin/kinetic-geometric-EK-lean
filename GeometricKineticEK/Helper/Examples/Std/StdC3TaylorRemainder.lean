/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Uniform cubic Taylor remainder estimates
-/

@[expose] public section

namespace GKEK.Internal.Examples.Std

open Filter Topology

private theorem radialGrowthBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Set E} {r K : ℝ}
    (hWconvex : Convex ℝ W) (hW0 : (0 : E) ∈ W)
    (hWball : ∀ x, ‖x‖ < r → x ∈ W) (hK : 0 ≤ K) (p : ℕ) (f : E → F)
    (hf : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ f x)
    (hderiv : ∀ x, ‖x‖ < r → x ∈ W → ‖fderiv ℝ f x‖ ≤ K * ‖x‖ ^ p)
    (hzero : f 0 = 0) :
    ∀ x, ‖x‖ < r → ‖f x‖ ≤ K * ‖x‖ ^ (p + 1) := by
  intro x hx
  have hdiff : ∀ y ∈ W ∩ Metric.closedBall (0 : E) ‖x‖, DifferentiableAt ℝ f y := by
    intro y hy
    have hyx : ‖y‖ ≤ ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy.2
    exact hf y (hyx.trans_lt hx) hy.1
  have hbound : ∀ y ∈ W ∩ Metric.closedBall (0 : E) ‖x‖,
      ‖fderiv ℝ f y‖ ≤ K * ‖x‖ ^ p := by
    intro y hy
    have hyx : ‖y‖ ≤ ‖x‖ := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hy.2
    have hylt : ‖y‖ < r := hyx.trans_lt hx
    calc
      ‖fderiv ℝ f y‖ ≤ K * ‖y‖ ^ p := hderiv y hylt hy.1
      _ ≤ K * ‖x‖ ^ p :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hyx p) hK
  have hxclosed : x ∈ W ∩ Metric.closedBall (0 : E) ‖x‖ :=
    ⟨hWball x hx, by simp [Metric.mem_closedBall]⟩
  have h0closed : (0 : E) ∈ W ∩ Metric.closedBall 0 ‖x‖ :=
    ⟨hW0, by simp [Metric.mem_closedBall]⟩
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound
    (hWconvex.inter (convex_closedBall 0 ‖x‖)) h0closed hxclosed
  simpa only [hzero, sub_zero, pow_succ, mul_assoc] using hmv

-- A third derivative takes values in three nested continuous-linear-map spaces.
set_option maxSynthPendingDepth 4
/-- The third-order Taylor remainder: one radius and constant give the cubic value bound and
quadratic derivative bound throughout the ball. -/
theorem c3TaylorRemainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Set E} (hWopen : IsOpen W) (hWconvex : Convex ℝ W)
    (hW0 : (0 : E) ∈ W) (F : E → ℝ) (hF : ContDiffOn ℝ 3 F W) (hF0 : F 0 = 0)
    (hDF0 : fderiv ℝ F 0 = 0) (hD2F0 : fderiv ℝ (fderiv ℝ F) 0 = 0) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ Metric.ball (0 : E) r ⊆ W ∧
      ∀ c : E, ‖c‖ < r → |F c| ≤ C * ‖c‖ ^ 3 ∧ ‖fderiv ℝ F c‖ ≤ C * ‖c‖ ^ 2 := by
  let D1 : E → E →L[ℝ] ℝ := fun x => fderiv ℝ F x
  let D2 : E → E →L[ℝ] (E →L[ℝ] ℝ) := fun x => fderiv ℝ D1 x
  let D3 : E → E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ)) := fun x => fderiv ℝ D2 x
  have hD1 : ContDiffOn ℝ 2 D1 W := by
    change ContDiffOn ℝ 2 (fderiv ℝ F) W
    exact hF.fderiv_of_isOpen (m := 2) (n := 3) hWopen (by norm_num)
  have hD2 : ContDiffOn ℝ 1 D2 W := by
    change ContDiffOn ℝ 1 (fderiv ℝ D1) W
    exact hD1.fderiv_of_isOpen (m := 1) (n := 2) hWopen (by norm_num)
  have hD3 : ContDiffOn ℝ 0 D3 W := by
    change ContDiffOn ℝ 0 (fderiv ℝ D2) W
    exact hD2.fderiv_of_isOpen (m := 0) (n := 1) hWopen (by norm_num)
  have hD3at : ContinuousAt D3 0 :=
    hD3.continuousOn.continuousAt (hWopen.mem_nhds hW0)
  have hD3near : ∀ᶠ x : E in 𝓝 (0 : E), ‖D3 x - D3 0‖ < 1 := by
    filter_upwards [hD3at.eventually (Metric.ball_mem_nhds (D3 0) one_pos)] with x hx
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  let K : ℝ := ‖D3 0‖ + 1
  have hgood : ∀ᶠ x : E in 𝓝 (0 : E), x ∈ W ∧ ‖D3 x‖ ≤ K := by
    filter_upwards [hWopen.mem_nhds hW0, hD3near] with x hxW hxD3
    refine ⟨hxW, ?_⟩
    have htriangle : ‖D3 x‖ ≤ ‖D3 x - D3 0‖ + ‖D3 0‖ := by
      calc
        ‖D3 x‖ = ‖(D3 x - D3 0) + D3 0‖ := by congr 1; abel
        _ ≤ ‖D3 x - D3 0‖ + ‖D3 0‖ := norm_add_le _ _
    dsimp [K]
    linarith
  obtain ⟨r, hr, hrW⟩ := Metric.eventually_nhds_iff.mp hgood
  have hballW : Metric.ball (0 : E) r ⊆ W := by
    intro x hx
    exact (hrW (by simpa only [Metric.mem_ball] using hx)).1
  have hballD3 : ∀ x ∈ Metric.ball (0 : E) r, ‖D3 x‖ ≤ K := by
    intro x hx
    exact (hrW (by simpa only [Metric.mem_ball] using hx)).2
  have hballWnorm : ∀ x, ‖x‖ < r → x ∈ W := by
    intro x hx
    exact hballW (by simpa only [Metric.mem_ball, dist_zero_right] using hx)
  have hD1diffOn : DifferentiableOn ℝ D1 W :=
    hD1.differentiableOn (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hD2diffOn : DifferentiableOn ℝ D2 W := hD2.differentiableOn_one
  have hFdiffOn : DifferentiableOn ℝ F W :=
    hF.differentiableOn (by norm_num : (3 : WithTop ℕ∞) ≠ 0)
  have hD2diff : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ D2 x := by
    intro x hx hxW
    exact hD2diffOn.differentiableAt (hWopen.mem_nhds hxW)
  have hD1diff : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ D1 x := by
    intro x hx hxW
    exact hD1diffOn.differentiableAt (hWopen.mem_nhds hxW)
  have hFdiff : ∀ x, ‖x‖ < r → x ∈ W → DifferentiableAt ℝ F x := by
    intro x hx hxW
    exact hFdiffOn.differentiableAt (hWopen.mem_nhds hxW)
  have hD2deriv : ∀ x, ‖x‖ < r → x ∈ W → ‖fderiv ℝ D2 x‖ ≤ K := by
    intro x hx _
    have hxball : x ∈ Metric.ball (0 : E) r := by
      simpa only [Metric.mem_ball, dist_zero_right] using hx
    simpa only [D3] using hballD3 x hxball
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hD2zero : D2 0 = 0 := hD2F0
  have hD2bound : ∀ x, ‖x‖ < r → ‖D2 x‖ ≤ K * ‖x‖ := by
    intro x hx
    have h := radialGrowthBound hWconvex hW0 hballWnorm hK 0 D2 hD2diff (by
      intro y hy hyW
      simpa only [pow_zero, mul_one] using hD2deriv y hy hyW) hD2zero x hx
    simpa only [Nat.zero_add, pow_one] using h
  have hD1zero : D1 0 = 0 := hDF0
  have hD1deriv : ∀ x, ‖x‖ < r → ‖fderiv ℝ D1 x‖ ≤ K * ‖x‖ := by
    intro x hx
    change ‖D2 x‖ ≤ K * ‖x‖
    exact hD2bound x hx
  have hD1bound : ∀ x, ‖x‖ < r → ‖D1 x‖ ≤ K * ‖x‖ ^ 2 := by
    intro x hx
    have h := radialGrowthBound hWconvex hW0 hballWnorm hK 1 D1 hD1diff (by
      intro y hy _
      simpa only [pow_one] using hD1deriv y hy) hD1zero x hx
    simpa only [Nat.one_add] using h
  have hFderiv : ∀ x, ‖x‖ < r → ‖fderiv ℝ F x‖ ≤ K * ‖x‖ ^ 2 := by
    intro x hx
    change ‖D1 x‖ ≤ K * ‖x‖ ^ 2
    exact hD1bound x hx
  have hFbound : ∀ x, ‖x‖ < r → ‖F x‖ ≤ K * ‖x‖ ^ 3 := by
    intro x hx
    have h := radialGrowthBound hWconvex hW0 hballWnorm hK 2 F hFdiff (by
      intro y hy _
      simpa only [Nat.reduceAdd] using hFderiv y hy) hF0 x hx
    simpa only [Nat.reduceAdd] using h
  refine ⟨r, K, hr, hK, hballW, ?_⟩
  intro c hc
  exact ⟨by simpa only [Real.norm_eq_abs] using hFbound c hc, by
    change ‖D1 c‖ ≤ K * ‖c‖ ^ 2
    exact hD1bound c hc⟩

end GKEK.Internal.Examples.Std
