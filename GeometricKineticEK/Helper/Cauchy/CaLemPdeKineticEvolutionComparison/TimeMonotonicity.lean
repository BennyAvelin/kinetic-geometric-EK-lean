/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.Analysis.Distribution.DuBoisReymond

/-!
# Time monotonicity from a distributional inequality
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the closed-strip
version of the distributional time-monotonicity argument. -/
theorem comparisonTimeMonotonicity (T : ℝ) (hT : 0 < T) (E : ℝ → ℝ)
    (hE : ContinuousOn E (Icc 0 T))
    (hweak : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) → 0 ≤ ∫ t, deriv η t * E t) :
    MonotoneOn (fun t => -E t) (Icc 0 T) := by
  have hweakNeg : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) → ∫ t, deriv η t * (-E t) ≤ 0 := by
    intro η hη hηsupport hηnonneg
    calc
      ∫ t, deriv η t * (-E t) = ∫ t, -(deriv η t * E t) := by
        congr 1
        funext t
        ring
      _ = -(∫ t, deriv η t * E t) := by rw [← integral_neg]
      _ ≤ 0 := neg_nonpos.mpr (hweak η hη hηsupport hηnonneg)
  have hmonoOpen : MonotoneOn (fun t => -E t) (Ioo 0 T) :=
    (hE.neg.mono Ioo_subset_Icc_self).monotoneOn_of_integral_deriv_mul_nonpos hweakNeg
  let a : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have haLim : Tendsto a atTop (𝓝 0) := by
    dsimp [a]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have haPos (n : ℕ) : 0 < a n := by
    dsimp [a]
    positivity
  have haLtOne (n : ℕ) : a n < 1 := by
    dsimp [a]
    have hn : 1 < (n : ℝ) + 2 := by
      exact_mod_cast Nat.one_lt_succ_succ n
    simpa using one_div_lt_one_div_of_lt (show (0 : ℝ) < 1 by norm_num) hn
  intro x hx y hy hxy
  let xApprox : ℕ → ℝ := fun n => (1 - a n) * x + a n * (T / 2)
  let yApprox : ℕ → ℝ := fun n => (1 - a n) * y + a n * (T / 2)
  have hxApproxInterior (n : ℕ) : xApprox n ∈ Ioo 0 T := by
    have hleft : 0 ≤ (1 - a n) * x :=
      mul_nonneg (by linarith [haLtOne n]) hx.1
    have hcenter : 0 < a n * (T / 2) := mul_pos (haPos n) (by linarith)
    have hgap : 0 < (1 - a n) * (T - x) + a n * (T / 2) := by
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [haLtOne n]) (sub_nonneg.mpr hx.2))
        (mul_pos (haPos n) (by linarith))
    constructor
    · dsimp [xApprox]
      linarith
    · have hgapEq : T - xApprox n = (1 - a n) * (T - x) + a n * (T / 2) := by
        dsimp [xApprox]
        ring
      rw [← sub_pos]
      rw [hgapEq]
      exact hgap
  have hyApproxInterior (n : ℕ) : yApprox n ∈ Ioo 0 T := by
    have hleft : 0 ≤ (1 - a n) * y :=
      mul_nonneg (by linarith [haLtOne n]) hy.1
    have hcenter : 0 < a n * (T / 2) := mul_pos (haPos n) (by linarith)
    have hgap : 0 < (1 - a n) * (T - y) + a n * (T / 2) := by
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (by linarith [haLtOne n]) (sub_nonneg.mpr hy.2))
        (mul_pos (haPos n) (by linarith))
    constructor
    · dsimp [yApprox]
      linarith
    · have hgapEq : T - yApprox n = (1 - a n) * (T - y) + a n * (T / 2) := by
        dsimp [yApprox]
        ring
      rw [← sub_pos]
      rw [hgapEq]
      exact hgap
  have hApproxOrder (n : ℕ) : xApprox n ≤ yApprox n := by
    dsimp [xApprox, yApprox]
    have hfac : 0 ≤ 1 - a n := sub_nonneg.mpr (haLtOne n).le
    exact add_le_add_left (mul_le_mul_of_nonneg_left hxy hfac) _
  have hxApproxTendsto : Tendsto xApprox atTop (𝓝 x) := by
    have hlim : Tendsto (fun n => x + a n * (T / 2 - x)) atTop (𝓝 x) := by
      simpa using tendsto_const_nhds.add (haLim.mul_const (T / 2 - x))
    have heq : xApprox = fun n => x + a n * (T / 2 - x) := by
      funext n
      dsimp [xApprox]
      ring
    rw [heq]
    exact hlim
  have hyApproxTendsto : Tendsto yApprox atTop (𝓝 y) := by
    have hlim : Tendsto (fun n => y + a n * (T / 2 - y)) atTop (𝓝 y) := by
      simpa using tendsto_const_nhds.add (haLim.mul_const (T / 2 - y))
    have heq : yApprox = fun n => y + a n * (T / 2 - y) := by
      funext n
      dsimp [yApprox]
      ring
    rw [heq]
    exact hlim
  have hxApproxWithin : Tendsto xApprox atTop (𝓝[Icc 0 T] x) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hxApproxTendsto, Filter.Eventually.of_forall fun n =>
        ⟨(hxApproxInterior n).1.le, (hxApproxInterior n).2.le⟩⟩
  have hyApproxWithin : Tendsto yApprox atTop (𝓝[Icc 0 T] y) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hyApproxTendsto, Filter.Eventually.of_forall fun n =>
        ⟨(hyApproxInterior n).1.le, (hyApproxInterior n).2.le⟩⟩
  have hlimx : Tendsto (fun n => -E (xApprox n)) atTop (𝓝 (-E x)) := by
    change Tendsto ((fun t : ℝ => -E t) ∘ xApprox) atTop
      (𝓝 ((fun t : ℝ => -E t) x))
    exact (hE.neg.continuousWithinAt hx).tendsto.comp hxApproxWithin
  have hlimy : Tendsto (fun n => -E (yApprox n)) atTop (𝓝 (-E y)) := by
    change Tendsto ((fun t : ℝ => -E t) ∘ yApprox) atTop
      (𝓝 ((fun t : ℝ => -E t) y))
    exact (hE.neg.continuousWithinAt hy).tendsto.comp hyApproxWithin
  exact le_of_tendsto_of_tendsto hlimx hlimy
    (Filter.Eventually.of_forall fun n => hmonoOpen (hxApproxInterior n)
      (hyApproxInterior n) (hApproxOrder n))

end GKEK.Internal.Cauchy
