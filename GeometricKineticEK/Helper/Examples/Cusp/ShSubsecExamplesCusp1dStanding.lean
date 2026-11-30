/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.cusp1dU

/-!
# Standing assumptions for the one-dimensional cusp example

This file verifies the standing hypotheses for `U(q) = (|q|-1)^2` on `ℝ¹`.
-/

@[expose] public section

open Filter Topology Set

namespace GKEK.Internal.Examples.Cusp

private abbrev cusp1dCoord (q : GKEK.Pos 1) : ℝ := q.ofLp 0

private theorem cusp1dU_coord (q : GKEK.Pos 1) :
    GKEK.cusp1dU q = (|cusp1dCoord q| - 1) ^ 2 := rfl

private theorem cusp1dCoord_single (q : GKEK.Pos 1) :
    EuclideanSpace.single 0 (cusp1dCoord q) = q := by
  ext i
  fin_cases i
  simp [cusp1dCoord]

private theorem cusp1dU_locallyLipschitz : LocallyLipschitz GKEK.cusp1dU := by
  let p : GKEK.Pos 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ContDiff ℝ 1 p := p.contDiff
  have hpLip : LocallyLipschitz p := hp.locallyLipschitz
  have habs : LocallyLipschitz (fun x : ℝ => |x|) := by
    have hnorm : LipschitzWith 1 (fun x : ℝ => ‖x‖) := lipschitzWith_one_norm
    have habs : LipschitzWith 1 (fun x : ℝ => |x|) := by
      simpa only [Real.norm_eq_abs] using hnorm
    exact habs.locallyLipschitz
  have habsP : LocallyLipschitz (fun q : GKEK.Pos 1 => |p q|) := by
    exact habs.comp hpLip
  have hconst : LocallyLipschitz (fun _ : GKEK.Pos 1 => (1 : ℝ)) :=
    LocallyLipschitz.const 1
  have hbase : LocallyLipschitz (fun q : GKEK.Pos 1 => |p q| - 1) :=
    habsP.sub hconst
  have hsquareSc : LocallyLipschitz (fun x : ℝ => x ^ 2) := by
    have hpow : ContDiff ℝ 1 (fun x : ℝ => x ^ 2) := contDiff_id.pow 2
    exact hpow.locallyLipschitz
  have hsquare : LocallyLipschitz (fun q : GKEK.Pos 1 => (|p q| - 1) ^ 2) := by
    convert hsquareSc.comp hbase using 1
    funext q
    rfl
  change LocallyLipschitz (fun q : GKEK.Pos 1 => (|cusp1dCoord q| - 1) ^ 2)
  convert hsquare using 1
  funext q
  rfl

private theorem cusp1dU_nonneg (q : GKEK.Pos 1) : 0 ≤ GKEK.cusp1dU q := by
  rw [cusp1dU_coord]
  exact sq_nonneg _

private theorem cusp1dU_norm_sq (q : GKEK.Pos 1) :
    ‖q‖ ^ 2 = cusp1dCoord q ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private theorem cusp1dU_confinement :
    ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ q : GKEK.Pos 1,
      c * ‖q‖ ^ 2 - C ≤ GKEK.cusp1dU q := by
  refine ⟨1 / 2, by norm_num, 1, ?_⟩
  intro q
  rw [cusp1dU_norm_sq, cusp1dU_coord]
  have habs : |cusp1dCoord q| ^ 2 = cusp1dCoord q ^ 2 := sq_abs _
  nlinarith only [habs, sq_nonneg (|cusp1dCoord q| - 2)]

private theorem cusp1dU_ne :
    (EuclideanSpace.single 0 (-1 : ℝ) : GKEK.Pos 1) ≠ EuclideanSpace.single 0 1 := by
  intro h
  have hc := congrArg cusp1dCoord h
  norm_num [cusp1dCoord] at hc

private theorem cusp1dU_not_localMin_of_abs_coord_ne_one (q : GKEK.Pos 1)
    (hne : |cusp1dCoord q| ≠ 1) : ¬ IsLocalMin GKEK.cusp1dU q := by
  intro hmin
  have hevent : ∀ᶠ y : GKEK.Pos 1 in 𝓝 q, GKEK.cusp1dU q ≤ GKEK.cusp1dU y := hmin
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let x := cusp1dCoord q
  have hxsmall : |x| < 1 ∨ 1 < |x| := lt_or_gt_of_ne hne
  rcases hxsmall with hxsmall | hxlarge
  · let d := min (ε / 2) ((1 - |x|) / 2)
    have hd : 0 < d := by
      dsimp [d]
      exact lt_min (by linarith) (by linarith)
    have hdε : d < ε := by
      dsimp [d]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hgap : d ≤ (1 - |x|) / 2 := min_le_right _ _
    have hmag : |x| + d < 1 := by linarith
    by_cases hx : x < 0
    · let y : GKEK.Pos 1 := q - EuclideanSpace.single 0 d
      have hdist : dist y q = d := by
        simp [y, Real.norm_eq_abs, abs_of_pos hd]
      have hycoord : cusp1dCoord y = x - d := by
        simp [y, x, cusp1dCoord]
      have hyneg : x - d < 0 := by linarith
      have hyabs : |x - d| = |x| + d := by
        rw [abs_of_neg hx, abs_of_neg hyneg]
        ring
      have hfactor : (|x| - 1) ^ 2 - (|x| + d - 1) ^ 2 =
          d * (2 * (1 - |x|) - d) := by ring
      have hfactorpos : 0 < 2 * (1 - |x|) - d := by linarith
      have hless : GKEK.cusp1dU y < GKEK.cusp1dU q := by
        rw [cusp1dU_coord, cusp1dU_coord, hycoord, hyabs]
        rw [← sub_pos, hfactor]
        exact mul_pos hd hfactorpos
      have hnear : GKEK.cusp1dU q ≤ GKEK.cusp1dU y := by
        apply hball
        rw [hdist]
        exact hdε
      exact (not_lt_of_ge hnear) hless
    · have hx : 0 ≤ x := le_of_not_gt hx
      let y : GKEK.Pos 1 := q + EuclideanSpace.single 0 d
      have hdist : dist y q = d := by
        simp [y, Real.norm_eq_abs, abs_of_pos hd]
      have hycoord : cusp1dCoord y = x + d := by
        simp [y, x, cusp1dCoord]
      have hyabs : |x + d| = |x| + d := by
        rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x + d)]
      have hfactor : (|x| - 1) ^ 2 - (|x| + d - 1) ^ 2 =
          d * (2 * (1 - |x|) - d) := by ring
      have hfactorpos : 0 < 2 * (1 - |x|) - d := by linarith
      have hless : GKEK.cusp1dU y < GKEK.cusp1dU q := by
        rw [cusp1dU_coord, cusp1dU_coord, hycoord, hyabs]
        rw [← sub_pos, hfactor]
        exact mul_pos hd hfactorpos
      have hnear : GKEK.cusp1dU q ≤ GKEK.cusp1dU y := by
        apply hball
        rw [hdist]
        exact hdε
      exact (not_lt_of_ge hnear) hless
  · let d := min (ε / 2) ((|x| - 1) / 2)
    have hd : 0 < d := by
      dsimp [d]
      exact lt_min (by linarith) (by linarith)
    have hdε : d < ε := by
      dsimp [d]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hgap : d ≤ (|x| - 1) / 2 := min_le_right _ _
    have hmag : 1 < |x| - d := by linarith
    by_cases hx : x < 0
    · let y : GKEK.Pos 1 := q + EuclideanSpace.single 0 d
      have hdist : dist y q = d := by
        simp [y, Real.norm_eq_abs, abs_of_pos hd]
      have hycoord : cusp1dCoord y = x + d := by
        simp [y, x, cusp1dCoord]
      have hxabs : |x| = -x := abs_of_neg hx
      rw [hxabs] at hmag
      have hyneg : x + d < 0 := by linarith
      have hyabs : |x + d| = |x| - d := by
        rw [abs_of_neg hyneg, abs_of_neg hx]
        linarith
      have hfactor : (|x| - 1) ^ 2 - (|x| - d - 1) ^ 2 =
          d * (2 * |x| - d - 2) := by ring
      have hfactorpos : 0 < 2 * |x| - d - 2 := by linarith [hmag]
      have hless : GKEK.cusp1dU y < GKEK.cusp1dU q := by
        rw [cusp1dU_coord, cusp1dU_coord, hycoord, hyabs]
        rw [← sub_pos, hfactor]
        exact mul_pos hd hfactorpos
      have hnear : GKEK.cusp1dU q ≤ GKEK.cusp1dU y := by
        apply hball
        rw [hdist]
        exact hdε
      exact (not_lt_of_ge hnear) hless
    · have hx : 0 ≤ x := le_of_not_gt hx
      let y : GKEK.Pos 1 := q - EuclideanSpace.single 0 d
      have hdist : dist y q = d := by
        simp [y, Real.norm_eq_abs, abs_of_pos hd]
      have hycoord : cusp1dCoord y = x - d := by
        simp [y, x, cusp1dCoord]
      have hypos : 0 < x - d := by
        have hxabs : |x| = x := abs_of_nonneg hx
        rw [hxabs] at hmag
        linarith
      have hyabs : |x - d| = |x| - d := by
        rw [abs_of_pos hypos, abs_of_nonneg hx]
      have hfactor : (|x| - 1) ^ 2 - (|x| - d - 1) ^ 2 =
          d * (2 * |x| - d - 2) := by ring
      have hfactorpos : 0 < 2 * |x| - d - 2 := by linarith [hmag]
      have hless : GKEK.cusp1dU y < GKEK.cusp1dU q := by
        rw [cusp1dU_coord, cusp1dU_coord, hycoord, hyabs]
        rw [← sub_pos, hfactor]
        exact mul_pos hd hfactorpos
      have hnear : GKEK.cusp1dU q ≤ GKEK.cusp1dU y := by
        apply hball
        rw [hdist]
        exact hdε
      exact (not_lt_of_ge hnear) hless

private theorem cusp1dU_value_at_marked_points :
    GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ) : GKEK.Pos 1) = 0 ∧
    GKEK.cusp1dU (EuclideanSpace.single 0 (1 : ℝ) : GKEK.Pos 1) = 0 := by
  constructor <;> simp [GKEK.cusp1dU]

/-- Section (sh:subsec:examples): the fixed one-dimensional cusp potential satisfies the standing
assumptions, with its two non-strict local minima at `-1` and `1`. -/
theorem cusp1dStanding :
    GKEK.Standing GKEK.cusp1dU
      (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 (1 : ℝ)) := by
  refine ⟨cusp1dU_locallyLipschitz, cusp1dU_nonneg, cusp1dU_confinement, cusp1dU_ne, ?_⟩
  ext q
  constructor
  · intro hq
    have habs : |cusp1dCoord q| = 1 := by
      by_contra hne
      exact (cusp1dU_not_localMin_of_abs_coord_ne_one q hne) hq
    have hsquare : cusp1dCoord q ^ 2 = 1 := by
      have habs' : |cusp1dCoord q| = |(1 : ℝ)| := by simpa using habs
      have hmul := (abs_eq_iff_mul_self_eq.mp habs')
      nlinarith only [hmul]
    rcases (sq_eq_one_iff).mp hsquare with hcoord | hcoord
    · have hq' : q = EuclideanSpace.single 0 (1 : ℝ) := by
        rw [← cusp1dCoord_single q, hcoord]
      exact Or.inr hq'
    · have hq' : q = EuclideanSpace.single 0 (-1 : ℝ) := by
        rw [← cusp1dCoord_single q, hcoord]
      exact Or.inl hq'
  · intro hq
    rcases hq with hq | hq
    · subst q
      rcases cusp1dU_value_at_marked_points with ⟨hval, _⟩
      change ∀ᶠ x : GKEK.Pos 1 in 𝓝 (EuclideanSpace.single 0 (-1 : ℝ)),
        GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) ≤ GKEK.cusp1dU x
      simpa [hval] using Filter.Eventually.of_forall cusp1dU_nonneg
    · subst q
      rcases cusp1dU_value_at_marked_points with ⟨_, hval⟩
      change ∀ᶠ x : GKEK.Pos 1 in 𝓝 (EuclideanSpace.single 0 (1 : ℝ)),
        GKEK.cusp1dU (EuclideanSpace.single 0 (1 : ℝ)) ≤ GKEK.cusp1dU x
      simpa [hval] using Filter.Eventually.of_forall cusp1dU_nonneg

end GKEK.Internal.Examples.Cusp

end
