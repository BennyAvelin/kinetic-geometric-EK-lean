/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.Standing

/-!
# Standing data for the global corner example

This module proves the standing assumptions for `U(q) = |1 - q^4|` on `ℝ¹`.
-/

@[expose] public section

open Filter Topology Set

namespace GKEK.Internal.Examples.Corner

private abbrev cornerCoord (q : GKEK.Pos 1) : ℝ := q.ofLp 0

private def cornerBase (q : GKEK.Pos 1) : ℝ := 1 - cornerCoord q ^ 4

private theorem cornerU_coord (q : GKEK.Pos 1) :
    GKEK.cornerU q = |1 - cornerCoord q ^ 4| := rfl

private theorem pow_four_strict {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a ^ 4 < b ^ 4 := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  have hsum : 0 < b + a := by linarith
  have hsquares : 0 < b ^ 2 + a ^ 2 := by
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    positivity
  have hfactor : b ^ 4 - a ^ 4 = (b - a) * (b + a) * (b ^ 2 + a ^ 2) := by ring
  rw [← sub_pos, hfactor]
  exact mul_pos (mul_pos (sub_pos.mpr hab) hsum) hsquares

private theorem cornerU_locallyLipschitz : LocallyLipschitz GKEK.cornerU := by
  let p : GKEK.Pos 1 →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hp : ContDiff ℝ 1 p := p.contDiff
  have hbase : ContDiff ℝ 1 (fun q : GKEK.Pos 1 => 1 - p q ^ 4) := by
    exact contDiff_const.sub (hp.pow 4)
  have hbaseLip : LocallyLipschitz (fun q : GKEK.Pos 1 => 1 - p q ^ 4) :=
    hbase.locallyLipschitz
  have habs : LocallyLipschitz (fun x : ℝ => |x|) := by
    have hnorm : LipschitzWith 1 (fun x : ℝ => ‖x‖) := lipschitzWith_one_norm
    have habs : LipschitzWith 1 (fun x : ℝ => |x|) := by
      simpa only [Real.norm_eq_abs] using hnorm
    exact habs.locallyLipschitz
  have heq : (fun q : GKEK.Pos 1 => |1 - p q ^ 4|) = GKEK.cornerU := by
    funext q
    simp [GKEK.cornerU, p]
  exact heq ▸ habs.comp hbaseLip

private theorem cornerU_translate (q : GKEK.Pos 1) (t : ℝ) :
    GKEK.cornerU (q + t • (EuclideanSpace.single 0 (1 : ℝ) : GKEK.Pos 1)) =
      |1 - (cornerCoord q + t) ^ 4| := by
  rw [cornerU_coord]
  simp [cornerCoord]

private theorem scalar_corner_lower_bound (x : ℝ) : x ^ 2 - 2 ≤ |1 - x ^ 4| := by
  by_cases hx : x ^ 4 ≤ 1
  · have hx2 : x ^ 2 ≤ 1 := by
      have hnonneg : 0 ≤ x ^ 2 := sq_nonneg x
      nlinarith only [hx, hnonneg]
    rw [abs_of_nonneg (sub_nonneg.mpr hx)]
    linarith only [hx, hx2]
  · have hx : 1 < x ^ 4 := lt_of_not_ge hx
    rw [abs_of_neg (by linarith)]
    have hsq : 0 ≤ (x ^ 2 - 1 / 2 : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hsq]

private theorem cornerU_deriv_abs_polynomial (x : ℝ) (hx : 1 - x ^ 4 ≠ 0) :
    deriv (fun t : ℝ => |1 - (x + t) ^ 4|) 0 =
      (SignType.sign (1 - x ^ 4) : ℝ) * (-(4 * x ^ 3)) := by
  have hshift : HasDerivAt (fun t : ℝ => x + t) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have hbase : HasDerivAt (fun t : ℝ => 1 - (x + t) ^ 4) (-(4 * x ^ 3)) 0 := by
    simpa using (hshift.pow 4).const_sub (1 : ℝ)
  change deriv ((fun y : ℝ => |y|) ∘ (fun t : ℝ => 1 - (x + t) ^ 4)) 0 = _
  have houter : DifferentiableAt ℝ (fun y : ℝ => |y|) (1 - (x + 0) ^ 4) := by
    simpa using (hasDerivAt_abs hx).differentiableAt
  rw [deriv_comp (0 : ℝ) houter hbase.differentiableAt]
  simp [deriv_abs, hbase.deriv]

private theorem cornerU_not_localMin_of_regular
    (q : GKEK.Pos 1) (hq0 : cornerCoord q ≠ 0)
    (hbase0 : cornerBase q ≠ 0) : ¬ IsLocalMin GKEK.cornerU q := by
  intro hmin
  let x := cornerCoord q
  let e : GKEK.Pos 1 := EuclideanSpace.single 0 1
  let γ : ℝ → GKEK.Pos 1 := fun t => q + t • e
  have hγ : ContinuousAt γ 0 := by fun_prop
  have hminAt : IsLocalMin GKEK.cornerU (γ 0) := by simpa [γ] using hmin
  have hminγ := hminAt.comp_continuous hγ
  have hminScalar : IsLocalMin (fun t : ℝ => |1 - (x + t) ^ 4|) 0 := by
    have hcurve : (GKEK.cornerU ∘ γ) = fun t : ℝ => |1 - (x + t) ^ 4| := by
      funext t
      simpa [γ, e, x] using cornerU_translate q t
    rw [hcurve] at hminγ
    exact hminγ
  have hx : x ≠ 0 := by simpa [x] using hq0
  have hbase : 1 - x ^ 4 ≠ 0 := by simpa [cornerBase, x] using hbase0
  have hderiv_zero : deriv (fun t : ℝ => |1 - (x + t) ^ 4|) 0 = 0 :=
    hminScalar.deriv_eq_zero
  rw [cornerU_deriv_abs_polynomial x hbase] at hderiv_zero
  have hsign : (SignType.sign (1 - x ^ 4) : ℝ) ≠ 0 := by
    have hsign0 : SignType.sign (1 - x ^ 4) ≠ 0 := sign_ne_zero.mpr hbase
    intro hs
    cases hcase : SignType.sign (1 - x ^ 4) <;> simp_all
  have hpow : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hcoeff : (4 : ℝ) * x ^ 3 ≠ 0 := mul_ne_zero (by norm_num) hpow
  exact (mul_ne_zero hsign (neg_ne_zero.mpr hcoeff)) hderiv_zero

private theorem cornerU_zero_not_localMin (q : GKEK.Pos 1) (hq : cornerCoord q = 0) :
    ¬ IsLocalMin GKEK.cornerU q := by
  intro hmin
  let e : GKEK.Pos 1 := EuclideanSpace.single 0 1
  let γ : ℝ → GKEK.Pos 1 := fun t => q + t • e
  have hγ : ContinuousAt γ 0 := by fun_prop
  have hminAt : IsLocalMin GKEK.cornerU (γ 0) := by simpa [γ] using hmin
  have hminγ := hminAt.comp_continuous hγ
  have hminScalar : IsLocalMin (fun t : ℝ => |1 - t ^ 4|) 0 := by
    have hcurve : (GKEK.cornerU ∘ γ) = fun t : ℝ => |1 - t ^ 4| := by
      funext t
      simpa [γ, e, hq] using cornerU_translate q t
    rw [hcurve] at hminγ
    exact hminγ
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, 1 ≤ |1 - t ^ 4| := by
    change ∀ᶠ t : ℝ in 𝓝 0, |1 - (0 : ℝ) ^ 4| ≤ |1 - t ^ 4| at hminScalar
    simpa using hminScalar
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  let t := min (ε / 2) (1 / 2)
  have ht0 : 0 < t := by
    dsimp [t]
    exact lt_min (by linarith) (by norm_num)
  have htε : t < ε := by
    dsimp [t]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ht1 : t < 1 := by
    dsimp [t]
    exact lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht4 : t ^ 4 < 1 := by
    simpa using pow_four_strict (le_of_lt ht0) ht1
  have hnear := hball (y := t) (by simpa [Real.dist_eq, abs_of_pos ht0] using htε)
  have ht4pos : 0 < t ^ 4 := pow_pos ht0 4
  have hless : |1 - t ^ 4| < 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht4.le)]
    linarith [ht4pos]
  exact (not_lt_of_ge hnear) hless

private theorem cornerU_nonneg (q : GKEK.Pos 1) : 0 ≤ GKEK.cornerU q :=
  abs_nonneg _

private theorem cornerCoord_eq_single (q : GKEK.Pos 1) :
    EuclideanSpace.single 0 (cornerCoord q) = q := by
  ext i
  fin_cases i
  simp [cornerCoord]

/-- Proves the standing assumptions for the global corner example (the standing step in the proof of
Proposition (prop:ek-global-corner-example)). -/
theorem standing :
    let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
    GKEK.Standing GKEK.cornerU qa qb := by
  dsimp
  refine ⟨cornerU_locallyLipschitz, cornerU_nonneg, ?_, ?_, ?_⟩
  · refine ⟨1, by norm_num, 2, ?_⟩
    intro q
    have hnorm : ‖q‖ ^ 2 = cornerCoord q ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
    simpa [cornerU_coord] using scalar_corner_lower_bound (cornerCoord q)
  · intro h
    have hcoord := congrArg (fun q : GKEK.Pos 1 => q.ofLp 0) h
    norm_num [cornerCoord] at hcoord
  · ext q
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hq
      by_cases hzero : cornerCoord q = 0
      · exact False.elim ((cornerU_zero_not_localMin q hzero) hq)
      · by_cases hbase : cornerBase q = 0
        · have hfour : cornerCoord q ^ 4 = 1 := by
            change 1 - cornerCoord q ^ 4 = 0 at hbase
            linarith
          have hfour' : (cornerCoord q ^ 2) ^ 2 = 1 := by
            calc
              (cornerCoord q ^ 2) ^ 2 = cornerCoord q ^ 4 := by ring
              _ = 1 := hfour
          have hsquare : cornerCoord q ^ 2 = 1 := by
            rcases (sq_eq_one_iff).mp hfour' with h | h
            · exact h
            · have hn : 0 ≤ cornerCoord q ^ 2 := sq_nonneg _
              linarith
          rcases (sq_eq_one_iff).mp hsquare with hcoord | hcoord
          · right
            rw [← cornerCoord_eq_single q, hcoord]
          · left
            rw [← cornerCoord_eq_single q, hcoord]
        · exact False.elim (cornerU_not_localMin_of_regular q hzero hbase hq)
    · intro hq
      rcases hq with hq | hq
      · subst q
        have hval : GKEK.cornerU (EuclideanSpace.single 0 (-1)) = 0 := by
          norm_num [GKEK.cornerU]
        change ∀ᶠ x : GKEK.Pos 1 in 𝓝 (EuclideanSpace.single 0 (-1)),
          GKEK.cornerU (EuclideanSpace.single 0 (-1)) ≤ GKEK.cornerU x
        simpa [hval] using Filter.Eventually.of_forall cornerU_nonneg
      · subst q
        have hval : GKEK.cornerU (EuclideanSpace.single 0 1) = 0 := by
          norm_num [GKEK.cornerU]
        change ∀ᶠ x : GKEK.Pos 1 in 𝓝 (EuclideanSpace.single 0 1),
          GKEK.cornerU (EuclideanSpace.single 0 1) ≤ GKEK.cornerU x
        simpa [hval] using Filter.Eventually.of_forall cornerU_nonneg

end GKEK.Internal.Examples.Corner

end
