/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.cornerU

/-!
# Corner expansions at the two minima
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Corner

private abbrev cornerQa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
private abbrev cornerQb : GKEK.Pos 1 := EuclideanSpace.single 0 1
private abbrev cornerCoord (q : GKEK.Pos 1) : ℝ := WithLp.ofLp q 0

private lemma cornerCoord_add_single (q : GKEK.Pos 1) (y : ℝ) :
    cornerCoord (q + EuclideanSpace.single 0 y) = cornerCoord q + y := by
  simp [cornerCoord]

private lemma corner_dist_qa (q : GKEK.Pos 1) :
    dist q cornerQa = |cornerCoord q + 1| := by
  rw [dist_eq_norm]
  have h : q - cornerQa = EuclideanSpace.single 0 (cornerCoord q + 1) := by
    ext i
    fin_cases i
    simp [cornerQa, cornerCoord]
  rw [h]
  simp

private lemma corner_dist_qb (q : GKEK.Pos 1) :
    dist q cornerQb = |cornerCoord q - 1| := by
  rw [dist_eq_norm]
  have h : q - cornerQb = EuclideanSpace.single 0 (cornerCoord q - 1) := by
    ext i
    fin_cases i
    simp [cornerQb, cornerCoord]
  rw [h]
  simp

private lemma corner_repr_qa (q : GKEK.Pos 1) :
    q = cornerQa + EuclideanSpace.single 0 (cornerCoord q + 1) := by
  ext i
  fin_cases i
  simp [cornerQa, cornerCoord]

private lemma corner_repr_qb (q : GKEK.Pos 1) :
    q = cornerQb + EuclideanSpace.single 0 (cornerCoord q - 1) := by
  ext i
  fin_cases i
  simp [cornerQb, cornerCoord]

private lemma cornerU_coord (q : GKEK.Pos 1) :
    GKEK.cornerU q = |1 - cornerCoord q ^ 4| := rfl

private lemma cornerU_qa (y : ℝ) :
    GKEK.cornerU (cornerQa + EuclideanSpace.single 0 y) = |1 - (1 - y) ^ 4| := by
  rw [cornerU_coord, cornerCoord_add_single]
  have hqa : cornerCoord cornerQa = -1 := by simp [cornerQa, cornerCoord]
  rw [hqa]
  congr 1
  ring

private lemma cornerU_qb (y : ℝ) :
    GKEK.cornerU (cornerQb + EuclideanSpace.single 0 y) = |1 - (1 + y) ^ 4| := by
  rw [cornerU_coord, cornerCoord_add_single]
  have hqb : cornerCoord cornerQb = 1 := by simp [cornerQb, cornerCoord]
  rw [hqb]

private lemma cornerCoeff_qa (y : ℝ) (hy : |y| < 1) :
    |(-6 : ℝ) + 4 * y - y ^ 2| ≤ 11 := by
  have hy' := abs_lt.mp hy
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2_le : y ^ 2 ≤ 1 := by nlinarith [sq_abs y]
  apply abs_le.mpr
  constructor <;> nlinarith only [hy'.1, hy'.2, hy2, hy2_le]

private lemma cornerCoeff_qb (y : ℝ) (hy : |y| < 1) :
    |(-6 : ℝ) - 4 * y - y ^ 2| ≤ 11 := by
  have hy' := abs_lt.mp hy
  have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2_le : y ^ 2 ≤ 1 := by nlinarith [sq_abs y]
  apply abs_le.mpr
  constructor <;> nlinarith only [hy'.1, hy'.2, hy2, hy2_le]

private lemma cornerScalarExpansion_qa (y : ℝ) (hy : |y| < 1) :
    abs (|1 - (1 - y) ^ 4| - 4 * |y|) ≤ 11 * y ^ 2 := by
  have hpoly : 1 - (1 - y) ^ 4 - 4 * y = y ^ 2 * (-6 + 4 * y - y ^ 2) := by ring
  have hslope : |(4 : ℝ) * y| = 4 * |y| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc
    abs (|1 - (1 - y) ^ 4| - 4 * |y|) =
        abs (|1 - (1 - y) ^ 4| - |4 * y|) := by rw [hslope]
    _ ≤ |(1 - (1 - y) ^ 4) - 4 * y| := abs_abs_sub_abs_le_abs_sub _ _
    _ = y ^ 2 * |(-6 : ℝ) + 4 * y - y ^ 2| := by
      rw [hpoly, abs_mul, abs_of_nonneg (sq_nonneg y)]
    _ ≤ y ^ 2 * 11 := mul_le_mul_of_nonneg_left (cornerCoeff_qa y hy) (sq_nonneg y)
    _ = 11 * y ^ 2 := by ring

private lemma cornerScalarExpansion_qb (y : ℝ) (hy : |y| < 1) :
    abs (|1 - (1 + y) ^ 4| - 4 * |y|) ≤ 11 * y ^ 2 := by
  have hpoly : 1 - (1 + y) ^ 4 - (-4 * y) = y ^ 2 * (-6 - 4 * y - y ^ 2) := by ring
  have hslope : |(-4 : ℝ) * y| = 4 * |y| := by
    rw [abs_mul]
    norm_num
  calc
    abs (|1 - (1 + y) ^ 4| - 4 * |y|) =
        abs (|1 - (1 + y) ^ 4| - |(-4) * y|) := by rw [hslope]
    _ ≤ |(1 - (1 + y) ^ 4) - (-4 * y)| := abs_abs_sub_abs_le_abs_sub _ _
    _ = y ^ 2 * |(-6 : ℝ) - 4 * y - y ^ 2| := by
      rw [hpoly, abs_mul, abs_of_nonneg (sq_nonneg y)]
    _ ≤ y ^ 2 * 11 := mul_le_mul_of_nonneg_left (cornerCoeff_qb y hy) (sq_nonneg y)
    _ = 11 * y ^ 2 := by ring

private lemma cornerExpansion_qa (y : ℝ) (hy : |y| < 1) :
    abs (GKEK.cornerU (cornerQa + EuclideanSpace.single 0 y) - 4 * |y|) ≤ 11 * y ^ 2 := by
  rw [cornerU_qa]
  exact cornerScalarExpansion_qa y hy

private lemma cornerExpansion_qb (y : ℝ) (hy : |y| < 1) :
    abs (GKEK.cornerU (cornerQb + EuclideanSpace.single 0 y) - 4 * |y|) ≤ 11 * y ^ 2 := by
  rw [cornerU_qb]
  exact cornerScalarExpansion_qb y hy

private lemma corner_strict_qa :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : GKEK.Pos 1, dist q cornerQa < ρ → q ≠ cornerQa →
      GKEK.cornerU cornerQa < GKEK.cornerU q := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro q hdist hq
  let y : ℝ := cornerCoord q + 1
  have hrepr : q = cornerQa + EuclideanSpace.single 0 y := by
    simpa [y] using corner_repr_qa q
  have hyabs : |y| = dist q cornerQa := by
    rw [corner_dist_qa]
  have hylt : |y| < 1 / 8 := by rw [hyabs]; exact hdist
  have hyne : y ≠ 0 := by
    intro hy
    apply hq
    rw [hrepr, hy]
    simp [cornerQa]
  have hbound : abs (GKEK.cornerU q - 4 * |y|) ≤ 11 * y ^ 2 := by
    rw [hrepr]
    exact cornerExpansion_qa y (lt_trans hylt (by norm_num))
  have hpositive : 0 < 4 * |y| - 11 * y ^ 2 := by
    have hypos : 0 < |y| := abs_pos.mpr hyne
    nlinarith only [hypos, hylt, sq_abs y]
  have hlower : 4 * |y| - 11 * y ^ 2 ≤ GKEK.cornerU q := by
    have h := (abs_le.mp hbound).1
    linarith
  have hqa : GKEK.cornerU cornerQa = 0 := by norm_num [cornerU_coord, cornerQa, cornerCoord]
  rw [hqa]
  exact lt_of_lt_of_le hpositive hlower

private lemma corner_strict_qb :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : GKEK.Pos 1, dist q cornerQb < ρ → q ≠ cornerQb →
      GKEK.cornerU cornerQb < GKEK.cornerU q := by
  refine ⟨1 / 8, by norm_num, ?_⟩
  intro q hdist hq
  let y : ℝ := cornerCoord q - 1
  have hrepr : q = cornerQb + EuclideanSpace.single 0 y := by
    simpa [y] using corner_repr_qb q
  have hyabs : |y| = dist q cornerQb := by
    rw [corner_dist_qb]
  have hylt : |y| < 1 / 8 := by rw [hyabs]; exact hdist
  have hyne : y ≠ 0 := by
    intro hy
    apply hq
    rw [hrepr, hy]
    simp [cornerQb]
  have hbound : abs (GKEK.cornerU q - 4 * |y|) ≤ 11 * y ^ 2 := by
    rw [hrepr]
    exact cornerExpansion_qb y (lt_trans hylt (by norm_num))
  have hpositive : 0 < 4 * |y| - 11 * y ^ 2 := by
    have hypos : 0 < |y| := abs_pos.mpr hyne
    nlinarith only [hypos, hylt, sq_abs y]
  have hlower : 4 * |y| - 11 * y ^ 2 ≤ GKEK.cornerU q := by
    have h := (abs_le.mp hbound).1
    linarith
  have hqb : GKEK.cornerU cornerQb = 0 := by norm_num [cornerU_coord, cornerQb, cornerCoord]
  rw [hqb]
  exact lt_of_lt_of_le hpositive hlower

/-- Proves the minimum expansion step in the proof of Proposition (prop:ek-global-corner-example).
-/
theorem minimumExpansion :
    let qa : GKEK.Pos 1 := (EuclideanSpace.single 0 (-1))
    let qb : GKEK.Pos 1 := (EuclideanSpace.single 0 1)
    (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ y : ℝ,
      |y| < δ → abs (GKEK.cornerU (qa + EuclideanSpace.single 0 y) - 4 * |y|) ≤ C * y ^ 2) ∧
    (∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ y : ℝ,
      |y| < δ → abs (GKEK.cornerU (qb + EuclideanSpace.single 0 y) - 4 * |y|) ≤ C * y ^ 2) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ q : GKEK.Pos 1, dist q qa < ρ → q ≠ qa →
      GKEK.cornerU qa < GKEK.cornerU q) ∧
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ q : GKEK.Pos 1, dist q qb < ρ → q ≠ qb →
      GKEK.cornerU qb < GKEK.cornerU q) := by
  dsimp
  refine ⟨?_, ?_, corner_strict_qa, corner_strict_qb⟩
  · refine ⟨11, 1, by norm_num, by norm_num, ?_⟩
    intro y hy
    exact cornerExpansion_qa y hy
  · refine ⟨11, 1, by norm_num, by norm_num, ?_⟩
    intro y hy
    exact cornerExpansion_qb y hy

end GKEK.Internal.Examples.Corner
