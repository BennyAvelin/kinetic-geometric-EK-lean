/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Power.ShSubsecFlatPowerChart
public import GeometricKineticEK.Helper.Examples.Power.ShSubsecFlatPowerChartTransport
public import GeometricKineticEK.Helper.Examples.Std.StdAbsolutePowerDerivatives
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow

/-! # Split estimate at a flat power saddle -/

@[expose] public section

namespace GKEK.Internal.Examples.Power

private lemma powerAbsRpowAddOne {m x : ℝ} (hm : 2 < m) :
    Real.rpow |x| (m - 2) * |x| = Real.rpow |x| (m - 1) := by
  have hxone : Real.rpow |x| (1 : ℝ) = |x| := Real.rpow_one _
  calc
    Real.rpow |x| (m - 2) * |x| =
        Real.rpow |x| (m - 2) * Real.rpow |x| 1 := by rw [hxone]
    _ = Real.rpow |x| ((m - 2) + 1) :=
      (Real.rpow_add_of_nonneg (abs_nonneg x) (by linarith) (by norm_num)).symm
    _ = Real.rpow |x| (m - 1) := by congr 1; ring

private lemma powerAbsRpowAddOne' {m x : ℝ} (hm : 2 < m) :
    |x| * Real.rpow |x| (m - 1) = Real.rpow |x| m := by
  have hxone : Real.rpow |x| (1 : ℝ) = |x| := Real.rpow_one _
  calc
    |x| * Real.rpow |x| (m - 1) =
        Real.rpow |x| 1 * Real.rpow |x| (m - 1) := by rw [hxone]
    _ = Real.rpow |x| (1 + (m - 1)) :=
      (Real.rpow_add_of_nonneg (abs_nonneg x) (by norm_num) (by linarith)).symm
    _ = Real.rpow |x| m := by congr 1; ring

private lemma powerAbsRpowDifferenceBound {m x y : ℝ} (hm : 2 < m) :
    |Real.rpow |x| m - Real.rpow |(x - y)| m| ≤
      m * Real.rpow 2 (m - 1) *
        (Real.rpow |x| (m - 1) * |y| + Real.rpow |y| m) := by
  let f : ℝ → ℝ := fun u => Real.rpow |u| m
  have hfcont : Continuous f := by
    dsimp [f]
    exact (Real.continuous_rpow_const (by linarith : 0 ≤ m)).comp continuous_abs
  have hsum : Real.rpow (|x| + |y|) (m - 1) ≤
      Real.rpow 2 (m - 1) *
        (Real.rpow |x| (m - 1) + Real.rpow |y| (m - 1)) := by
    let p := m - 1
    have hp : 0 ≤ p := by dsimp [p]; linarith
    have hmax : 0 ≤ max |x| |y| := le_trans (abs_nonneg x) (le_max_left _ _)
    have hsumle : |x| + |y| ≤ 2 * max |x| |y| := by
      calc
        |x| + |y| ≤ max |x| |y| + max |x| |y| :=
          add_le_add (le_max_left _ _) (le_max_right _ _)
        _ = 2 * max |x| |y| := by ring
    have hmaxpow : Real.rpow (max |x| |y|) p ≤
        Real.rpow |x| p + Real.rpow |y| p := by
      by_cases hxy : |x| ≤ |y|
      · rw [max_eq_right hxy]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) p)
      · rw [max_eq_left (le_of_not_ge hxy)]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg y) p)
    calc
      Real.rpow (|x| + |y|) p ≤ Real.rpow (2 * max |x| |y|) p :=
        Real.rpow_le_rpow (add_nonneg (abs_nonneg x) (abs_nonneg y)) hsumle hp
      _ = Real.rpow 2 p * Real.rpow (max |x| |y|) p :=
        Real.mul_rpow (by norm_num) hmax
      _ ≤ Real.rpow 2 p * (Real.rpow |x| p + Real.rpow |y| p) :=
        mul_le_mul_of_nonneg_left hmaxpow (Real.rpow_nonneg (by norm_num) p)
      _ = Real.rpow 2 (m - 1) *
          (Real.rpow |x| (m - 1) + Real.rpow |y| (m - 1)) := by rfl
  by_cases hy : y = 0
  · subst y
    simp [Real.zero_rpow (by linarith : m ≠ 0)]
  have hdiff : x ≠ x - y := by
    intro h
    apply hy
    linarith
  have hp : 0 ≤ m - 2 := by linarith
  have hmpos : 0 < m := by linarith
  have hderiv : ∀ u, HasDerivAt f
      (m * Real.rpow |u| (m - 2) * u) u := by
    intro u
    simpa only [f] using (GKEK.Internal.Examples.Std.absPowDerivatives hm).1
  have hderivBound : ∀ u, |u - x| ≤ |y| →
      |m * Real.rpow |u| (m - 2) * u| ≤ m * Real.rpow (|x| + |y|) (m - 1) := by
    intro u hu
    have huabs : |u| ≤ |x| + |y| := by
      calc
        |u| = |(u - x) + x| := by congr 1; ring
        _ ≤ |u - x| + |x| := abs_add_le _ _
        _ ≤ |y| + |x| := add_le_add hu le_rfl
        _ = |x| + |y| := by ring
    have hpow : Real.rpow |u| (m - 2) * |u| = Real.rpow |u| (m - 1) :=
      powerAbsRpowAddOne hm
    have hderAbs : |m * Real.rpow |u| (m - 2) * u| =
        m * Real.rpow |u| (m - 1) := by
      calc
        |m * Real.rpow |u| (m - 2) * u| =
            |m| * |Real.rpow |u| (m - 2)| * |u| := by rw [abs_mul, abs_mul]
        _ = m * (Real.rpow |u| (m - 2) * |u|) := by
          have hnonneg : 0 ≤ Real.rpow |u| (m - 2) :=
            Real.rpow_nonneg (abs_nonneg u) _
          rw [abs_of_pos hmpos, abs_of_nonneg hnonneg]
          ring
        _ = m * Real.rpow |u| (m - 1) := by rw [hpow]
    calc
      |m * Real.rpow |u| (m - 2) * u| = m * Real.rpow |u| (m - 1) := hderAbs
      _ ≤ m * Real.rpow (|x| + |y|) (m - 1) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt hmpos)
        exact Real.rpow_le_rpow (abs_nonneg u) huabs (by linarith)
  rcases lt_or_gt_of_ne hdiff with hxy | hyx
  · obtain ⟨c, hc, hmean⟩ := exists_hasDerivAt_eq_slope f
      (fun u => m * Real.rpow |u| (m - 2) * u) (a := x) (b := x - y)
      hxy hfcont.continuousOn
      (by intro u hu; exact hderiv u)
    have hcClose : |c - x| ≤ |y| := by
      have hyneg : y ≤ 0 := by linarith [hxy, hc.2]
      have hlo : -|y| ≤ c - x := by rw [abs_of_nonpos hyneg]; linarith [hc.1]
      have hhi : c - x ≤ |y| := by rw [abs_of_nonpos hyneg]; linarith [hc.2]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hcBound := hderivBound c hcClose
    have hden : (x - y) - x ≠ 0 := by linarith
    have hquot : f (x - y) - f x = ((x - y) - x) *
        (m * Real.rpow |c| (m - 2) * c) := by
      rw [hmean]
      field_simp
    have hdelta : |(x - y) - x| = |y| := by
      rw [show (x - y) - x = -y by ring, abs_neg]
    calc
      |f x - f (x - y)| = |(x - y) - x| *
          |m * Real.rpow |c| (m - 2) * c| := by
        rw [show f x - f (x - y) = -(f (x - y) - f x) by ring, hquot,
          abs_neg, abs_mul]
      _ ≤ |y| * (m * Real.rpow (|x| + |y|) (m - 1)) := by
        rw [hdelta]
        exact mul_le_mul_of_nonneg_left hcBound (abs_nonneg y)
      _ ≤ |y| * (m * (Real.rpow 2 (m - 1) *
          (Real.rpow |x| (m - 1) + Real.rpow |y| (m - 1)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum (le_of_lt hmpos)) (abs_nonneg y)
      _ = m * Real.rpow 2 (m - 1) *
          (Real.rpow |x| (m - 1) * |y| + Real.rpow |y| m) := by
        calc
          _ = m * Real.rpow 2 (m - 1) *
              (Real.rpow |x| (m - 1) * |y| + |y| * Real.rpow |y| (m - 1)) := by ring
          _ = _ := by rw [powerAbsRpowAddOne' hm]
  · obtain ⟨c, hc, hmean⟩ := exists_hasDerivAt_eq_slope f
      (fun u => m * Real.rpow |u| (m - 2) * u) (a := x - y) (b := x)
      hyx hfcont.continuousOn
      (by intro u hu; exact hderiv u)
    have hcClose : |c - x| ≤ |y| := by
      have hypos : 0 ≤ y := by linarith [hyx]
      have hlo : -|y| ≤ c - x := by rw [abs_of_nonneg hypos]; linarith [hc.1]
      have hhi : c - x ≤ |y| := by rw [abs_of_nonneg hypos]; linarith [hc.2]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hcBound := hderivBound c hcClose
    have hden : x - (x - y) ≠ 0 := by linarith
    have hquot : f x - f (x - y) = (x - (x - y)) *
        (m * Real.rpow |c| (m - 2) * c) := by
      rw [hmean]
      field_simp [hden]
    have hdelta : |x - (x - y)| = |y| := by
      rw [show x - (x - y) = y by ring]
    calc
      |f x - f (x - y)| = |x - (x - y)| *
          |m * Real.rpow |c| (m - 2) * c| := by rw [hquot, abs_mul]
      _ ≤ |y| * (m * Real.rpow (|x| + |y|) (m - 1)) := by
        rw [hdelta]
        exact mul_le_mul_of_nonneg_left hcBound (abs_nonneg y)
      _ ≤ |y| * (m * (Real.rpow 2 (m - 1) *
          (Real.rpow |x| (m - 1) + Real.rpow |y| (m - 1)))) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsum (le_of_lt hmpos)) (abs_nonneg y)
      _ = m * Real.rpow 2 (m - 1) *
          (Real.rpow |x| (m - 1) * |y| + Real.rpow |y| m) := by
        calc
          _ = m * Real.rpow 2 (m - 1) *
              (Real.rpow |x| (m - 1) * |y| + |y| * Real.rpow |y| (m - 1)) := by ring
          _ = _ := by rw [powerAbsRpowAddOne' hm]

private lemma powerSplitScalarBound {γ Λ m : ℝ} (hγ : 0 < γ) (hΛ : 0 < Λ)
    (hm : 2 < m) (s t : ℝ) :
    |Λ * Real.rpow (GKEK.psL γ / γ) m * Real.rpow |s| m -
        Λ * Real.rpow |(GKEK.psL γ / γ) * s -
          (1 / GKEK.psL γ) * t| m| ≤
      (Λ * m * Real.rpow 2 (m - 1) *
        (Real.rpow (GKEK.psL γ / γ) (m - 1) * (1 / GKEK.psL γ) +
          Real.rpow (1 / GKEK.psL γ) m)) *
        (Real.rpow |s| (m - 1) * |t| + Real.rpow |t| m) := by
  have hL : 0 < GKEK.psL γ := by
    dsimp [GKEK.psL]
    positivity
  let α := GKEK.psL γ / γ
  let β := 1 / GKEK.psL γ
  have hα : 0 < α := div_pos hL hγ
  have hβ : 0 < β := one_div_pos.mpr hL
  have hαscale : Real.rpow |α * s| m = Real.rpow α m * Real.rpow |s| m := by
    rw [abs_mul, abs_of_pos hα]
    exact Real.mul_rpow hα.le (abs_nonneg s)
  have hαscale' : Real.rpow |α * s| (m - 1) =
      Real.rpow α (m - 1) * Real.rpow |s| (m - 1) := by
    rw [abs_mul, abs_of_pos hα]
    exact Real.mul_rpow hα.le (abs_nonneg s)
  have hβabs : |β * t| = β * |t| := by rw [abs_mul, abs_of_pos hβ]
  have hβscale : Real.rpow |β * t| m = Real.rpow β m * Real.rpow |t| m := by
    rw [hβabs]
    exact Real.mul_rpow hβ.le (abs_nonneg t)
  have hbase :
      Λ * Real.rpow α m * Real.rpow |s| m -
          Λ * Real.rpow |α * s - β * t| m =
        Λ * (Real.rpow |α * s| m - Real.rpow |α * s - β * t| m) := by
    rw [hαscale]
    ring
  have hscalar := powerAbsRpowDifferenceBound (m := m) (x := α * s) (y := β * t) hm
  let A := Real.rpow α (m - 1) * β
  let B := Real.rpow β m
  let X := Real.rpow |s| (m - 1) * |t|
  let Y := Real.rpow |t| m
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hsumterms : A * X + B * Y ≤ (A + B) * (X + Y) := by
    have hcross : 0 ≤ A * Y + B * X :=
      add_nonneg (mul_nonneg hA hY) (mul_nonneg hB hX)
    nlinarith [hcross]
  have hcoef : 0 ≤ Λ * m * Real.rpow 2 (m - 1) :=
    mul_nonneg (mul_nonneg (le_of_lt hΛ) (le_of_lt (by linarith)))
      (Real.rpow_nonneg (by norm_num) _)
  calc
    |Λ * Real.rpow α m * Real.rpow |s| m -
        Λ * Real.rpow |α * s - β * t| m| =
      Λ * |Real.rpow |α * s| m - Real.rpow |α * s - β * t| m| := by
        rw [hbase, abs_mul, abs_of_pos hΛ]
    _ ≤ Λ * (m * Real.rpow 2 (m - 1) *
        (Real.rpow |α * s| (m - 1) * |β * t| + Real.rpow |β * t| m)) :=
      mul_le_mul_of_nonneg_left hscalar (le_of_lt hΛ)
    _ = Λ * (m * Real.rpow 2 (m - 1) * (A * X + B * Y)) := by
      rw [hαscale', hβscale, hβabs]
      dsimp [A, B, X, Y]
      ring
    _ ≤ Λ * (m * Real.rpow 2 (m - 1) * ((A + B) * (X + Y))) := by
      calc
        Λ * (m * Real.rpow 2 (m - 1) * (A * X + B * Y)) =
            (Λ * m * Real.rpow 2 (m - 1)) * (A * X + B * Y) := by ring
        _ ≤ (Λ * m * Real.rpow 2 (m - 1)) * ((A + B) * (X + Y)) :=
          mul_le_mul_of_nonneg_left hsumterms hcoef
        _ = Λ * (m * Real.rpow 2 (m - 1) * ((A + B) * (X + Y))) := by ring
    _ = _ := by
      dsimp [A, B, X, Y, α, β]
      ring

private lemma powerSplitProfileBound {m A c K s t g G : ℝ} (hm : 2 < m)
    (hA : 0 < A) (hc : 0 < c) (hK : 0 ≤ K)
    (hg0 : 0 ≤ g) (hG0 : 0 ≤ G) (_hgs : g < 4 / 5) (hGs : G < 1 / 5)
    (hgform : g = A * Real.rpow |s| m) (hGform : c * t ^ 2 ≤ G) :
    K * (Real.rpow |s| (m - 1) * |t| + Real.rpow |t| m) ≤
      K * ((Real.rpow A ((m - 1) / m))⁻¹ * (Real.sqrt c)⁻¹ +
        Real.rpow (Real.sqrt c)⁻¹ m) *
        (Real.rpow g (3 / 2 - 1 / m) + Real.rpow G (3 / 2 - 1 / m)) := by
  let p := (m - 1) / m
  let q := (1 : ℝ) / 2
  let r := 3 / 2 - 1 / m
  let P := r / p
  let Q := r / q
  let B := (Real.sqrt c)⁻¹
  let D := (Real.rpow A p)⁻¹ * B
  have hmpos : 0 < m := by linarith
  have hp : 0 < p := by
    dsimp [p]
    exact div_pos (by linarith) hmpos
  have hq : 0 < q := by norm_num [q]
  have hr : r = p + q := by
    dsimp [p, q, r]
    field_simp [ne_of_gt hmpos]
    ring
  have hrpos : 0 < r := by rw [hr]; positivity
  have hP : 1 < P := by
    dsimp [P]
    apply (lt_div_iff₀ hp).2
    rw [hr]
    linarith
  have hQ : 1 < Q := by
    dsimp [Q]
    apply (lt_div_iff₀ hq).2
    rw [hr]
    linarith
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    constructor
    · exact hP
    · dsimp [P, Q]
      field_simp [ne_of_gt hp, ne_of_gt hq]
      rw [hr]
  have hpowG : (Real.rpow g p) ^ P = Real.rpow g r := by
    have hmul : p * P = r := by
      dsimp [P]
      field_simp [ne_of_gt hp]
    calc
      (Real.rpow g p) ^ P = Real.rpow g (p * P) := (Real.rpow_mul hg0 p P).symm
      _ = Real.rpow g r := by rw [hmul]
  have hpowH : (Real.rpow G q) ^ Q = Real.rpow G r := by
    have hmul : q * Q = r := by
      dsimp [Q]
      field_simp [ne_of_gt hq]
    calc
      (Real.rpow G q) ^ Q = Real.rpow G (q * Q) := (Real.rpow_mul hG0 q Q).symm
      _ = Real.rpow G r := by rw [hmul]
  have hYoung := Real.young_inequality_of_nonneg
    (Real.rpow_nonneg hg0 p) (Real.rpow_nonneg hG0 q) hPQ
  have hyoung : Real.rpow g p * Real.rpow G q ≤ Real.rpow g r + Real.rpow G r := by
    calc
      Real.rpow g p * Real.rpow G q ≤
          (Real.rpow g p) ^ P / P + (Real.rpow G q) ^ Q / Q := hYoung
      _ = Real.rpow g r / P + Real.rpow G r / Q := by rw [hpowG, hpowH]
      _ ≤ Real.rpow g r + Real.rpow G r := by
        apply add_le_add
        · exact div_le_self (Real.rpow_nonneg hg0 r) (le_of_lt hP)
        · exact div_le_self (Real.rpow_nonneg hG0 r) (le_of_lt hQ)
  have hspow : Real.rpow g p = Real.rpow A p * Real.rpow |s| (m - 1) := by
    have hmul : m * p = m - 1 := by
      dsimp [p]
      field_simp [ne_of_gt hmpos]
    have hpow : Real.rpow (Real.rpow |s| m) p = Real.rpow |s| (m * p) :=
      (Real.rpow_mul (abs_nonneg s) m p).symm
    calc
      Real.rpow g p = Real.rpow (A * Real.rpow |s| m) p := by rw [hgform]
      _ = Real.rpow A p * Real.rpow (Real.rpow |s| m) p :=
        Real.mul_rpow (le_of_lt hA) (Real.rpow_nonneg (abs_nonneg s) m)
      _ = Real.rpow A p * Real.rpow |s| (m * p) := by
        rw [hpow]
      _ = Real.rpow A p * Real.rpow |s| (m - 1) := by rw [hmul]
  have hspow' : Real.rpow |s| (m - 1) =
      (Real.rpow A p)⁻¹ * Real.rpow g p := by
    rw [hspow]
    have hAp : 0 < Real.rpow A p := Real.rpow_pos_of_pos hA p
    field_simp [ne_of_gt hAp]
  have hroot : Real.sqrt c * |t| ≤ Real.sqrt G := by
    calc
      Real.sqrt c * |t| = Real.sqrt (c * t ^ 2) := by
        rw [Real.sqrt_mul (le_of_lt hc) (t ^ 2), Real.sqrt_sq_eq_abs]
      _ ≤ Real.sqrt G := Real.sqrt_le_sqrt hGform
  have hB : 0 < B := by
    dsimp [B]
    exact inv_pos.mpr (Real.sqrt_pos.2 hc)
  have ht : |t| ≤ B * Real.sqrt G := by
    calc
      |t| = B * (Real.sqrt c * |t|) := by
        dsimp [B]
        field_simp [(Real.sqrt_pos.2 hc).ne']
      _ ≤ B * Real.sqrt G := mul_le_mul_of_nonneg_left hroot (le_of_lt hB)
  have hD : 0 ≤ D := by
    dsimp [D]
    positivity
  have hfirst : Real.rpow |s| (m - 1) * |t| ≤
      D * (Real.rpow g p * Real.rpow G q) := by
    rw [hspow']
    calc
      (Real.rpow A p)⁻¹ * Real.rpow g p * |t| ≤
          (Real.rpow A p)⁻¹ * Real.rpow g p * (B * Real.sqrt G) :=
        mul_le_mul_of_nonneg_left ht
          (mul_nonneg (inv_nonneg.mpr (Real.rpow_pos_of_pos hA p).le)
            (Real.rpow_nonneg hg0 p))
      _ = D * (Real.rpow g p * Real.rpow G q) := by
        rw [Real.sqrt_eq_rpow]
        dsimp [D]
        ring
  have hsqrtpow : Real.rpow (Real.sqrt G) m = Real.rpow G (m / 2) := by
    have hsqrt : Real.sqrt G = Real.rpow G q := by
      simpa [q] using Real.sqrt_eq_rpow G
    calc
      Real.rpow (Real.sqrt G) m = Real.rpow (Real.rpow G q) m := by rw [hsqrt]
      _ = Real.rpow G (q * m) := (Real.rpow_mul hG0 q m).symm
      _ = Real.rpow G (m / 2) := by congr 1; dsimp [q]; ring
  have hpowT : Real.rpow |t| m ≤ Real.rpow B m * Real.rpow G (m / 2) := by
    calc
      Real.rpow |t| m ≤ Real.rpow (B * Real.sqrt G) m :=
        Real.rpow_le_rpow (abs_nonneg t) ht (by linarith)
      _ = Real.rpow B m * Real.rpow G (m / 2) := by
        calc
          _ = Real.rpow B m * Real.rpow (Real.sqrt G) m :=
            Real.mul_rpow hB.le (Real.sqrt_nonneg G)
          _ = _ := by rw [hsqrtpow]
  have hrm : r ≤ m / 2 := by
    have hnonneg : 0 ≤ ((m - 1) * (m - 2)) / (2 * m) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have heq : m / 2 - r = ((m - 1) * (m - 2)) / (2 * m) := by
      dsimp [r]
      field_simp [ne_of_gt hmpos]
      ring
    linarith
  have hGpow : Real.rpow G (m / 2) ≤ Real.rpow G r :=
    Real.rpow_le_rpow_of_exponent_ge' hG0 (by linarith [hGs]) (by positivity) hrm
  have hsecond : Real.rpow |t| m ≤ Real.rpow B m * Real.rpow G r := by
    exact hpowT.trans (mul_le_mul_of_nonneg_left hGpow (Real.rpow_nonneg hB.le m))
  have hfirst' : Real.rpow |s| (m - 1) * |t| ≤
      D * (Real.rpow g r + Real.rpow G r) := by
    exact hfirst.trans (mul_le_mul_of_nonneg_left hyoung hD)
  have hsum : Real.rpow |s| (m - 1) * |t| + Real.rpow |t| m ≤
      D * (Real.rpow g r + Real.rpow G r) + Real.rpow B m * Real.rpow G r :=
    add_le_add hfirst' hsecond
  have hfactor : D * (Real.rpow g r + Real.rpow G r) + Real.rpow B m * Real.rpow G r ≤
      (D + Real.rpow B m) * (Real.rpow g r + Real.rpow G r) := by
    have hBm : 0 ≤ Real.rpow B m := Real.rpow_nonneg hB.le m
    have hGle : Real.rpow G r ≤ Real.rpow g r + Real.rpow G r :=
      le_add_of_nonneg_left (Real.rpow_nonneg hg0 r)
    calc
      D * (Real.rpow g r + Real.rpow G r) + Real.rpow B m * Real.rpow G r ≤
          D * (Real.rpow g r + Real.rpow G r) +
            Real.rpow B m * (Real.rpow g r + Real.rpow G r) := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hGle hBm)
      _ = (D + Real.rpow B m) * (Real.rpow g r + Real.rpow G r) := by ring
  calc
    K * (Real.rpow |s| (m - 1) * |t| + Real.rpow |t| m) ≤
        K * (D * (Real.rpow g r + Real.rpow G r) + Real.rpow B m * Real.rpow G r) :=
      mul_le_mul_of_nonneg_left hsum hK
    _ ≤ K * ((D + Real.rpow B m) * (Real.rpow g r + Real.rpow G r)) :=
      mul_le_mul_of_nonneg_left hfactor hK
    _ = _ := by
      dsimp [D, B, p, r]
      ring
/-! The application of the scalar estimate to the supplied frozen chart. -/

/-- The split step in the proof of Corollary (cor:ek-power-saddle). The flat-power defect has a
global mean-value bound and, on a fixed small profile bridge, a bound by the separate powers of the
longitudinal and transverse profiles. -/
theorem powerSplit {d : ℕ} (hd0 : 0 < d) (U : GKEK.Pos d → ℝ)
    (γ Λ m Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) (hm : 2 < m)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUperp_nonneg : ∀ y, 0 ≤ Uperp y)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (O : Set (GKEK.Pos d)) (_hO : IsOpen O) (_hcenter : Ψ.symm 0 ∈ O)
    (_hloc : Set.EqOn U
      (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m +
        Uperp (WithLp.ofLp (Ψ q)).2) O)
    (hchart : GKEK.DiffChart γ
      (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
    let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
        Λ * |(GKEK.psL γ / γ) * s -
          (1 / GKEK.psL γ) *
            inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m
    ∃ rstar C : ℝ, 0 < rstar ∧ 0 ≤ C ∧
      (∀ s y, |R s y| ≤ C *
        (|s| ^ (m - 1) *
            |inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| +
          |inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m)) ∧
      ∀ s y, g s < 4 * rstar → G y < rstar →
        |R s y| ≤ C *
          (g s ^ (3 / 2 - 1 / m) + G y ^ (3 / 2 - 1 / m)) := by
  dsimp only
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ m Ψ Uperp E).2
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
      Λ * |(GKEK.psL γ / γ) * s -
        (1 / GKEK.psL γ) *
          inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m
  let α := GKEK.psL γ / γ
  let β := 1 / GKEK.psL γ
  let c := γ ^ 2 / (2 * GKEK.psL γ ^ 2)
  let A := Λ * Real.rpow α m
  let K := Λ * m * Real.rpow 2 (m - 1) *
    (Real.rpow α (m - 1) * β + Real.rpow β m)
  let B := (Real.sqrt c)⁻¹
  let C₁ := K *
    ((Real.rpow A ((m - 1) / m))⁻¹ * B + Real.rpow B m)
  let C := K + C₁
  have hL : 0 < GKEK.psL γ := by
    dsimp [GKEK.psL]
    positivity
  have hα : 0 < α := div_pos hL hγ
  have hβ : 0 < β := one_div_pos.mpr hL
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hKle : K ≤ C := by dsimp [C]; exact le_add_of_nonneg_right hC₁
  obtain ⟨E₀, P₀, _, _, _, Φ₀, _, F, htransport⟩ :=
    powerChartTransport hd0 γ hγ Λ m hΛ hm Ψ Uperp E P hchart
  have hE : ∀ y, E y = E₀ (F y) := htransport.2.1
  have hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = P₀ (WithLp.toLp 2 (s, F y)) :=
    htransport.2.2.1
  have hglobalK : ∀ s y, |R s y| ≤ K *
      (Real.rpow |s| (m - 1) *
          |inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| +
        Real.rpow |inner ℝ (E y)
          (GKEK.psTransverse γ (GKEK.psDir Ψ))| m) := by
    intro s y
    let t := inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))
    let z : GKEK.Phase d := GKEK.Phase.mk (Ψ.symm 0) 0
    let qfull := WithLp.ofLp (Ψ.linearIsometryEquiv
      ((z + P (WithLp.toLp 2 (s, y))).q - Ψ.symm 0))
    have hcoords0 := htransport.2.2.2.2.2.1 s (F y)
    rcases hcoords0 with ⟨hqfirst, _, _, _⟩
    have hcoord : qfull.1 = α * s - t / GKEK.psL γ := by
      simpa only [qfull, hE y, hP s y, t, z, α] using hqfirst
    have hcoord' : qfull.1 = α * s - β * t := by
      rw [hcoord]
      dsimp [β]
      ring
    have hRrepr : R s y = Λ * Real.rpow α m * Real.rpow |s| m -
        Λ * Real.rpow |qfull.1| m := by
      change Λ * Real.rpow α m * Real.rpow |s| m -
          Λ * Real.rpow |α * s - β * t| m =
        Λ * Real.rpow α m * Real.rpow |s| m - Λ * Real.rpow |qfull.1| m
      rw [← hcoord']
    have hscalar := powerSplitScalarBound hγ hΛ hm s t
    calc
      |R s y| = |Λ * Real.rpow α m * Real.rpow |s| m -
          Λ * Real.rpow |qfull.1| m| := congrArg abs hRrepr
      _ = |Λ * Real.rpow α m * Real.rpow |s| m -
          Λ * Real.rpow |α * s - β * t| m| := by rw [hcoord']
      _ ≤ K * (Real.rpow |s| (m - 1) * |t| + Real.rpow |t| m) := hscalar
  have hglobal : ∀ s y, |R s y| ≤ C *
      (Real.rpow |s| (m - 1) *
          |inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| +
        Real.rpow |inner ℝ (E y)
          (GKEK.psTransverse γ (GKEK.psDir Ψ))| m) := by
    intro s y
    have hpowS : 0 ≤ Real.rpow |s| (m - 1) :=
      Real.rpow_nonneg (abs_nonneg s) _
    have htrans : 0 ≤ |inner ℝ (E y)
        (GKEK.psTransverse γ (GKEK.psDir Ψ))| := abs_nonneg _
    have hpowT : 0 ≤ Real.rpow |inner ℝ (E y)
        (GKEK.psTransverse γ (GKEK.psDir Ψ))| m :=
      Real.rpow_nonneg htrans _
    have hbracket : 0 ≤ Real.rpow |s| (m - 1) *
        |inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| +
        Real.rpow |inner ℝ (E y)
          (GKEK.psTransverse γ (GKEK.psDir Ψ))| m :=
      add_nonneg (mul_nonneg hpowS htrans) hpowT
    exact (hglobalK s y).trans (mul_le_mul_of_nonneg_right hKle hbracket)
  refine ⟨1 / 5, C, by norm_num, hC, hglobal, ?_⟩
  intro s y hgs hGy
  let t := inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))
  let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2
  let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2
  have hgform : g s = A * Real.rpow |s| m := by rfl
  have hGform : G y = c * t ^ 2 + Uperp q' + ‖p'‖ ^ 2 / 2 := by rfl
  have hGbase : c * t ^ 2 ≤ G y := by
    rw [hGform]
    have hq' : 0 ≤ Uperp q' := hUperp_nonneg q'
    have hp' : 0 ≤ ‖p'‖ ^ 2 / 2 := by positivity
    linarith
  have hg0 : 0 ≤ g s := by
    rw [hgform]
    exact mul_nonneg (le_of_lt hA) (Real.rpow_nonneg (abs_nonneg s) m)
  have hG0 : 0 ≤ G y := (mul_nonneg (le_of_lt hc) (sq_nonneg t)).trans hGbase
  have hgs' : g s < 4 / 5 := by
    change (GKEK.psProfiles γ Λ m Ψ Uperp E).1 s < 4 / 5
    rw [show (4 / 5 : ℝ) = 4 * (1 / 5) by norm_num]
    exact hgs
  have hlocalK := powerSplitProfileBound hm hA hc hK hg0 hG0 hgs' hGy
    hgform hGbase
  have hsumPow : 0 ≤ Real.rpow (g s) (3 / 2 - 1 / m) +
      Real.rpow (G y) (3 / 2 - 1 / m) :=
    add_nonneg (Real.rpow_nonneg hg0 _) (Real.rpow_nonneg hG0 _)
  calc
    |R s y| ≤ K * (Real.rpow |s| (m - 1) * |t| + Real.rpow |t| m) :=
      hglobalK s y
    _ ≤ C₁ * (Real.rpow (g s) (3 / 2 - 1 / m) +
        Real.rpow (G y) (3 / 2 - 1 / m)) := hlocalK
    _ ≤ C * (Real.rpow (g s) (3 / 2 - 1 / m) +
        Real.rpow (G y) (3 / 2 - 1 / m)) := by
      apply mul_le_mul_of_nonneg_right
      · dsimp [C, C₁]
        exact le_add_of_nonneg_left hK
      · exact hsumPow

end GKEK.Internal.Examples.Power

end
