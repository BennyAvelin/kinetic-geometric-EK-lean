/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleSplit

/-! # Quantitative defect bounds at a flat power saddle -/

@[expose] public section

set_option linter.style.longLine false

namespace GKEK.Internal.Examples.Power

open Set

private lemma powerDefectRpowSum {p x y : ℝ} (hp : 0 ≤ p)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.rpow (x + y) p ≤ Real.rpow 2 p * (Real.rpow x p + Real.rpow y p) := by
  have hsum : x + y ≤ 2 * max x y := by
    calc
      x + y ≤ max x y + max x y := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max x y := by ring
  have hmax : 0 ≤ max x y := le_trans hx (le_max_left _ _)
  have hmaxpow : Real.rpow (max x y) p ≤ Real.rpow x p + Real.rpow y p := by
    by_cases hxy : x ≤ y
    · rw [max_eq_right hxy]
      exact le_add_of_nonneg_left (Real.rpow_nonneg hx p)
    · rw [max_eq_left (le_of_not_ge hxy)]
      exact le_add_of_nonneg_right (Real.rpow_nonneg hy p)
  calc
    Real.rpow (x + y) p ≤ Real.rpow (2 * max x y) p :=
      Real.rpow_le_rpow (add_nonneg hx hy) hsum hp
    _ = Real.rpow 2 p * Real.rpow (max x y) p :=
      Real.mul_rpow (by norm_num) hmax
    _ ≤ Real.rpow 2 p * (Real.rpow x p + Real.rpow y p) :=
      mul_le_mul_of_nonneg_left hmaxpow (Real.rpow_nonneg (by norm_num) p)

private lemma powerDefectSignedPowerDifference {m x y : ℝ} (hm : 2 < m) :
    |Real.rpow |x| (m - 2) * x - Real.rpow |x - y| (m - 2) * (x - y)| ≤
      |y| * ((m - 1) * Real.rpow 2 (m - 2) *
        (Real.rpow |x| (m - 2) + Real.rpow |y| (m - 2))) := by
  let f : ℝ → ℝ := fun u => Real.rpow |u| (m - 2) * u
  have hp : 0 ≤ m - 2 := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hfcont : Continuous f := by
    dsimp [f]
    exact (Real.continuous_rpow_const hp).comp continuous_abs |>.mul continuous_id
  have hfderiv : ∀ u, HasDerivAt f ((m - 1) * Real.rpow |u| (m - 2)) u := by
    intro u
    simpa only [f] using
      (GKEK.Internal.Examples.Std.absPowDerivatives hm).2
  by_cases hy : y = 0
  · subst y
    simp [Real.zero_rpow (by linarith : m - 2 ≠ 0)]
  have hne : x ≠ x - y := by intro h; apply hy; linarith
  have hderivBound : ∀ u, |u - x| ≤ |y| →
      |(m - 1) * Real.rpow |u| (m - 2)| ≤
        (m - 1) * Real.rpow 2 (m - 2) *
          (Real.rpow |x| (m - 2) + Real.rpow |y| (m - 2)) := by
    intro u hu
    have huabs : |u| ≤ |x| + |y| := by
      calc
        |u| = |(u - x) + x| := by congr 1; ring
        _ ≤ |u - x| + |x| := abs_add_le _ _
        _ ≤ |y| + |x| := add_le_add hu le_rfl
        _ = |x| + |y| := by ring
    have hsum := powerDefectRpowSum hp (abs_nonneg x) (abs_nonneg y)
    calc
      |(m - 1) * Real.rpow |u| (m - 2)| =
          (m - 1) * Real.rpow |u| (m - 2) := by
        apply abs_of_nonneg
        exact mul_nonneg hm1.le (Real.rpow_nonneg (abs_nonneg u) _)
      _ ≤ (m - 1) * Real.rpow (|x| + |y|) (m - 2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg u) huabs hp) hm1.le
      _ ≤ (m - 1) * (Real.rpow 2 (m - 2) *
          (Real.rpow |x| (m - 2) + Real.rpow |y| (m - 2))) :=
        mul_le_mul_of_nonneg_left hsum hm1.le
      _ = _ := by ring
  by_cases hypos : 0 < y
  · obtain ⟨c, hc, hmean⟩ := exists_hasDerivAt_eq_slope f
      (fun u => (m - 1) * Real.rpow |u| (m - 2)) (a := x - y) (b := x)
      (by linarith) hfcont.continuousOn (by intro u hu; exact hfderiv u)
    have hcClose : |c - x| ≤ |y| := by
      have hlo : -|y| ≤ c - x := by rw [abs_of_pos hypos]; linarith [hc.1]
      have hhi : c - x ≤ |y| := by rw [abs_of_pos hypos]; linarith [hc.2]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hcB := hderivBound c hcClose
    have hquot : f x - f (x - y) = y * ((m - 1) * Real.rpow |c| (m - 2)) := by
      have hden : x - (x - y) = y := by ring
      rw [hden] at hmean
      calc
        f x - f (x - y) = (f x - f (x - y)) / y * y := by
          field_simp [ne_of_gt hypos]
        _ = y * ((m - 1) * Real.rpow |c| (m - 2)) := by
          rw [← hmean]
          field_simp [ne_of_gt hypos]
    calc
      |f x - f (x - y)| = |y| * |(m - 1) * Real.rpow |c| (m - 2)| := by
        rw [hquot, abs_mul, abs_of_pos hypos]
      _ ≤ |y| * ((m - 1) * Real.rpow 2 (m - 2) *
          (Real.rpow |x| (m - 2) + Real.rpow |y| (m - 2))) :=
        mul_le_mul_of_nonneg_left hcB (abs_nonneg y)
  · have hyneg : y < 0 := lt_of_le_of_ne (le_of_not_gt hypos) hy
    obtain ⟨c, hc, hmean⟩ := exists_hasDerivAt_eq_slope f
      (fun u => (m - 1) * Real.rpow |u| (m - 2)) (a := x) (b := x - y)
      (by linarith) hfcont.continuousOn (by intro u hu; exact hfderiv u)
    have hcClose : |c - x| ≤ |y| := by
      have hlo : -|y| ≤ c - x := by rw [abs_of_neg hyneg]; linarith [hc.1]
      have hhi : c - x ≤ |y| := by rw [abs_of_neg hyneg]; linarith [hc.2]
      exact abs_le.mpr ⟨hlo, hhi⟩
    have hcB := hderivBound c hcClose
    have hquot : f x - f (x - y) = y * ((m - 1) * Real.rpow |c| (m - 2)) := by
      have hden : x - y - x = -y := by ring
      rw [hden] at hmean
      calc
        f x - f (x - y) = y * ((f (x - y) - f x) / (-(y))) := by
          field_simp [ne_of_gt (neg_pos.mpr hyneg)]
          ring
        _ = y * ((m - 1) * Real.rpow |c| (m - 2)) := by rw [← hmean]
    calc
      |f x - f (x - y)| = |y| * |(m - 1) * Real.rpow |c| (m - 2)| := by
        rw [hquot, abs_mul, abs_of_neg hyneg]
      _ ≤ |y| * ((m - 1) * Real.rpow 2 (m - 2) *
          (Real.rpow |x| (m - 2) + Real.rpow |y| (m - 2))) :=
        mul_le_mul_of_nonneg_left hcB (abs_nonneg y)

private lemma powerDefectDerivativeBound {α β Λ m s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hΛ : 0 < Λ) (hm : 2 < m) :
    |deriv (fun u : ℝ =>
      Λ * Real.rpow α m * Real.rpow |u| m - Λ * Real.rpow |α * u - β * t| m) s| ≤
      (Λ * m * α * (m - 1) * Real.rpow 2 (m - 2) *
        (Real.rpow α (m - 2) * β + Real.rpow β (m - 1))) *
        (Real.rpow |s| (m - 2) * |t| + Real.rpow |t| (m - 1)) := by
  let f : ℝ → ℝ := fun u => Real.rpow |u| m
  have hscale : ∀ u, Real.rpow |α * u| m =
      Real.rpow α m * Real.rpow |u| m := by
    intro u
    rw [abs_mul, abs_of_pos hα]
    exact Real.mul_rpow hα.le (abs_nonneg u)
  have hlin : HasDerivAt (fun u : ℝ => α * u) α s :=
    hasDerivAt_const_mul α
  have harg : HasDerivAt (fun u : ℝ => α * u - β * t) α s := by
    simpa only using hlin.sub_const (β * t)
  have hfirst : HasDerivAt (fun u : ℝ => f (α * u))
      (m * Real.rpow |α * s| (m - 2) * (α * s) * α) s := by
    have h := (GKEK.Internal.Examples.Std.absPowDerivatives (m := m) hm).1.comp s hlin
    exact h
  have hsecond : HasDerivAt (fun u : ℝ => f (α * u - β * t))
      (m * Real.rpow |α * s - β * t| (m - 2) * (α * s - β * t) * α) s := by
    have h := (GKEK.Internal.Examples.Std.absPowDerivatives (m := m) hm).1.comp s harg
    exact h
  have hfun : (fun u : ℝ =>
      Λ * Real.rpow α m * Real.rpow |u| m - Λ * Real.rpow |α * u - β * t| m) =
      fun u => Λ * f (α * u) - Λ * f (α * u - β * t) := by
    funext u
    dsimp [f]
    calc
      Λ * Real.rpow α m * Real.rpow |u| m -
          Λ * Real.rpow |α * u - β * t| m =
        Λ * (Real.rpow α m * Real.rpow |u| m) -
          Λ * Real.rpow |α * u - β * t| m := by ring
      _ = Λ * Real.rpow |α * u| m - Λ * Real.rpow |α * u - β * t| m := by
        rw [← hscale u]
  have hfull : HasDerivAt
      ((fun u : ℝ => Λ * f (α * u)) - (fun u : ℝ => Λ * f (α * u - β * t)))
      (Λ * (m * Real.rpow |α * s| (m - 2) * (α * s) * α) -
        Λ * (m * Real.rpow |α * s - β * t| (m - 2) * (α * s - β * t) * α)) s :=
    (hfirst.const_mul Λ).sub (hsecond.const_mul Λ)
  have hbaseFormula := hfull.deriv
  have hformula : deriv (fun u : ℝ =>
      Λ * Real.rpow α m * Real.rpow |u| m - Λ * Real.rpow |α * u - β * t| m) s =
      Λ * (m * Real.rpow |α * s| (m - 2) * (α * s) * α -
        m * Real.rpow |α * s - β * t| (m - 2) * (α * s - β * t) * α) := by
    rw [hfun]
    change deriv ((fun u : ℝ => Λ * f (α * u)) -
      (fun u : ℝ => Λ * f (α * u - β * t))) s = _
    calc
      deriv (fun u : ℝ => Λ * f (α * u) - Λ * f (α * u - β * t)) s =
          Λ * (m * Real.rpow |α * s| (m - 2) * (α * s) * α) -
            Λ * (m * Real.rpow |α * s - β * t| (m - 2) * (α * s - β * t) * α) := by
        exact hbaseFormula
      _ = Λ * (m * Real.rpow |α * s| (m - 2) * (α * s) * α -
          m * Real.rpow |α * s - β * t| (m - 2) * (α * s - β * t) * α) := by ring
  let x := α * s
  let y := β * t
  let p := m - 2
  have hxpow : Real.rpow |x| p = Real.rpow α p * Real.rpow |s| p := by
    dsimp [x, p]
    rw [abs_mul, abs_of_pos hα]
    exact Real.mul_rpow hα.le (abs_nonneg s)
  have hypow : |y| = β * |t| := by
    dsimp [y]
    rw [abs_mul, abs_of_pos hβ]
  have hypow' : Real.rpow |y| p = Real.rpow β p * Real.rpow |t| p := by
    rw [hypow]
    exact Real.mul_rpow hβ.le (abs_nonneg t)
  have hdiff := powerDefectSignedPowerDifference (m := m) (x := x) (y := y) hm
  have hcoeff : 0 ≤ Λ * m * α := by positivity
  have hbound : |deriv (fun u : ℝ =>
      Λ * Real.rpow α m * Real.rpow |u| m - Λ * Real.rpow |α * u - β * t| m) s| ≤
      (Λ * m * α) *
        (|y| * ((m - 1) * Real.rpow 2 p *
          (Real.rpow |x| p + Real.rpow |y| p))) := by
    rw [hformula]
    have heq : Λ * (m * Real.rpow |x| p * x * α -
          m * Real.rpow |x - y| p * (x - y) * α) =
        (Λ * m * α) *
          (Real.rpow |x| p * x - Real.rpow |x - y| p * (x - y)) := by ring
    rw [heq]
    calc
      |(Λ * m * α) *
          (Real.rpow |x| p * x - Real.rpow |x - y| p * (x - y))| =
          (Λ * m * α) *
            |Real.rpow |x| p * x - Real.rpow |x - y| p * (x - y)| := by
        rw [abs_mul, abs_of_nonneg hcoeff]
      _ ≤ (Λ * m * α) *
          (|y| * ((m - 1) * Real.rpow 2 p *
            (Real.rpow |x| p + Real.rpow |y| p))) :=
        mul_le_mul_of_nonneg_left hdiff hcoeff
  have hscaled :
      |y| * ((m - 1) * Real.rpow 2 p *
        (Real.rpow |x| p + Real.rpow |y| p)) ≤
        ((m - 1) * Real.rpow 2 p *
          (Real.rpow α p * β + Real.rpow β (m - 1))) *
          (Real.rpow |s| p * |t| + Real.rpow |t| (m - 1)) := by
    rw [hxpow, hypow']
    rw [hypow]
    have hpplus : p + 1 = m - 1 := by dsimp [p]; ring
    have htadd : Real.rpow |t| p * |t| = Real.rpow |t| (m - 1) := by
      calc
        Real.rpow |t| p * |t| =
            Real.rpow |t| p * Real.rpow |t| 1 := by
          congr 1
          exact (Real.rpow_one _).symm
        _ = Real.rpow |t| (p + 1) :=
          (Real.rpow_add_of_nonneg (abs_nonneg t) (by linarith [hm])
            (by norm_num : 0 ≤ (1 : ℝ))).symm
        _ = Real.rpow |t| (m - 1) := by rw [hpplus]
    have hbetapow : Real.rpow β p * β = Real.rpow β (m - 1) := by
      calc
        Real.rpow β p * β = Real.rpow β p * Real.rpow β 1 := by
          congr 1
          exact (Real.rpow_one _).symm
        _ = Real.rpow β (p + 1) :=
          (Real.rpow_add_of_nonneg hβ.le (by linarith [hm])
            (by norm_num : 0 ≤ (1 : ℝ))).symm
        _ = Real.rpow β (m - 1) := by rw [hpplus]
    have hscaled' : β * |t| * ((m - 1) * Real.rpow 2 p *
        (Real.rpow α p * Real.rpow |s| p + Real.rpow β p * Real.rpow |t| p)) ≤
        ((m - 1) * Real.rpow 2 p *
          (Real.rpow α p * β + Real.rpow β (m - 1))) *
          (Real.rpow |s| p * |t| + Real.rpow |t| (m - 1)) := by
      let D := (m - 1) * Real.rpow 2 p
      let a := Real.rpow α p * β
      let b := Real.rpow β (m - 1)
      let u := Real.rpow |s| p * |t|
      let v := Real.rpow |t| (m - 1)
      have hD : 0 ≤ D := by
        dsimp [D]
        exact mul_nonneg (by linarith : 0 ≤ m - 1)
          (Real.rpow_nonneg (by norm_num : 0 ≤ (2 : ℝ)) p)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hu : 0 ≤ u := by dsimp [u]; positivity
      have hv : 0 ≤ v := by dsimp [v]; positivity
      have hcross : 0 ≤ a * v + b * u :=
        add_nonneg (mul_nonneg ha hv) (mul_nonneg hb hu)
      calc
        β * |t| * ((m - 1) * Real.rpow 2 p *
            (Real.rpow α p * Real.rpow |s| p + Real.rpow β p * Real.rpow |t| p)) =
            D * (a * u + (Real.rpow β p * β) * (Real.rpow |t| p * |t|)) := by
          dsimp [D, a, u]
          ring
        _ = D * (a * u + b * v) := by
          rw [hbetapow, htadd]
        _ ≤ D * ((a + b) * (u + v)) :=
          mul_le_mul_of_nonneg_left (by nlinarith only [hcross]) hD
        _ = _ := by dsimp [D, a, b, u, v]; ring
    exact hscaled'
  calc
    _ ≤ (Λ * m * α) *
        (((m - 1) * Real.rpow 2 p *
          (Real.rpow α p * β + Real.rpow β (m - 1))) *
          (Real.rpow |s| p * |t| + Real.rpow |t| (m - 1))) :=
      le_trans hbound (mul_le_mul_of_nonneg_left hscaled hcoeff)
    _ = _ := by dsimp [p]; ring

private lemma powerDefectRpowAdd {p m t : ℝ} (hp : 0 ≤ p)
    (hpm : p + 2 = m) :
    Real.rpow |t| p * t ^ 2 = Real.rpow |t| m := by
  calc
    Real.rpow |t| p * t ^ 2 = Real.rpow |t| p * Real.rpow |t| 2 := by
      have ht2 : t ^ 2 = Real.rpow |t| (2 : ℝ) := by
        calc
          t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          _ = Real.rpow |t| (2 : ℝ) := (Real.rpow_two |t|).symm
      rw [ht2]
    _ = Real.rpow |t| (p + 2) :=
      (Real.rpow_add_of_nonneg (abs_nonneg t) hp (by norm_num)).symm
    _ = Real.rpow |t| m := by rw [hpm]

private lemma powerDefectQuadraticAbsorb {K c X t : ℝ} (hc : 0 < c) :
    K * X * |t| ≤ c / 4 * t ^ 2 + K ^ 2 / c * X ^ 2 := by
  have hsq : 0 ≤ (K * X - c / 2 * |t|) ^ 2 := sq_nonneg _
  have hmul : c * (K * X * |t|) ≤ c ^ 2 / 4 * t ^ 2 + K ^ 2 * X ^ 2 := by
    nlinarith only [hsq, sq_abs t]
  have heq : c / 4 * t ^ 2 + K ^ 2 / c * X ^ 2 =
      (c ^ 2 / 4 * t ^ 2 + K ^ 2 * X ^ 2) / c := by
    field_simp [ne_of_gt hc]
  rw [heq]
  apply (le_div_iff₀ hc).2
  convert hmul using 1; ring

private lemma powerDefectLongitudinalPower {m κ s : ℝ} (hm : 2 < m)
    (hκ : κ = 2 - 2 / m) :
    Real.rpow |s| (m - 1) ^ 2 = Real.rpow |s| (m * κ) := by
  have hmpos : m ≠ 0 := ne_of_gt (by linarith : 0 < m)
  calc
    Real.rpow |s| (m - 1) ^ 2 =
        Real.rpow |s| (m - 1) * Real.rpow |s| (m - 1) := by ring
    _ = Real.rpow |s| ((m - 1) + (m - 1)) :=
      (Real.rpow_add_of_nonneg (abs_nonneg s) (by linarith) (by linarith)).symm
    _ = Real.rpow |s| (m * κ) := by
      congr 1
      rw [hκ]
      field_simp [hmpos]
      ring

private lemma powerDefectTransverseRootBound {c G t : ℝ} (hc : 0 < c)
    (hct : c * t ^ 2 ≤ G) (_hG : 0 ≤ G) :
    |t| ≤ (Real.sqrt c)⁻¹ * Real.sqrt G := by
  have hroot : Real.sqrt c * |t| = Real.sqrt (c * t ^ 2) := by
    rw [Real.sqrt_mul hc.le (t ^ 2), Real.sqrt_sq_eq_abs]
  have hrootle : Real.sqrt (c * t ^ 2) ≤ Real.sqrt G := Real.sqrt_le_sqrt hct
  have hsqrtc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  calc
    |t| = (Real.sqrt c)⁻¹ * (Real.sqrt c * |t|) := by
      field_simp [ne_of_gt hsqrtc]
    _ ≤ (Real.sqrt c)⁻¹ * Real.sqrt G :=
      mul_le_mul_of_nonneg_left (by simpa [hroot] using hrootle) (inv_nonneg.mpr hsqrtc.le)

private lemma powerDefectTransversePowerBound {c G t m : ℝ} (hc : 0 < c)
    (hct : c * t ^ 2 ≤ G) (_hG : 0 ≤ G) (hm : 2 < m) :
    Real.rpow |t| (m - 1) ≤ Real.rpow (Real.sqrt c)⁻¹ (m - 1) *
      Real.rpow G ((m - 1) / 2) := by
  have hp : 0 ≤ m - 1 := by linarith
  have hb : 0 ≤ (Real.sqrt c)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg c)
  have hroot := powerDefectTransverseRootBound hc hct _hG
  have hsqrt : Real.sqrt G = Real.rpow G (1 / 2) := by
    simpa using (Real.sqrt_eq_rpow G)
  have hmul : Real.rpow ((Real.sqrt c)⁻¹ * Real.sqrt G) (m - 1) =
      Real.rpow (Real.sqrt c)⁻¹ (m - 1) * Real.rpow G ((m - 1) / 2) := by
    calc
      Real.rpow ((Real.sqrt c)⁻¹ * Real.sqrt G) (m - 1) =
          Real.rpow (Real.sqrt c)⁻¹ (m - 1) * Real.rpow (Real.sqrt G) (m - 1) :=
        Real.mul_rpow hb (Real.sqrt_nonneg G)
      _ = Real.rpow (Real.sqrt c)⁻¹ (m - 1) *
          Real.rpow (Real.rpow G (1 / 2)) (m - 1) := by rw [hsqrt]
      _ = Real.rpow (Real.sqrt c)⁻¹ (m - 1) *
          Real.rpow G ((1 / 2) * (m - 1)) := by
        congr 1
        exact (Real.rpow_mul _hG (1 / 2) (m - 1)).symm
      _ = _ := by congr 2; ring
  calc
    Real.rpow |t| (m - 1) ≤
        Real.rpow ((Real.sqrt c)⁻¹ * Real.sqrt G) (m - 1) :=
      Real.rpow_le_rpow (abs_nonneg t) hroot hp
    _ = Real.rpow (Real.sqrt c)⁻¹ (m - 1) *
        Real.rpow G ((m - 1) / 2) := hmul

private lemma powerDefectLongitudinalProfilePower {A κ m s g : ℝ}
    (hA : 0 < A) (hm : 2 < m) (hκ : κ = 2 - 2 / m)
    (hg : g = A * Real.rpow |s| m) :
    Real.rpow |s| (m - 1) ^ 2 =
      (Real.rpow A κ)⁻¹ * Real.rpow g κ := by
  have hκnonneg : 0 ≤ κ := by
    rw [hκ]
    have hmpos : 0 < m := by linarith
    have hfrac : 2 / m < 1 := (div_lt_iff₀ hmpos).2 (by linarith)
    linarith
  have hAκ : 0 < Real.rpow A κ := Real.rpow_pos_of_pos hA κ
  have hpow := powerDefectLongitudinalPower (s := s) hm hκ
  have hrewrite : Real.rpow g κ = Real.rpow A κ *
      Real.rpow |s| (m * κ) := by
    rw [hg]
    calc
      Real.rpow (A * Real.rpow |s| m) κ =
          Real.rpow A κ * Real.rpow (Real.rpow |s| m) κ :=
        Real.mul_rpow hA.le (Real.rpow_nonneg (abs_nonneg s) m)
      _ = Real.rpow A κ * Real.rpow |s| (m * κ) := by
        congr 1
        exact (Real.rpow_mul (abs_nonneg s) m κ).symm
  rw [hpow]
  calc
    Real.rpow |s| (m * κ) = (Real.rpow A κ)⁻¹ *
        (Real.rpow A κ * Real.rpow |s| (m * κ)) := by
      field_simp [ne_of_gt hAκ]
    _ = (Real.rpow A κ)⁻¹ * Real.rpow g κ := by rw [← hrewrite]

/-- The defect bounds step in the proof of Corollary (cor:ek-power-saddle): the fixed power-saddle
bridge has a remainder lower bound and a longitudinal derivative bound. -/
theorem powerDefectBounds {d : ℕ} (hd0 : 0 < d) (U : GKEK.Pos d → ℝ)
    (γ Λ m Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) (hm : 2 < m)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUperp_nonneg : ∀ y, 0 ≤ Uperp y)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (O : Set (GKEK.Pos d)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U
      (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m +
        Uperp (WithLp.ofLp (Ψ q)).2) O)
    (hchart : GKEK.DiffChart γ
      (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let g := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
    let G := (GKEK.psProfiles γ Λ m Ψ Uperp E).2
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
        Λ * |(GKEK.psL γ / γ) * s - (1 / GKEK.psL γ) *
          inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m
    ∃ rstar ϑ C : ℝ, 0 < rstar ∧ ϑ ∈ Set.Ioo 0 1 ∧ 0 ≤ C ∧
      ∀ s y, g s < 4 * rstar → G y < rstar →
        R s y ≥ -ϑ * G y - C * g s ^ (2 - 2 / m) ∧
          |deriv (fun s' => R s' y) s| ≤
            C * (|s| ^ (m - 2) * Real.sqrt (G y) + G y ^ ((m - 1) / 2)) := by
  dsimp only
  let g : ℝ → ℝ := (GKEK.psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (GKEK.psProfiles γ Λ m Ψ Uperp E).2
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    Λ * (GKEK.psL γ / γ) ^ m * |s| ^ m -
      Λ * |(GKEK.psL γ / γ) * s - (1 / GKEK.psL γ) *
        inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))| ^ m
  obtain ⟨r₀, K, hr₀, hK, hglobal, _⟩ :=
    GKEK.Internal.Examples.Power.powerSplit hd0 U γ Λ m Hs hγ hΛ hm Ψ Uperp
      hUperp_nonneg E P O hO hcenter hloc hchart
  have hL : 0 < GKEK.psL γ := by
    dsimp [GKEK.psL]
    positivity
  let α := GKEK.psL γ / γ
  let β := 1 / GKEK.psL γ
  let c := γ ^ 2 / (2 * GKEK.psL γ ^ 2)
  let A := Λ * Real.rpow α m
  have hα : 0 < α := div_pos hL hγ
  have hβ : 0 < β := one_div_pos.mpr hL
  have hc : 0 < c := by dsimp [c]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  let κ := 2 - 2 / m
  have hκ : κ = 2 - 2 / m := rfl
  have hp : 0 < m - 2 := by linarith
  let b := c / (4 * (K + 1))
  let q := Real.rpow b (1 / (m - 2))
  let rstar := min (r₀ / 2) (c * q ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos hb _
  have hrstar : 0 < rstar := by
    dsimp [rstar]
    exact lt_min (by linarith) (mul_pos hc (sq_pos_of_pos hq))
  let Klow := K ^ 2 / c * (Real.rpow A κ)⁻¹
  let Kder := Λ * m * α * (m - 1) * Real.rpow 2 (m - 2) *
    (Real.rpow α (m - 2) * β + Real.rpow β (m - 1))
  let B := (Real.sqrt c)⁻¹
  let Cder := Kder * (B + Real.rpow B (m - 1))
  let C := Klow + Cder
  have hAκ : 0 < Real.rpow A κ := Real.rpow_pos_of_pos hA κ
  have hKlow : 0 ≤ Klow := by dsimp [Klow]; positivity
  have hαpow : 0 ≤ Real.rpow α (m - 2) := Real.rpow_nonneg hα.le _
  have hβpow : 0 ≤ Real.rpow β (m - 1) := Real.rpow_nonneg hβ.le _
  have htwopow : 0 ≤ Real.rpow 2 (m - 2) := Real.rpow_nonneg (by norm_num) _
  have hmnonneg : 0 ≤ m := by linarith
  have hm1nonneg : 0 ≤ m - 1 := by linarith
  have hKder : 0 ≤ Kder := by
    dsimp [Kder]
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hCder : 0 ≤ Cder := by dsimp [Cder]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨rstar, 1 / 2, C, hrstar, ?_, hC, ?_⟩
  · norm_num
  · intro s y _hgs hGy
    let t := inner ℝ (E y) (GKEK.psTransverse γ (GKEK.psDir Ψ))
    let q' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2
    let p' := (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2
    have hGform : G y = c * t ^ 2 + Uperp q' + ‖p'‖ ^ 2 / 2 := by
      rfl
    have hct : c * t ^ 2 ≤ G y := by
      rw [hGform]
      have hq' : 0 ≤ Uperp q' := hUperp_nonneg q'
      have hp' : 0 ≤ ‖p'‖ ^ 2 / 2 := by positivity
      linarith
    have hGnonneg : 0 ≤ G y := (mul_nonneg hc.le (sq_nonneg t)).trans hct
    have hrle : rstar ≤ c * q ^ 2 := min_le_right _ _
    have htsq : t ^ 2 < q ^ 2 := by
      have hsmall : c * t ^ 2 < c * q ^ 2 :=
        lt_of_le_of_lt hct (lt_of_lt_of_le hGy hrle)
      nlinarith only [hsmall, hc]
    have htq : |t| < q := by
      have hta : 0 ≤ |t| := abs_nonneg t
      nlinarith only [htsq, hta, hq, sq_abs t]
    have hqpow : Real.rpow q (m - 2) = b := by
      dsimp [q]
      calc
        Real.rpow (Real.rpow b (1 / (m - 2))) (m - 2) =
            Real.rpow b ((1 / (m - 2)) * (m - 2)) :=
          (Real.rpow_mul hb.le _ _).symm
        _ = b := by
          rw [div_mul_cancel₀ 1 hp.ne']
          exact Real.rpow_one b
    have htlow : Real.rpow |t| (m - 2) ≤ b := by
      calc
        Real.rpow |t| (m - 2) ≤ Real.rpow q (m - 2) :=
          Real.rpow_le_rpow (abs_nonneg t) htq.le hp.le
        _ = b := hqpow
    have hKfrac : K * Real.rpow |t| (m - 2) ≤ c / 4 := by
      have hfrac : K / (K + 1) ≤ 1 := by
        apply (div_le_iff₀ (by linarith : 0 < K + 1)).2
        nlinarith only [hK]
      calc
        K * Real.rpow |t| (m - 2) ≤ K * b := mul_le_mul_of_nonneg_left htlow hK
        _ = c / 4 * (K / (K + 1)) := by
          dsimp [b]
          field_simp [ne_of_gt (by linarith : 0 < K + 1)]
        _ ≤ c / 4 := by
          simpa only [mul_one] using
            (mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ c / 4))
    have htadd : Real.rpow |t| (m - 2) * t ^ 2 = Real.rpow |t| m :=
      powerDefectRpowAdd (by linarith) (by ring)
    have hsmallR : K * Real.rpow |t| m ≤ c / 4 * t ^ 2 := by
      rw [← htadd]
      calc
        K * (Real.rpow |t| (m - 2) * t ^ 2) =
            (K * Real.rpow |t| (m - 2)) * t ^ 2 := by ring
        _ ≤ c / 4 * t ^ 2 := mul_le_mul_of_nonneg_right hKfrac (sq_nonneg t)
    let X := Real.rpow |s| (m - 1)
    have hquad := powerDefectQuadraticAbsorb (K := K) (c := c) (X := X) (t := t) hc
    have hgform : g s = A * Real.rpow |s| m := by rfl
    have hXg : X ^ 2 = (Real.rpow A κ)⁻¹ * Real.rpow (g s) κ := by
      dsimp [X]
      exact powerDefectLongitudinalProfilePower hA hm hκ hgform
    have hKbound : |R s y| ≤ K *
        (X * |t| + Real.rpow |t| m) := by
      simpa [R, t, X] using hglobal s y
    have hRlow : R s y ≥ -((c / 2) * t ^ 2) - Klow * Real.rpow (g s) κ := by
      have hrough : K * (X * |t| + Real.rpow |t| m) ≤
          c / 2 * t ^ 2 + Klow * Real.rpow (g s) κ := by
        calc
          K * (X * |t| + Real.rpow |t| m) = K * X * |t| + K * Real.rpow |t| m := by ring
          _ ≤ (c / 4 * t ^ 2 + K ^ 2 / c * X ^ 2) + c / 4 * t ^ 2 :=
            add_le_add hquad hsmallR
          _ = c / 2 * t ^ 2 + Klow * Real.rpow (g s) κ := by
            rw [hXg]
            dsimp [Klow]
            ring
      have hnegAbs : -(K * (X * |t| + Real.rpow |t| m)) ≤ R s y :=
        (neg_le_neg hKbound).trans (neg_abs_le _)
      have hneg : -(c / 2 * t ^ 2 + Klow * Real.rpow (g s) κ) ≤
          -(K * (X * |t| + Real.rpow |t| m)) := neg_le_neg hrough
      have hsplit : -(c / 2 * t ^ 2) - Klow * Real.rpow (g s) κ =
          -(c / 2 * t ^ 2 + Klow * Real.rpow (g s) κ) := by ring
      rw [hsplit]
      exact le_trans hneg hnegAbs
    have hRtarget : R s y ≥ -(1 / 2) * G y - Klow * Real.rpow (g s) κ := by
      have hct' : (c / 2) * t ^ 2 ≤ (1 / 2) * G y := by nlinarith only [hct]
      linarith
    have hderiv := powerDefectDerivativeBound hα hβ hΛ hm
      (s := s) (t := t)
    have hroot := powerDefectTransverseRootBound hc hct hGnonneg
    have hpowtrans := powerDefectTransversePowerBound hc hct hGnonneg hm
    have hfirst : Real.rpow |s| (m - 2) * |t| ≤
        B * (Real.rpow |s| (m - 2) * Real.sqrt (G y)) := by
      dsimp [B]
      calc
        Real.rpow |s| (m - 2) * |t| ≤
            Real.rpow |s| (m - 2) * ((Real.sqrt c)⁻¹ * Real.sqrt (G y)) :=
          mul_le_mul_of_nonneg_left hroot
            (Real.rpow_nonneg (abs_nonneg s) (m - 2))
        _ = (Real.sqrt c)⁻¹ *
            (Real.rpow |s| (m - 2) * Real.sqrt (G y)) := by ring
    have hsecond : Real.rpow |t| (m - 1) ≤
        Real.rpow B (m - 1) * Real.rpow (G y) ((m - 1) / 2) := by
      simpa [B] using hpowtrans
    let Xd := Real.rpow |s| (m - 2) * Real.sqrt (G y)
    let Yd := Real.rpow (G y) ((m - 1) / 2)
    have hXd : 0 ≤ Xd := by dsimp [Xd]; positivity
    have hYd : 0 ≤ Yd := by dsimp [Yd]; positivity
    have hfactor : B * Xd + Real.rpow B (m - 1) * Yd ≤
        (B + Real.rpow B (m - 1)) * (Xd + Yd) := by
      have hpowB : 0 ≤ Real.rpow B (m - 1) := Real.rpow_nonneg hB _
      have hcross : 0 ≤ B * Yd + Real.rpow B (m - 1) * Xd :=
        add_nonneg (mul_nonneg hB hYd) (mul_nonneg hpowB hXd)
      nlinarith only [hcross]
    have hderivTarget :
        |deriv (fun s' => R s' y) s| ≤ Cder * (Xd + Yd) := by
      have hRderiv : (fun u : ℝ => R u y) = fun u =>
          Λ * Real.rpow α m * Real.rpow |u| m -
            Λ * Real.rpow |α * u - β * t| m := by
        funext u
        simp [R, t, α, β]
      rw [hRderiv]
      calc
        |deriv (fun u : ℝ =>
            Λ * Real.rpow α m * Real.rpow |u| m -
              Λ * Real.rpow |α * u - β * t| m) s| ≤
            Kder * (Real.rpow |s| (m - 2) * |t| + Real.rpow |t| (m - 1)) := by
          simpa [Kder, α, β] using hderiv
        _ ≤ Kder * (B * Xd + Real.rpow B (m - 1) * Yd) := by
          apply mul_le_mul_of_nonneg_left _ hKder
          dsimp [Xd, Yd]
          exact add_le_add hfirst hsecond
        _ ≤ Cder * (Xd + Yd) := by
          calc
            Kder * (B * Xd + Real.rpow B (m - 1) * Yd) ≤
                Kder * ((B + Real.rpow B (m - 1)) * (Xd + Yd)) :=
              mul_le_mul_of_nonneg_left hfactor hKder
            _ = Cder * (Xd + Yd) := by dsimp [Cder]; ring
    have hCbound : Klow * Real.rpow (g s) κ ≤ C * Real.rpow (g s) κ := by
      apply mul_le_mul_of_nonneg_right
      · dsimp [C]
        exact le_add_of_nonneg_right hCder
      · exact Real.rpow_nonneg (by
          rw [hgform]
          exact mul_nonneg hA.le (Real.rpow_nonneg (abs_nonneg s) m)) κ
    constructor
    · have hκrewrite : g s ^ (2 - 2 / m) = Real.rpow (g s) κ := by rfl
      rw [hκrewrite]
      have hRlower := hRtarget
      linarith
    · have hCderle : Cder ≤ C := by dsimp [C]; exact le_add_of_nonneg_left hKlow
      have hsumNonneg : 0 ≤ Xd + Yd := add_nonneg hXd hYd
      have hle := mul_le_mul_of_nonneg_right hCderle hsumNonneg
      have hGexp : Yd = G y ^ ((m - 1) / 2) := by rfl
      have hsExp : Xd = |s| ^ (m - 2) * Real.sqrt (G y) := by rfl
      rw [← hGexp, ← hsExp]
      exact hderivTarget.trans hle

end GKEK.Internal.Examples.Power

end
