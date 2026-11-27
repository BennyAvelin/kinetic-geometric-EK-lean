/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # Admissible level and intermediate density size -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem thetaNu_epsilon_rpow {d : ℕ} {D C : ℝ}
    (hD : 0 < D) (hC : 0 < C) :
    Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) =
      ((8 * C) / D) ^ (3 * d + 6) := by
  let b : ℝ := D / (8 * C)
  have hb : 0 < b := by dsimp [b]; positivity
  have hcast : 3 * (d : ℝ) + 6 = ((3 * d + 6 : ℕ) : ℝ) := by norm_num [Nat.cast_add, Nat.cast_mul]
  calc
    Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) =
        Real.rpow b (-(3 * (d : ℝ) + 6)) := by
          dsimp [b]
          rw [← Real.rpow_mul hb.le]
          congr 1
          ring
    _ = (Real.rpow b (3 * (d : ℝ) + 6))⁻¹ := Real.rpow_neg hb.le _
    _ = (b ^ (3 * d + 6))⁻¹ := by
          congr 1
          rw [hcast]
          exact Real.rpow_natCast b (3 * d + 6)
    _ = ((8 * C) / D) ^ (3 * d + 6) := by
          dsimp [b]
          rw [div_pow, inv_div, ← div_pow]

private theorem thetaNu_negative_nat_rpow {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Real.rpow r (-((n : ℝ))) = (r ^ n)⁻¹ := by
  calc
    Real.rpow r (-((n : ℝ))) = (Real.rpow r (n : ℝ))⁻¹ := Real.rpow_neg hr.le _
    _ = (r ^ n)⁻¹ := by exact congrArg Inv.inv (Real.rpow_natCast r n)

private theorem thetaNu_pow_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, x ^ n ≤ 1 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        x ^ n * x ≤ 1 * x := mul_le_mul_of_nonneg_right ih hx0
        _ = x := one_mul x
        _ ≤ 1 := hx1

private theorem thetaNu_pow_le_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 ≤ n → x ^ n ≤ x := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
      rw [pow_succ]
      calc
        x ^ n * x ≤ 1 * x := mul_le_mul_of_nonneg_right
          (thetaNu_pow_le_one hx0 hx1 n) hx0
        _ = x := one_mul x

private theorem thetaNu_one_le_pow {x : ℝ} (hx : 1 ≤ x) :
    ∀ n : ℕ, 1 ≤ x ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      calc
        1 = 1 * 1 := by ring
        _ ≤ x ^ n * x := mul_le_mul ih hx (by positivity) (by positivity)

private theorem thetaNu_cancelWithH {d : ℕ} {D C r H u : ℝ}
    (hD : 0 < D) (hC : 0 < C) (hr : 0 < r) (hH : 0 < H)
    (hu : u = 1 / (8 * C * (8 * C) ^ (3 * d + 6))) (k : ℕ) :
    C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
        Real.rpow r (-((k : ℝ))) * H *
          (u * (D ^ (3 * d + 7) * r ^ k) / H) = D / 8 := by
  rw [thetaNu_epsilon_rpow hD hC, thetaNu_negative_nat_rpow hr]
  rw [hu, div_pow, show 3 * d + 7 = (3 * d + 6) + 1 by omega, pow_succ]
  field_simp [ne_of_gt hD, ne_of_gt hC, ne_of_gt hr, ne_of_gt hH,
    pow_ne_zero k (ne_of_gt hr)]
  rw [pow_succ]

private theorem thetaNu_cancelNoH {d : ℕ} {D C r u : ℝ}
    (hD : 0 < D) (hC : 0 < C) (hr : 0 < r)
    (hu : u = 1 / (8 * C * (8 * C) ^ (3 * d + 6))) (k : ℕ) :
    C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
      Real.rpow r (-((k : ℝ))) * (u * (D ^ (3 * d + 7) * r ^ k)) = D / 8 := by
  calc
    C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
        Real.rpow r (-((k : ℝ))) * (u * (D ^ (3 * d + 7) * r ^ k)) =
      C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
        Real.rpow r (-((k : ℝ))) * 1 * (u * (D ^ (3 * d + 7) * r ^ k) / 1) := by ring
    _ = D / 8 := thetaNu_cancelWithH hD hC hr (by norm_num) hu k

private theorem thetaNu_factorSquare {d : ℕ} {D r H : ℝ} (hH : H ≠ 0) :
    D ^ (6 * d + 14) * r ^ (8 * d + 2) * (H ^ 2)⁻¹ =
      (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ^ 2 := by
  rw [show 6 * d + 14 = (3 * d + 7) * 2 by omega,
    show 8 * d + 2 = (4 * d + 1) * 2 by omega,
    pow_mul, pow_mul]
  field_simp [hH]

private theorem thetaNu_squarePowers {d : ℕ} (D r : ℝ) :
    (D ^ (3 * d + 7) * r ^ (2 * d + 1)) ^ 2 =
      D ^ (6 * d + 14) * r ^ (4 * d + 2) := by
  rw [mul_pow, ← pow_mul, ← pow_mul,
    show (3 * d + 7) * 2 = 6 * d + 14 by omega,
    show (2 * d + 1) * 2 = 4 * d + 2 by omega]

/-- The admissible level and intermediate density size: an admissible arithmetic profile for the
level and density constants, equations (IVL) and (theta-nu). -/
theorem thetaNuProfile {d : ℕ} (C : ℝ) (hC : 1 ≤ C) :
    ∃ cθ cν : ℝ, 0 < cθ ∧ 0 < cν ∧
      ∀ (δ₁ δ₂ r H : ℝ) (hδ₁ : 0 < δ₁) (hδ₁1 : δ₁ < 1)
          (hδ₂ : 0 < δ₂) (hδ₂1 : δ₂ < 1) (hr : 0 < r)
          (hr1 : r ≤ 1 / 20) (hH : 1 ≤ H),
        let D : ℝ := δ₁ * δ₂
        let ε : ℝ := Real.rpow (D / (8 * C)) 3
        let θstar : ℝ := cθ * D ^ (6 * d + 14) * r ^ (8 * d + 2) * (H ^ 2)⁻¹
        let ν : ℝ := cν * D ^ (6 * d + 14) * r ^ (4 * d + 2)
        0 < θstar ∧ θstar ≤ 1 ∧ 0 < ν ∧ ν ≤ 1 ∧
          ∀ θ m : ℝ, 0 < θ → θ ≤ θstar → 0 ≤ m →
            D / 2 ≤ δ₂ * θ +
              C * Real.rpow ε (-(d : ℝ) - 2) *
                r ^ (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ +
              C * Real.rpow ε (-(d : ℝ) - 2) *
                r ^ (-(2 * (d : ℝ) + 1)) * Real.sqrt m +
              C * Real.rpow ε (1 / 3 : ℝ) →
            ν * (volume (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
              (0, GKEK.Phase.mk 0 0))).toReal ≤ m := by
  let nε : ℕ := 3 * d + 6
  let A : ℝ := C * (8 * C) ^ nε
  let u : ℝ := 1 / (8 * A)
  let V : ℝ := (volume (GKEK.kineticCylinder (d := d) (1 / 2) (by norm_num)
    (0, GKEK.Phase.mk 0 0))).toReal
  let cθ : ℝ := min 1 (u ^ 2)
  let cν : ℝ := min 1 (u ^ 2 / (V + 1))
  have hCpos : 0 < C := by linarith
  have hbase : 1 ≤ 8 * C := by nlinarith
  have hnε : nε = 3 * d + 6 := rfl
  have hpowA : 1 ≤ (8 * C) ^ nε := by
    rw [hnε]
    exact thetaNu_one_le_pow hbase _
  have hApos : 0 < A := by dsimp [A]; positivity
  have hAone : 1 ≤ A := by
    dsimp [A]
    have hmul := mul_le_mul_of_nonneg_left hpowA (le_of_lt hCpos)
    nlinarith
  have hupos : 0 < u := by dsimp [u]; positivity
  have hu8 : u ≤ 1 / 8 := by
    dsimp [u]
    apply (div_le_iff₀ (by positivity : 0 < 8 * A)).2
    nlinarith
  have hVnonneg : 0 ≤ V := by dsimp [V]; exact ENNReal.toReal_nonneg
  have hVplus : 0 < V + 1 := by linarith
  have hKpos : 0 < u ^ 2 := sq_pos_of_pos hupos
  have hratioPos : 0 < u ^ 2 / (V + 1) := div_pos hKpos hVplus
  have hcθpos : 0 < cθ := by dsimp [cθ]; exact lt_min (by norm_num) hKpos
  have hcθone : cθ ≤ 1 := by dsimp [cθ]; exact min_le_left _ _
  have hcθK : cθ ≤ u ^ 2 := by dsimp [cθ]; exact min_le_right _ _
  have hcνpos : 0 < cν := by dsimp [cν]; exact lt_min (by norm_num) hratioPos
  have hcνone : cν ≤ 1 := by dsimp [cν]; exact min_le_left _ _
  have hcνratio : cν ≤ u ^ 2 / (V + 1) := by
    dsimp [cν]
    exact min_le_right _ _
  have hratioV : u ^ 2 / (V + 1) * V ≤ u ^ 2 := by
    calc
      u ^ 2 / (V + 1) * V = u ^ 2 * V / (V + 1) := by ring
      _ ≤ u ^ 2 := (div_le_iff₀ hVplus).2 (by
        have hVV : V ≤ V + 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hVV (sq_nonneg u)
        nlinarith)
  have hcνV : cν * V ≤ u ^ 2 := by
    calc
      cν * V ≤ (u ^ 2 / (V + 1)) * V :=
        mul_le_mul_of_nonneg_right hcνratio hVnonneg
      _ ≤ u ^ 2 := hratioV
  refine ⟨cθ, cν, hcθpos, hcνpos, ?_⟩
  intro δ₁ δ₂ r H hδ₁ hδ₁1 hδ₂ hδ₂1 hr hr1 hH
  dsimp only
  let D : ℝ := δ₁ * δ₂
  let ε : ℝ := Real.rpow (D / (8 * C)) 3
  let θstar : ℝ := cθ * D ^ (6 * d + 14) * r ^ (8 * d + 2) * (H ^ 2)⁻¹
  let ν : ℝ := cν * D ^ (6 * d + 14) * r ^ (4 * d + 2)
  have hDpos : 0 < D := by dsimp [D]; exact mul_pos hδ₁ hδ₂
  have hDle : D ≤ 1 := by
    dsimp [D]
    have hprod := mul_pos (sub_pos.mpr hδ₁1) (sub_pos.mpr hδ₂1)
    nlinarith
  have hrle : r ≤ 1 := by linarith
  have hHpos : 0 < H := by linarith
  have hrpowerOne : r ^ (4 * d + 1) ≤ 1 :=
    thetaNu_pow_le_one (le_of_lt hr) hrle _
  have hDpowerSelf : D ^ (3 * d + 7) ≤ D :=
    thetaNu_pow_le_self (le_of_lt hDpos) hDle _ (by omega)
  have hgpos : 0 < D ^ (3 * d + 7) * r ^ (4 * d + 1) / H := by positivity
  have hgD : D ^ (3 * d + 7) * r ^ (4 * d + 1) / H ≤ D := by
    apply (div_le_iff₀ hHpos).2
    have hprod : D ^ (3 * d + 7) * r ^ (4 * d + 1) ≤ D := by
      calc
      D ^ (3 * d + 7) * r ^ (4 * d + 1) ≤ D * 1 := by
          calc
            D ^ (3 * d + 7) * r ^ (4 * d + 1) ≤ D * r ^ (4 * d + 1) :=
              mul_le_mul_of_nonneg_right hDpowerSelf (by positivity)
            _ ≤ D * 1 := mul_le_mul_of_nonneg_left hrpowerOne (le_of_lt hDpos)
        _ = D := by ring
    have hDleDH : D ≤ D * H := by
      calc
        D = D * 1 := by ring
        _ ≤ D * H := mul_le_mul_of_nonneg_left hH (le_of_lt hDpos)
    exact hprod.trans hDleDH
  have huGnonneg : 0 ≤ u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) := by positivity
  have huGle : u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ≤ D / 8 := by
    calc
      u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ≤
          (1 / 8) * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) :=
        mul_le_mul_of_nonneg_right hu8 (by positivity)
      _ ≤ (1 / 8) * D := mul_le_mul_of_nonneg_left hgD (by norm_num)
      _ = D / 8 := by ring
  have hfactorSq : D ^ (6 * d + 14) * r ^ (8 * d + 2) * (H ^ 2)⁻¹ =
      (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ^ 2 :=
    thetaNu_factorSquare (ne_of_gt hHpos)
  have hThetaEq : θstar = cθ *
      (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ^ 2 := by
    dsimp [θstar]
    calc
      cθ * D ^ (6 * d + 14) * r ^ (8 * d + 2) * (H ^ 2)⁻¹ =
          cθ * (D ^ (6 * d + 14) * r ^ (8 * d + 2) * (H ^ 2)⁻¹) := by ring
      _ = cθ * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ^ 2 := by rw [hfactorSq]
  have hThetaBound : θstar ≤
      (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) ^ 2 := by
    rw [hThetaEq]
    calc
      cθ * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ^ 2 ≤
          u ^ 2 * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ^ 2 :=
        mul_le_mul_of_nonneg_right hcθK (sq_nonneg _)
      _ = (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) ^ 2 := by ring
  have huGleOne : u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) ≤ 1 := by
    nlinarith [huGle, hDle]
  have hThetaBoundOne : θstar ≤ 1 := by
    have hprod : (1 - u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) *
        (1 + u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr huGleOne) (by linarith [huGnonneg])
    nlinarith [hThetaBound, hprod]
  have hDpowOne : D ^ (6 * d + 14) ≤ 1 :=
    thetaNu_pow_le_one (le_of_lt hDpos) hDle _
  have hrpowNuOne : r ^ (4 * d + 2) ≤ 1 :=
    thetaNu_pow_le_one (le_of_lt hr) hrle _
  have hnuProdOne : D ^ (6 * d + 14) * r ^ (4 * d + 2) ≤ 1 := by
    calc
      D ^ (6 * d + 14) * r ^ (4 * d + 2) ≤ 1 * r ^ (4 * d + 2) :=
        mul_le_mul_of_nonneg_right hDpowOne (by positivity)
      _ ≤ 1 := by linarith
  have hnuOne : ν ≤ 1 := by
    dsimp [ν]
    calc
      cν * D ^ (6 * d + 14) * r ^ (4 * d + 2) =
          cν * (D ^ (6 * d + 14) * r ^ (4 * d + 2)) := by ring
      _ ≤
          1 * (D ^ (6 * d + 14) * r ^ (4 * d + 2)) :=
        mul_le_mul_of_nonneg_right hcνone (by positivity)
      _ ≤ 1 := by linarith
  have hthetaPos : 0 < θstar := by
    dsimp [θstar]
    positivity
  have hnuPos : 0 < ν := by
    dsimp [ν]
    positivity
  refine ⟨hthetaPos, hThetaBoundOne, hnuPos, hnuOne, ?_⟩
  intro θ m hθ hθstar hm h
  change θ ≤ θstar at hθstar
  have hepspos : 0 < ε := by dsimp [ε]; positivity
  have hrpow4 : 4 * (d : ℝ) + 1 = ((4 * d + 1 : ℕ) : ℝ) := by
    norm_num [Nat.cast_add, Nat.cast_mul]
  have hrpow2 : 2 * (d : ℝ) + 1 = ((2 * d + 1 : ℕ) : ℝ) := by
    norm_num [Nat.cast_add, Nat.cast_mul]
  have hsmall3 : C * Real.rpow ε (1 / 3 : ℝ) = D / 8 := by
    change C * Real.rpow (Real.rpow (D / (8 * C)) 3) (1 / 3 : ℝ) = D / 8
    have hbase : 0 ≤ D / (8 * C) := by positivity
    calc
      C * Real.rpow (Real.rpow (D / (8 * C)) 3) (1 / 3 : ℝ) =
          C * Real.rpow (D / (8 * C)) (3 * (1 / 3 : ℝ)) := by
            exact congrArg (fun x : ℝ => C * x)
              ((Real.rpow_mul hbase (3 : ℝ) (1 / 3 : ℝ)).symm)
      _ = C * (D / (8 * C)) := by norm_num [Real.rpow_one]
      _ = D / 8 := by field_simp [ne_of_gt hCpos]
  have hsmall1 :
      C * Real.rpow ε (-(d : ℝ) - 2) *
        Real.rpow r (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ ≤ D / 8 := by
    have hsqrt : Real.sqrt θ ≤
        u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H) := by
      apply (Real.sqrt_le_iff).2
      refine ⟨huGnonneg, ?_⟩
      calc
        θ ≤ θstar := hθstar
        _ ≤ (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) ^ 2 := hThetaBound
    have hcoef : 0 ≤ C * Real.rpow ε (-(d : ℝ) - 2) *
        Real.rpow r (-(4 * (d : ℝ) + 1)) * H :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt hCpos)
        (Real.rpow_nonneg hepspos.le _))
        (Real.rpow_nonneg hr.le _)) (le_of_lt hHpos)
    calc
      C * Real.rpow ε (-(d : ℝ) - 2) *
          Real.rpow r (-(4 * (d : ℝ) + 1)) * H * Real.sqrt θ ≤
        C * Real.rpow ε (-(d : ℝ) - 2) *
          Real.rpow r (-(4 * (d : ℝ) + 1)) * H *
            (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) :=
        mul_le_mul_of_nonneg_left hsqrt hcoef
      _ = D / 8 := by
        rw [hrpow4]
        change C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
          Real.rpow r (-((4 * d + 1 : ℕ) : ℝ)) * H *
            (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) = D / 8
        calc
          C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
              Real.rpow r (-((4 * d + 1 : ℕ) : ℝ)) * H *
                (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) =
              C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
                Real.rpow r (-((4 * d + 1 : ℕ) : ℝ)) * H *
                  (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1)) / H) := by ring
          _ = D / 8 := by
            exact thetaNu_cancelWithH (d := d) hDpos hCpos hr hHpos
              (by dsimp [u, A, nε]; ring) (4 * d + 1)
  have hθsmall : δ₂ * θ ≤ D / 8 := by
    calc
      δ₂ * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right hδ₂1.le (le_of_lt hθ)
      _ = θ := by ring
      _ ≤ D / 8 := by
        let x := u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)
        have hx0 : 0 ≤ x := by dsimp [x]; exact huGnonneg
        have hy0 : 0 ≤ D / 8 := by positivity
        have hy1 : D / 8 ≤ 1 := by
          calc
            D / 8 ≤ 1 / 8 := div_le_div_of_nonneg_right hDle (by norm_num)
            _ ≤ 1 := by norm_num
        have hsq : x ^ 2 ≤ (D / 8) ^ 2 := by
          rw [pow_two, pow_two]
          calc
            x * x ≤ (D / 8) * x := mul_le_mul_of_nonneg_right huGle hx0
            _ ≤ (D / 8) * (D / 8) := mul_le_mul_of_nonneg_left huGle hy0
        have hysq : (D / 8) ^ 2 ≤ D / 8 := by
          rw [pow_two]
          calc
            (D / 8) * (D / 8) ≤ 1 * (D / 8) :=
              mul_le_mul_of_nonneg_right hy1 hy0
            _ = D / 8 := by ring
        have hθle : θ ≤ (u * (D ^ (3 * d + 7) * r ^ (4 * d + 1) / H)) ^ 2 :=
          hθstar.trans hThetaBound
        dsimp [x] at hsq
        exact le_trans hθle (le_trans hsq hysq)
  have hsum : D / 8 ≤ C * Real.rpow ε (-(d : ℝ) - 2) *
      Real.rpow r (-(2 * (d : ℝ) + 1)) * Real.sqrt m := by
    change D / 2 ≤ δ₂ * θ +
      C * Real.rpow ε (-(d : ℝ) - 2) * Real.rpow r (-(4 * (d : ℝ) + 1)) * H *
        Real.sqrt θ +
      C * Real.rpow ε (-(d : ℝ) - 2) * Real.rpow r (-(2 * (d : ℝ) + 1)) *
        Real.sqrt m + C * Real.rpow ε (1 / 3 : ℝ) at h
    linarith [h, hθsmall, hsmall1, hsmall3]
  have hcancel2 :
      C * Real.rpow ε (-(d : ℝ) - 2) *
        Real.rpow r (-(2 * (d : ℝ) + 1)) *
          (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) = D / 8 := by
    rw [hrpow2]
    change C * Real.rpow (Real.rpow (D / (8 * C)) 3) (-(d : ℝ) - 2) *
      Real.rpow r (-((2 * d + 1 : ℕ) : ℝ)) *
        (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) = D / 8
    exact thetaNu_cancelNoH (d := d) hDpos hCpos hr
      (by dsimp [u, A, nε]; ring) (2 * d + 1)
  have hcoefpos : 0 < C * Real.rpow ε (-(d : ℝ) - 2) *
      Real.rpow r (-(2 * (d : ℝ) + 1)) := by
    exact mul_pos (mul_pos hCpos (Real.rpow_pos_of_pos hepspos _))
      (Real.rpow_pos_of_pos hr _)
  have hbound : u * (D ^ (3 * d + 7) * r ^ (2 * d + 1)) ≤ Real.sqrt m := by
    by_contra hnot
    have hlt : Real.sqrt m < u * (D ^ (3 * d + 7) * r ^ (2 * d + 1)) := lt_of_not_ge hnot
    have hmul := mul_lt_mul_of_pos_left hlt hcoefpos
    linarith
  have hXnonneg : 0 ≤ u * (D ^ (3 * d + 7) * r ^ (2 * d + 1)) := by positivity
  have hmSq : (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) ^ 2 ≤ m := by
    have hrootSq : Real.sqrt m ^ 2 = m := Real.sq_sqrt hm
    have hXsq : (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) ^ 2 ≤ Real.sqrt m ^ 2 := by
      rw [pow_two, pow_two]
      calc
        u * (D ^ (3 * d + 7) * r ^ (2 * d + 1)) *
            (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) ≤
          Real.sqrt m * (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) :=
            mul_le_mul_of_nonneg_right hbound hXnonneg
        _ ≤ Real.sqrt m * Real.sqrt m :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
    exact hXsq.trans_eq hrootSq
  have hsquare : (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) ^ 2 =
      u ^ 2 * D ^ (6 * d + 14) * r ^ (4 * d + 2) := by
    rw [mul_pow, thetaNu_squarePowers]
    ring
  have hmeasure : ν * V ≤ m := by
    dsimp [ν]
    calc
      cν * D ^ (6 * d + 14) * r ^ (4 * d + 2) * V =
          (cν * V) * (D ^ (6 * d + 14) * r ^ (4 * d + 2)) := by ring
      _ ≤ u ^ 2 * (D ^ (6 * d + 14) * r ^ (4 * d + 2)) :=
          mul_le_mul_of_nonneg_right hcνV (by positivity)
      _ = (u * (D ^ (3 * d + 7) * r ^ (2 * d + 1))) ^ 2 := by rw [hsquare]; ring
      _ ≤ m := hmSq
  simpa [V, D] using hmeasure

end GKEK.Internal.Regularity

end
