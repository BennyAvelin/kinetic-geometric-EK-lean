/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrThmDFixedRadiusLevels

/-! # Logarithmic bound for the measure-to-pointwise loss -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

set_option maxHeartbeats 400000 in
-- The dimension-dependent negative `Real.rpow` comparison exceeds the default heartbeat budget.
private theorem fixedRadiusLogEstimate {a b : ℕ} {δ c κ θ ν : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hc : 0 < c) (hc1 : c ≤ 1)
    (hκ : 0 < κ) (hκ1 : κ ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ < 1)
    (hν : 0 < ν) (hν1 : ν ≤ 1)
    (hθlower : c * δ ^ a ≤ θ) (hνlower : c * δ ^ b ≤ ν) :
    0 < (Real.log (2 / κ) + (3 / c) * Real.log (1 / c)) / Real.log 2 +
        (3 / c) * (a : ℝ) ∧
      Real.log (1 / (κ * θ ^ Nat.ceil (1 + ν⁻¹) / 2)) ≤
        ((Real.log (2 / κ) + (3 / c) * Real.log (1 / c)) / Real.log 2 +
          (3 / c) * (a : ℝ)) * Real.rpow δ (-(b : ℝ)) * Real.log (2 / δ) := by
  let N : ℕ := Nat.ceil (1 + ν⁻¹)
  let ρ : ℝ := Real.rpow δ (-(b : ℝ))
  let x : ℝ := Real.log (1 / δ)
  let A : ℝ := Real.log (2 / κ) + (3 / c) * Real.log (1 / c)
  let B : ℝ := (3 / c) * (a : ℝ)
  let C : ℝ := A / Real.log 2 + B
  have hρeq : ρ = (δ ^ b)⁻¹ := by
    dsimp [ρ]
    rw [Real.rpow_neg hδ.le, Real.rpow_natCast]
  have hδpow : δ ^ b ≤ 1 := by
    have hpow : ∀ n : ℕ, δ ^ n ≤ 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [pow_succ]
          calc
            δ ^ n * δ ≤ 1 * δ := mul_le_mul_of_nonneg_right ih hδ.le
            _ = δ := one_mul _
            _ ≤ 1 := hδ1.le
    exact hpow b
  have hρone : 1 ≤ ρ := by
    rw [hρeq]
    exact (one_le_inv₀ (pow_pos hδ b)).2 hδpow
  have hx : 0 ≤ x := by
    dsimp [x]
    simpa [one_div] using Real.log_nonneg ((one_le_inv₀ hδ).2 hδ1.le)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwoκ : 1 < 2 / κ := (lt_div_iff₀ hκ).2 (by nlinarith [hκ1])
  have hlogκ : 0 < Real.log (2 / κ) := Real.log_pos htwoκ
  have honec : 1 ≤ 1 / c := by simpa [one_div] using (one_le_inv₀ hc).2 hc1
  have hlogc : 0 ≤ Real.log (1 / c) := Real.log_nonneg honec
  have hA : 0 < A := by
    dsimp [A]
    have hmul : 0 ≤ (3 / c) * Real.log (1 / c) := mul_nonneg (by positivity) hlogc
    linarith
  have hB : 0 ≤ B := by
    dsimp [B]
    positivity
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hInvθ : 1 / θ ≤ 1 / (c * δ ^ a) :=
    one_div_le_one_div_of_le (mul_pos hc (pow_pos hδ a)) hθlower
  have hargθ : 1 / (c * δ ^ a) = (1 / c) * (1 / δ) ^ a := by
    simp [one_div, inv_pow]
    ring
  have hlogθ : Real.log (1 / θ) ≤ Real.log (1 / c) + (a : ℝ) * x := by
    calc
      Real.log (1 / θ) ≤ Real.log (1 / (c * δ ^ a)) :=
        Real.log_le_log (by positivity) hInvθ
      _ = Real.log ((1 / c) * (1 / δ) ^ a) := by rw [hargθ]
      _ = Real.log (1 / c) + Real.log ((1 / δ) ^ a) := by
        rw [Real.log_mul (by positivity) (by positivity)]
      _ = Real.log (1 / c) + (a : ℝ) * x := by
        rw [Real.log_pow]
  have hlogθnonneg : 0 ≤ Real.log (1 / θ) := by
    simpa [one_div] using Real.log_nonneg ((one_le_inv₀ hθ).2 hθ1.le)
  have hInvν : ν⁻¹ ≤ c⁻¹ * ρ := by
    calc
      ν⁻¹ = 1 / ν := by rw [one_div]
      _ ≤ 1 / (c * δ ^ b) :=
        one_div_le_one_div_of_le (mul_pos hc (pow_pos hδ b)) hνlower
      _ = c⁻¹ * ρ := by
        simp [one_div, hρeq]
        ring
  have hNlt : (N : ℝ) < 2 + ν⁻¹ := by
    dsimp [N]
    calc
      (Nat.ceil (1 + ν⁻¹) : ℝ) < (1 + ν⁻¹) + 1 :=
        Nat.ceil_lt_add_one (show 0 ≤ (1 + ν⁻¹ : ℝ) by positivity)
      _ = 2 + ν⁻¹ := by ring
  have hInvνone : 1 ≤ ν⁻¹ := (one_le_inv₀ hν).2 hν1
  have hNle : (N : ℝ) ≤ 3 * ν⁻¹ := by nlinarith
  have hNbound : (N : ℝ) ≤ (3 / c) * ρ := by
    calc
      (N : ℝ) ≤ 3 * ν⁻¹ := hNle
      _ ≤ 3 * (c⁻¹ * ρ) := by gcongr
      _ = (3 / c) * ρ := by simp [div_eq_mul_inv]; ring
  have hlogFormula :
      Real.log (1 / (κ * θ ^ N / 2)) =
        Real.log (2 / κ) + (N : ℝ) * Real.log (1 / θ) := by
    have harg : 1 / (κ * θ ^ N / 2) = (2 / κ) * (1 / θ) ^ N := by
      field_simp [ne_of_gt hκ, pow_ne_zero N (ne_of_gt hθ)]
      simpa only [one_div, inv_pow] using
        (mul_inv_cancel₀ (pow_ne_zero N (ne_of_gt hθ))).symm
    rw [harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog2δ : Real.log (2 / δ) = Real.log 2 + x := by
    have harg : 2 / δ = 2 * (1 / δ) := by
      field_simp [ne_of_gt hδ]
    rw [harg, Real.log_mul (by norm_num) (by positivity)]
  have hlinear : A + B * x ≤ C * (Real.log 2 + x) := by
    have hdiv : (A / Real.log 2) * Real.log 2 = A := by
      field_simp [ne_of_gt hlog2]
    dsimp [C]
    nlinarith [mul_nonneg (show 0 ≤ A / Real.log 2 by positivity) hx,
      mul_nonneg hB hlog2.le, hdiv]
  constructor
  · exact hC
  · change Real.log (1 / (κ * θ ^ N / 2)) ≤ C * ρ * Real.log (2 / δ)
    rw [hlogFormula]
    calc
      Real.log (2 / κ) + (N : ℝ) * Real.log (1 / θ) ≤
          Real.log (2 / κ) + ((3 / c) * ρ) * Real.log (1 / θ) := by
            have hmul := mul_le_mul_of_nonneg_right hNbound hlogθnonneg
            nlinarith [hmul]
      _ ≤ Real.log (2 / κ) + ((3 / c) * ρ) *
          (Real.log (1 / c) + (a : ℝ) * x) := by
            have hmul := mul_le_mul_of_nonneg_left hlogθ (by positivity)
            nlinarith [hmul]
      _ ≤ ρ * (A + B * x) := by
            have hconst : Real.log (2 / κ) ≤ ρ * Real.log (2 / κ) := by
              nlinarith [mul_nonneg (sub_nonneg.mpr hρone) hlogκ.le]
            calc
              _ = Real.log (2 / κ) + ρ *
                    ((3 / c) * (Real.log (1 / c) + (a : ℝ) * x)) := by ring
              _ ≤ ρ * Real.log (2 / κ) + ρ *
                    ((3 / c) * (Real.log (1 / c) + (a : ℝ) * x)) := by
                      nlinarith [hconst]
              _ = ρ * (A + B * x) := by dsimp [A, B]; ring
      _ ≤ ρ * (C * (Real.log 2 + x)) :=
            mul_le_mul_of_nonneg_left hlinear (by positivity)
      _ = C * ρ * Real.log (2 / δ) := by rw [hlog2δ]; ring

private theorem fixedRadiusLogIdentity {κ θ : ℝ} (hκ : 0 < κ) (hθ : 0 < θ)
    (N : ℕ) :
    Real.log (1 / (κ * θ ^ N / 2)) =
      Real.log (2 / κ) + (N : ℝ) * Real.log (1 / θ) := by
  have harg : 1 / (κ * θ ^ N / 2) = (2 / κ) * (1 / θ) ^ N := by
    field_simp [ne_of_gt hκ, pow_ne_zero N (ne_of_gt hθ)]
    simpa only [one_div, inv_pow] using
      (mul_inv_cancel₀ (pow_ne_zero N (ne_of_gt hθ))).symm
  rw [harg, Real.log_mul (by positivity) (by positivity), Real.log_pow]

set_option linter.style.longLine false in
set_option maxHeartbeats 400000 in
-- The generated target contains a long dependent `let` chain that exceeds default heartbeats.
/-- **The logarithmic bound step in the proof of the kinetic measure-to-pointwise estimate**. The
common fixed-radius choices satisfy the one-sided logarithmic loss bound. -/
theorem measureToPointwiseLogBound {d : ℕ} (hd : 0 < d) (lam Λ : ℝ) : let hSP := GKEK.Internal.Regularity.smallPositivePart (d := d) hd lam Λ; let δ' : ℝ := Classical.choose hSP; let κ : ℝ := Classical.choose (Classical.choose_spec hSP); let hIVL := GKEK.Internal.Regularity.intermediateValueLemma (d := d) lam Λ; let cθRaw : ℝ := Classical.choose hIVL; let cνRaw : ℝ := Classical.choose (Classical.choose_spec hIVL); let cθ : ℝ := min cθRaw 1; let cν : ℝ := min cνRaw 1; ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ : ℝ, (hδ : 0 < δ) → (hδ1 : δ < 1) → let rg : ℝ := Real.sqrt (δ / 800); let rz : ℝ := 1 / 20; let θg : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rg ^ (8 * d + 2) / 4; let νg : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rg ^ (4 * d + 2); let Ng : ℕ := Nat.ceil (1 + νg⁻¹); let μg : ℝ := κ * θg ^ Ng / 2; let θz : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rz ^ (8 * d + 2) / 4; let νz : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rz ^ (4 * d + 2); let Nz : ℕ := Nat.ceil (1 + νz⁻¹); let μz : ℝ := κ * θz ^ Nz / 2; let μmin : ℝ := min μg μz; c * δ ^ (10 * d + 15) ≤ θg ∧ c * δ ^ (8 * d + 15) ≤ νg ∧ 0 < θg ∧ θg < 1 ∧ 0 < νg ∧ νg ≤ 1 ∧ (Ng : ℝ) * νg > 1 ∧ c * δ ^ (10 * d + 15) ≤ θz ∧ c * δ ^ (8 * d + 15) ≤ νz ∧ 0 < θz ∧ θz < 1 ∧ 0 < νz ∧ νz ≤ 1 ∧ (Nz : ℝ) * νz > 1 ∧ 0 < μg ∧ μg < 1 ∧ 0 < μz ∧ μz < 1 ∧ 0 < μmin ∧ μmin = min μg μz ∧ Real.log (1 / μg) = Real.log (2 / κ) + (Ng : ℝ) * Real.log (1 / θg) ∧ Real.log (1 / μz) = Real.log (2 / κ) + (Nz : ℝ) * Real.log (1 / θz) ∧ Real.log (1 / μmin) = max (Real.log (1 / μg)) (Real.log (1 / μz)) ∧ Real.log (1 / μg) ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) ∧ Real.log (1 / μz) ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) ∧ Real.log (1 / μmin) ≤ C * Real.rpow δ (-(8 * (d : ℝ) + 15)) * Real.log (2 / δ) := by
  classical
  let hSP := GKEK.Internal.Regularity.smallPositivePart (d := d) hd lam Λ
  let δ' : ℝ := Classical.choose hSP
  let hSP₁ := Classical.choose_spec hSP
  let κ : ℝ := Classical.choose hSP₁
  let hSP₂ := Classical.choose_spec hSP₁
  have hκ : 0 < κ := hSP₂.2.2.1
  have hκ1 : κ ≤ 1 := hSP₂.2.2.2.1
  let hIVL := GKEK.Internal.Regularity.intermediateValueLemma (d := d) lam Λ
  let cθRaw : ℝ := Classical.choose hIVL
  let cνRaw : ℝ := Classical.choose (Classical.choose_spec hIVL)
  let cθ : ℝ := min cθRaw 1
  let cν : ℝ := min cνRaw 1
  rcases fixedRadiusDeGiorgiLevels (d := d) hd lam Λ with
    ⟨δ₀, κ₀, cθ₀, cν₀, c₀, rfl, rfl, rfl, rfl, hc₀, hlevels⟩
  let c : ℝ := min c₀ 1
  have hc : 0 < c := by dsimp [c]; exact lt_min hc₀ (by norm_num)
  have hc1 : c ≤ 1 := by dsimp [c]; exact min_le_right _ _
  let C : ℝ :=
    (Real.log (2 / κ) + (3 / c) * Real.log (1 / c)) / Real.log 2 +
      (3 / c) * ((10 * d + 15 : ℕ) : ℝ)
  have hC : 0 < C := by
    have htwoκ : 1 < 2 / κ := (lt_div_iff₀ hκ).2 (by nlinarith [hκ1])
    have hlogκ : 0 < Real.log (2 / κ) := Real.log_pos htwoκ
    have honec : 1 ≤ 1 / c := by simpa [one_div] using (one_le_inv₀ hc).2 hc1
    have hlogc : 0 ≤ Real.log (1 / c) := Real.log_nonneg honec
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨c, C, hc, hC, ?_⟩
  intro δ hδ hδ1
  let rg : ℝ := Real.sqrt (δ / 800)
  let rz : ℝ := 1 / 20
  let θg : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rg ^ (8 * d + 2) / 4
  let νg : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rg ^ (4 * d + 2)
  let Ng : ℕ := Nat.ceil (1 + νg⁻¹)
  let μg : ℝ := κ * θg ^ Ng / 2
  let θz : ℝ := cθ * (δ * δ') ^ (6 * d + 14) * rz ^ (8 * d + 2) / 4
  let νz : ℝ := cν * (δ * δ') ^ (6 * d + 14) * rz ^ (4 * d + 2)
  let Nz : ℕ := Nat.ceil (1 + νz⁻¹)
  let μz : ℝ := κ * θz ^ Nz / 2
  let μmin : ℝ := min μg μz
  rcases hlevels δ hδ hδ1 with
    ⟨hθg, hθg1, hνg, hνg1, hNg, hcgθ, hcgν, hμg, hμg1,
      hθz, hθz1, hνz, hνz1, hNz, hczθ, hczν, hμz, hμz1, _⟩
  have hcgθ' : c * δ ^ (10 * d + 15) ≤ θg := by
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left c₀ 1) (pow_nonneg hδ.le _)) hcgθ
  have hcgν' : c * δ ^ (8 * d + 15) ≤ νg := by
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left c₀ 1) (pow_nonneg hδ.le _)) hcgν
  have hczθ' : c * δ ^ (10 * d + 15) ≤ θz := by
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left c₀ 1) (pow_nonneg hδ.le _)) hczθ
  have hczν' : c * δ ^ (8 * d + 15) ≤ νz := by
    exact le_trans
      (mul_le_mul_of_nonneg_right (min_le_left c₀ 1) (pow_nonneg hδ.le _)) hczν
  have hμmin : 0 < μmin := by
    dsimp [μmin]
    exact lt_min hμg hμz
  have hμmin1 : μmin < 1 := by
    exact lt_of_le_of_lt (min_le_left _ _) hμg1
  have hlogg := fixedRadiusLogEstimate (a := 10 * d + 15) (b := 8 * d + 15)
    hδ hδ1 hc hc1 hκ hκ1 hθg hθg1 hνg hνg1 hcgθ' hcgν'
  have hlogz := fixedRadiusLogEstimate (a := 10 * d + 15) (b := 8 * d + 15)
    hδ hδ1 hc hc1 hκ hκ1 hθz hθz1 hνz hνz1 hczθ' hczν'
  have hlogmin : Real.log (1 / μmin) =
      max (Real.log (1 / μg)) (Real.log (1 / μz)) := by
    by_cases h : μg ≤ μz
    · have hinv : 1 / μz ≤ 1 / μg := one_div_le_one_div_of_le hμg h
      have hlog : Real.log (1 / μz) ≤ Real.log (1 / μg) :=
        Real.log_le_log (by positivity) hinv
      simp only [μmin, min_eq_left h, max_eq_left hlog]
    · have h' : μz ≤ μg := le_of_not_ge h
      have hinv : 1 / μg ≤ 1 / μz := one_div_le_one_div_of_le hμz h'
      have hlog : Real.log (1 / μg) ≤ Real.log (1 / μz) :=
        Real.log_le_log (by positivity) hinv
      simp only [μmin, min_eq_right h', max_eq_right hlog]
  refine ⟨?_, ?_, hθg, hθg1, hνg, hνg1, hNg, ?_, ?_,
    hθz, hθz1, hνz, hνz1, hNz, hμg, hμg1, hμz, hμz1,
    hμmin, rfl, ?_, ?_, hlogmin, ?_, ?_, ?_⟩
  · exact hcgθ'
  · exact hcgν'
  · exact hczθ'
  · exact hczν'
  · change Real.log (1 / (κ * θg ^ Ng / 2)) =
        Real.log (2 / κ) + (Ng : ℝ) * Real.log (1 / θg)
    exact fixedRadiusLogIdentity hκ hθg Ng
  · change Real.log (1 / (κ * θz ^ Nz / 2)) =
        Real.log (2 / κ) + (Nz : ℝ) * Real.log (1 / θz)
    exact fixedRadiusLogIdentity hκ hθz Nz
  · convert hlogg.2 using 1
    norm_num [C, Nat.cast_add, Nat.cast_mul]
  · convert hlogz.2 using 1
    norm_num [C, Nat.cast_add, Nat.cast_mul]
  · by_cases h : μg ≤ μz
    · have hinv : 1 / μz ≤ 1 / μg := one_div_le_one_div_of_le hμg h
      have hlog : Real.log (1 / μz) ≤ Real.log (1 / μg) :=
        Real.log_le_log (by positivity) hinv
      rw [hlogmin, max_eq_left hlog]
      convert hlogg.2 using 1
      norm_num [C, Nat.cast_add, Nat.cast_mul]
    · have h' : μz ≤ μg := le_of_not_ge h
      have hinv : 1 / μg ≤ 1 / μz := one_div_le_one_div_of_le hμz h'
      have hlog : Real.log (1 / μg) ≤ Real.log (1 / μz) :=
        Real.log_le_log (by positivity) hinv
      rw [hlogmin, max_eq_right hlog]
      convert hlogz.2 using 1
      norm_num [C, Nat.cast_add, Nat.cast_mul]

end GKEK.Internal.Regularity
