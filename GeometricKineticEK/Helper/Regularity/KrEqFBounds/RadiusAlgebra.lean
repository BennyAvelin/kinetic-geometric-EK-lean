/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radius algebra for the localized forcing estimate -/

@[expose] public section

namespace GKEK.Internal.Regularity

/-- A step in the proof of the localized forcing bounds; radius algebra. -/
theorem localized_forcing_majorant_le {r R CE Λ Cχ a b g : ℝ}
    (hr : 0 < r) (hrR : r < R) (hCE : 0 ≤ CE) (hΛ : 0 ≤ Λ)
    (hCχ : 0 ≤ Cχ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let Er : ℝ :=
      1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r)
    let T : ℝ := (R - r)⁻¹ * r⁻¹ + R * (R - r)⁻¹ * r⁻¹ ^ 2
    g ≤ 4 * (1 + CE) * Er * (a + b) →
      ((Λ + 1) * g + Cχ / (R - r) * a) +
          ((Λ * Cχ / (R - r) + Λ) * g + Cχ * T * a + b) ≤
        10000 * (1 + CE) * (1 + |Λ|) ^ 2 * max 1 Cχ *
          ((1 + (R - r)⁻¹) * Er) * (a + b) := by
  intro ErSource TSource hgrad
  let x : ℝ := (R - r)⁻¹
  let E : ℝ := 1 + (R - r)⁻¹ ^ 2 + R / ((R - r) * r ^ 2) + 1 / ((R - r) * r)
  let T : ℝ := x * r⁻¹ + R * x * r⁻¹ ^ 2
  let M : ℝ := max 1 Cχ
  let L : ℝ := 1 + Λ
  let K₀ : ℝ := M * ((1 + x) * E) * (a + b)
  let K : ℝ := (1 + CE) * L ^ 2 * K₀
  change g ≤ 4 * (1 + CE) * E * (a + b) at hgrad
  have hgap : 0 < R - r := by linarith
  have hR : 0 < R := by linarith
  have hx : 0 < x := by
    dsimp [x]
    positivity
  have hx0 : 0 ≤ x := le_of_lt hx
  have hden₁ : 0 < (R - r) * r := mul_pos hgap hr
  have hden₂ : 0 < (R - r) * r ^ 2 := mul_pos hgap (sq_pos_of_pos hr)
  have hE1 : 1 ≤ E := by
    dsimp [E]
    have hxSq : 0 ≤ (R - r)⁻¹ ^ 2 := sq_nonneg _
    have hRterm : 0 ≤ R / ((R - r) * r ^ 2) :=
      div_nonneg (le_of_lt hR) (le_of_lt hden₂)
    have hterm : 0 ≤ 1 / ((R - r) * r) :=
      div_nonneg (by norm_num) (le_of_lt hden₁)
    linarith only [hxSq, hRterm, hterm]
  have hE0 : 0 ≤ E := le_trans (by norm_num) hE1
  have hterm₁ : x * r⁻¹ = 1 / ((R - r) * r) := by
    dsimp [x]
    field_simp [ne_of_gt hgap, ne_of_gt hr]
  have hterm₂ : R * x * r⁻¹ ^ 2 = R / ((R - r) * r ^ 2) := by
    dsimp [x]
    field_simp [ne_of_gt hgap, ne_of_gt hr]
  have hTle : T ≤ E := by
    dsimp [T, E]
    rw [← hterm₂, ← hterm₁]
    linarith only [sq_nonneg x]
  have hT0 : 0 ≤ T := by
    dsimp [T]
    positivity
  have hM1 : 1 ≤ M := by dsimp [M]; exact le_max_left _ _
  have hMC : Cχ ≤ M := by dsimp [M]; exact le_max_right _ _
  have hM0 : 0 ≤ M := le_trans hCχ hMC
  have hL1 : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL1
  have hLamL : Λ ≤ L := by dsimp [L]; linarith
  have hLsq : L ≤ L ^ 2 := by
    calc
      L = L * 1 := by ring
      _ ≤ L * L := mul_le_mul_of_nonneg_left hL1 hL0
      _ = L ^ 2 := by ring
  have hLsq1 : 1 ≤ L ^ 2 := le_trans hL1 hLsq
  have hCE1 : 1 ≤ 1 + CE := by linarith
  have hFactor1 : 1 ≤ (1 + CE) * L ^ 2 := by
    calc
      1 ≤ (1 + CE) * 1 := by simpa using hCE1
      _ ≤ (1 + CE) * L ^ 2 :=
        mul_le_mul_of_nonneg_left hLsq1 (by linarith)
  have hK₀0 : 0 ≤ K₀ := by
    dsimp [K₀]
    positivity
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hK₀leK : K₀ ≤ K := by
    calc
      K₀ = 1 * K₀ := by ring
      _ ≤ ((1 + CE) * L ^ 2) * K₀ :=
        mul_le_mul_of_nonneg_right hFactor1 hK₀0
      _ = K := by rfl
  have h1x : 1 ≤ 1 + x := by linarith
  have hxle : x ≤ 1 + x := by linarith
  have hCχx : Cχ * x ≤ M * x := mul_le_mul_of_nonneg_right hMC hx0
  have hΛCχx : Λ * Cχ * x ≤ L * M * x := by
    calc
      Λ * Cχ * x = Λ * (Cχ * x) := by ring
      _ ≤ Λ * (M * x) := mul_le_mul_of_nonneg_left hCχx hΛ
      _ ≤ L * (M * x) :=
        mul_le_mul_of_nonneg_right hLamL (mul_nonneg hM0 hx0)
      _ = L * M * x := by ring
  let D : ℝ := (Λ + 1) + (Λ * Cχ * x + Λ)
  have hD0 : 0 ≤ D := by
    dsimp [D]
    positivity
  have hDsmall : D ≤ 2 * L + L * M * x := by
    dsimp [D]
    linarith only [hΛCχx, hLamL]
  have hDle : D ≤ 2 * L * M * (1 + x) := by
    calc
      D ≤ 2 * L + L * M * x := hDsmall
      _ ≤ 2 * L * M * (1 + x) := by
        have hLM : L ≤ L * M := by
          calc
            L = L * 1 := by ring
            _ ≤ L * M := mul_le_mul_of_nonneg_left hM1 hL0
        have h2L : 2 * L ≤ 2 * L * M := by linarith only [hLM]
        have hLMx0 : 0 ≤ L * M * x := mul_nonneg (mul_nonneg hL0 hM0) hx0
        have hLMx : L * M * x ≤ 2 * L * M * x := by linarith only [hLMx0]
        have hsum : 2 * L + L * M * x ≤ 2 * L * M + 2 * L * M * x :=
          add_le_add h2L hLMx
        calc
          2 * L + L * M * x ≤ 2 * L * M + 2 * L * M * x := hsum
          _ = 2 * L * M * (1 + x) := by ring
  have hgrad₀ : 0 ≤ 4 * (1 + CE) * E * (a + b) := by positivity
  have hDg : D * g ≤ 8 * K := by
    calc
      D * g ≤ D * (4 * (1 + CE) * E * (a + b)) :=
        mul_le_mul_of_nonneg_left hgrad hD0
      _ ≤ (2 * L * M * (1 + x)) * (4 * (1 + CE) * E * (a + b)) :=
        mul_le_mul_of_nonneg_right hDle hgrad₀
      _ = L * (8 * (1 + CE) * M * ((1 + x) * E) * (a + b)) := by ring
      _ ≤ L ^ 2 * (8 * (1 + CE) * M * ((1 + x) * E) * (a + b)) :=
        mul_le_mul_of_nonneg_right hLsq (by positivity)
      _ = 8 * K := by dsimp [K, K₀]; ring
  have hEscale : E ≤ (1 + x) * E := by
    calc
      E = 1 * E := by ring
      _ ≤ (1 + x) * E := mul_le_mul_of_nonneg_right h1x hE0
  have hMEscale : M * E ≤ M * ((1 + x) * E) :=
    mul_le_mul_of_nonneg_left hEscale hM0
  have hCxA : Cχ * x * a ≤ K₀ := by
    calc
      Cχ * x * a = (Cχ * x) * a := by ring
      _ ≤ (M * x) * a := mul_le_mul_of_nonneg_right hCχx ha
      _ ≤ (M * (1 + x)) * a := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hxle hM0) ha
      _ ≤ ((M * (1 + x)) * E) * a := by
        apply mul_le_mul_of_nonneg_right _ ha
        simpa using
          (mul_le_mul_of_nonneg_left hE1 (mul_nonneg hM0 (by linarith : 0 ≤ 1 + x)))
      _ ≤ ((M * (1 + x)) * E) * (a + b) := by
        apply mul_le_mul_of_nonneg_left (by linarith : a ≤ a + b) (by positivity)
      _ = K₀ := by ring
  have hCTa : Cχ * T * a ≤ K₀ := by
    calc
      Cχ * T * a = (Cχ * T) * a := by ring
      _ ≤ (M * T) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMC hT0) ha
      _ ≤ (M * E) * a :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hTle hM0) ha
      _ ≤ (M * ((1 + x) * E)) * a :=
        mul_le_mul_of_nonneg_right hMEscale ha
      _ ≤ (M * ((1 + x) * E)) * (a + b) :=
        mul_le_mul_of_nonneg_left (by linarith : a ≤ a + b) (by positivity)
      _ = K₀ := by rfl
  have hKcoeff1 : 1 ≤ M * ((1 + x) * E) := by
    have hxe1 : 1 ≤ (1 + x) * E := by
      calc
        1 ≤ 1 + x := h1x
        _ ≤ (1 + x) * E := by
          simpa using mul_le_mul_of_nonneg_left hE1 (by linarith : 0 ≤ 1 + x)
    calc
      1 = 1 * 1 := by ring
      _ ≤ M * 1 := by simpa using hM1
      _ ≤ M * ((1 + x) * E) := mul_le_mul_of_nonneg_left hxe1 hM0
  have hbK : b ≤ K₀ := by
    calc
      b ≤ a + b := by linarith
      _ = 1 * (a + b) := by ring
      _ ≤ (M * ((1 + x) * E)) * (a + b) :=
        mul_le_mul_of_nonneg_right hKcoeff1 (by linarith)
      _ = K₀ := by rfl
  have hErSource : ErSource = E := by dsimp [ErSource, E]
  have hTSource : TSource = T := by dsimp [TSource, T, x]
  have hAbs : |Λ| = Λ := abs_of_nonneg hΛ
  have hCdiv : Cχ / (R - r) = Cχ * x := by
    simp [x, div_eq_mul_inv]
  have hLCdiv : Λ * Cχ / (R - r) = Λ * Cχ * x := by
    simp [x, div_eq_mul_inv]
  rw [hAbs, hLCdiv, hCdiv, hErSource, hTSource]
  have hleft :
      ((Λ + 1) * g + Cχ * x * a) +
          ((Λ * Cχ * x + Λ) * g + Cχ * T * a + b) =
        D * g + Cχ * x * a + Cχ * T * a + b := by
    dsimp [D]
    ring
  rw [hleft]
  change D * g + Cχ * x * a + Cχ * T * a + b ≤
    10000 * (1 + CE) * (1 + Λ) ^ 2 * M * ((1 + x) * E) * (a + b)
  calc
    D * g + Cχ * x * a + Cχ * T * a + b ≤ 10000 * K := by
      linarith only [hDg, hCxA, hCTa, hbK, hK₀leK, hK0]
    _ = 10000 * (1 + CE) * (1 + Λ) ^ 2 * M * ((1 + x) * E) * (a + b) := by
      dsimp [K, K₀, L]
      ring

end GKEK.Internal.Regularity
