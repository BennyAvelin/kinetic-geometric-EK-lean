/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # Uniform chart radius for the local Hölder interface -/

@[expose] public section

namespace GKEK.Internal.Regularity

/-- A step in the proof of the Hölder estimate on strict cylinder pairs; the uniform margin choice,
for the interface. -/
theorem localHolderChartRadius (r₁ r₀ : ℝ) (hr₁ : 0 < r₁) (hr : r₁ < r₀) :
    ∃ (h : ℝ) (hh : 0 < h), h ≤ 1 ∧
      ∀ {d : ℕ} (z₀ a : ℝ × GKEK.Phase d),
        a ∈ GKEK.kineticCylinder r₁ hr₁ z₀ →
          GKEK.kineticCylinder (2 * h) (by positivity) a ⊆
            GKEK.kineticCylinder r₀ (lt_trans hr₁ hr) z₀ := by
  have hr₀ : 0 < r₀ := lt_trans hr₁ hr
  let timeMargin : ℝ := r₀ ^ 2 - r₁ ^ 2
  have htimeMargin : 0 < timeMargin := by
    dsimp [timeMargin]
    have hfactor := mul_pos (sub_pos.mpr hr) (add_pos hr₀ hr₁)
    nlinarith
  let positionMargin : ℝ := (r₀ ^ 3 - r₁ ^ 3) / (1 + r₁)
  have hpositionMargin : 0 < positionMargin := by
    have hfactor : 0 < r₀ ^ 2 + r₀ * r₁ + r₁ ^ 2 := by positivity
    have hcube : 0 < r₀ ^ 3 - r₁ ^ 3 := by
      have hprod := mul_pos (sub_pos.mpr hr) hfactor
      nlinarith
    dsimp [positionMargin]
    exact div_pos hcube (by linarith)
  let h : ℝ := min (1 / 4) (min ((r₀ - r₁) / 4)
    (min (Real.sqrt timeMargin / 4) (Real.sqrt positionMargin / 4)))
  have hh : 0 < h := by
    dsimp [h]
    positivity
  have hhQuarter : h ≤ 1 / 4 := by
    dsimp [h]
    exact min_le_left _ _
  have hhVelocity : h ≤ (r₀ - r₁) / 4 := by
    dsimp [h]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hhTime : h ≤ Real.sqrt timeMargin / 4 := by
    dsimp [h]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hhPosition : h ≤ Real.sqrt positionMargin / 4 := by
    dsimp [h]
    exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  have htwoltOne : 2 * h < 1 := by
    have := hhQuarter
    linarith
  have htwoltVelocity : 2 * h < r₀ - r₁ := by
    have := hhVelocity
    linarith
  have htwoltSqrtTime : 2 * h < Real.sqrt timeMargin := by
    have hsqrt : 0 < Real.sqrt timeMargin := by positivity
    have := hhTime
    linarith
  have htime : (2 * h) ^ 2 < timeMargin := by
    have hprod : 0 < (Real.sqrt timeMargin - 2 * h) * (Real.sqrt timeMargin + 2 * h) :=
      mul_pos (sub_pos.mpr htwoltSqrtTime) (by positivity)
    nlinarith [Real.sq_sqrt (le_of_lt htimeMargin), hprod]
  have htwoltSqrtPosition : 2 * h < Real.sqrt positionMargin := by
    have hsqrt : 0 < Real.sqrt positionMargin := by positivity
    have := hhPosition
    linarith
  have hpositionSquared : (2 * h) ^ 2 < positionMargin := by
    have hprod :
        0 < (Real.sqrt positionMargin - 2 * h) * (Real.sqrt positionMargin + 2 * h) :=
      mul_pos (sub_pos.mpr htwoltSqrtPosition) (by positivity)
    nlinarith [Real.sq_sqrt (le_of_lt hpositionMargin), hprod]
  have hposition : (2 * h) ^ 2 * (1 + r₁) < r₀ ^ 3 - r₁ ^ 3 := by
    have hden : 0 < 1 + r₁ := by linarith
    have hmul := (lt_div_iff₀ hden).mp hpositionSquared
    simpa [positionMargin] using hmul
  refine ⟨h, hh, by linarith [hhQuarter], ?_⟩
  intro d z₀ a ha
  change z₀.1 - r₁ ^ 2 < a.1 ∧ a.1 ≤ z₀.1 ∧
      ‖a.2.q - z₀.2.q - (a.1 - z₀.1) • z₀.2.p‖ < r₁ ^ 3 ∧
      ‖a.2.p - z₀.2.p‖ < r₁ at ha
  rcases ha with ⟨haBottom, haTop, haPosition, haVelocity⟩
  intro z hz
  change a.1 - (2 * h) ^ 2 < z.1 ∧ z.1 ≤ a.1 ∧
      ‖z.2.q - a.2.q - (z.1 - a.1) • a.2.p‖ < (2 * h) ^ 3 ∧
      ‖z.2.p - a.2.p‖ < 2 * h at hz
  rcases hz with ⟨hzBottom, hzTop, hzPosition, hzVelocity⟩
  change z₀.1 - r₀ ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
      ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r₀ ^ 3 ∧
      ‖z.2.p - z₀.2.p‖ < r₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hdecomp :
        z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p =
          (z.2.q - a.2.q - (z.1 - a.1) • a.2.p) +
            (a.2.q - z₀.2.q - (a.1 - z₀.1) • z₀.2.p) +
            (z.1 - a.1) • (a.2.p - z₀.2.p) := by
      rw [show z.1 - z₀.1 = (z.1 - a.1) + (a.1 - z₀.1) by ring,
        add_smul, sub_smul]
      module
    have habsTime : |z.1 - a.1| < (2 * h) ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hzTop)]
      linarith
    have hcross :
        ‖(z.1 - a.1) • (a.2.p - z₀.2.p)‖ < (2 * h) ^ 2 * r₁ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |z.1 - a.1| * ‖a.2.p - z₀.2.p‖ ≤ (2 * h) ^ 2 * ‖a.2.p - z₀.2.p‖ :=
          mul_le_mul_of_nonneg_right habsTime.le (norm_nonneg _)
        _ < (2 * h) ^ 2 * r₁ := mul_lt_mul_of_pos_left haVelocity (by positivity)
    have hpositionSum :
        (2 * h) ^ 3 + (2 * h) ^ 2 * r₁ < r₀ ^ 3 - r₁ ^ 3 := by
      calc
        (2 * h) ^ 3 + (2 * h) ^ 2 * r₁ = (2 * h) ^ 2 * (2 * h + r₁) := by ring
        _ < (2 * h) ^ 2 * (1 + r₁) :=
          mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ < r₀ ^ 3 - r₁ ^ 3 := hposition
    rw [hdecomp]
    calc
      _ ≤ ‖(z.2.q - a.2.q - (z.1 - a.1) • a.2.p) +
          (a.2.q - z₀.2.q - (a.1 - z₀.1) • z₀.2.p)‖ +
            ‖(z.1 - a.1) • (a.2.p - z₀.2.p)‖ := norm_add_le _ _
      _ ≤ (‖z.2.q - a.2.q - (z.1 - a.1) • a.2.p‖ +
          ‖a.2.q - z₀.2.q - (a.1 - z₀.1) • z₀.2.p‖) +
            ‖(z.1 - a.1) • (a.2.p - z₀.2.p)‖ := by
          exact add_le_add (norm_add_le _ _) le_rfl
      _ < (2 * h) ^ 3 + r₁ ^ 3 + (2 * h) ^ 2 * r₁ := by
          exact add_lt_add (add_lt_add hzPosition haPosition) hcross
      _ < r₀ ^ 3 := by nlinarith [hpositionSum]
  · calc
      ‖z.2.p - z₀.2.p‖ = ‖(z.2.p - a.2.p) + (a.2.p - z₀.2.p)‖ := by
        congr 1
        abel
      _ ≤ ‖z.2.p - a.2.p‖ + ‖a.2.p - z₀.2.p‖ := norm_add_le _ _
      _ < 2 * h + r₁ := add_lt_add hzVelocity haVelocity
      _ < r₀ := by linarith

end GKEK.Internal.Regularity
