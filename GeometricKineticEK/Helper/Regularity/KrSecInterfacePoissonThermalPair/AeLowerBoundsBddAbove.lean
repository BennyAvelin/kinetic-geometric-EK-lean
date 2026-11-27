/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! # Essential bounds for the thermal-scale interface -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace GKEK.Internal.Regularity

/-- A step in the proof of the translated strong Harnack pair containing the thermal origin; the
essential lower-bound quantity used in the thermal-scale estimate (with the interface argument
recorded) is bounded above. -/
theorem ae_lowerBounds_bddAbove {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (hμ : μ ≠ 0) (f : X → ℝ) :
    BddAbove {b : ℝ | ∀ᵐ x ∂μ, b ≤ f x} := by
  classical
  by_contra hnot
  have hlarge : ∀ n : ℕ, ∃ b ∈ {b : ℝ | ∀ᵐ x ∂μ, b ≤ f x}, (n : ℝ) < b := by
    intro n
    exact (not_bddAbove_iff.mp hnot) n
  choose b hb hbn using hlarge
  have hae : ∀ᵐ x ∂μ, ∀ n : ℕ, b n ≤ f x :=
    ae_all_iff.mpr (fun n => hb n)
  have hnebot : (ae μ).NeBot := ae_neBot.mpr hμ
  obtain ⟨x, hx⟩ :=
    @Filter.Eventually.exists X (fun x => ∀ n : ℕ, b n ≤ f x) (ae μ) hnebot hae
  obtain ⟨n, hn⟩ := exists_nat_gt (f x)
  have hnx : (n : ℝ) < f x := lt_of_lt_of_le (hbn n) (hx n)
  exact (not_lt_of_ge hnx.le) hn

end GKEK.Internal.Regularity
