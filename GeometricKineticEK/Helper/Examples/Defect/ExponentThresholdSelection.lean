/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Finite exponent selection for the defect estimate.
-/

@[expose] public noncomputable section

set_option linter.style.longLine false

namespace GKEK.Internal.Examples.Defect

/-- The exponent selection step in the proof of Lemma (lem:ek-defect-powers). -/
theorem exponent_threshold_selection (ℓ κ : ℝ) (hℓ : 1 ≤ ℓ) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (_hν : ∀ j, 0 ≤ ν j)
    (hthreshold : ∀ j, 1 < (r j + 1) / ℓ + ν j) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ 1 < σ * κ ∧
      ∀ j, 1 < σ * (r j + 1) / ℓ + ν j := by
  have hℓpos : 0 < ℓ := by linarith
  have hκpos : 0 < κ := by linarith
  have hbase : 1 / κ < 1 := by
    rw [div_lt_one hκpos]
    exact hκ
  have hthreshold_lt (j : Fin J) : ℓ * (1 - ν j) / (r j + 1) < 1 := by
    have hjden : 0 < r j + 1 := by linarith [hr j]
    have hratio : 1 - ν j < (r j + 1) / ℓ := by linarith [hthreshold j]
    have hmul : (1 - ν j) * ℓ < r j + 1 := (lt_div_iff₀ hℓpos).mp hratio
    have hnum : ℓ * (1 - ν j) < r j + 1 := by simpa [mul_comm] using hmul
    exact (div_lt_iff₀ hjden).2 (by simpa using hnum)
  let bounds : Finset ℝ :=
    insert (1 / κ) (Finset.univ.image fun j : Fin J => ℓ * (1 - ν j) / (r j + 1))
  have hbounds_nonempty : bounds.Nonempty := by
    exact ⟨1 / κ, Finset.mem_insert_self _ _⟩
  let b : ℝ := bounds.max' hbounds_nonempty
  have hb_lt : b < 1 := by
    change bounds.max' hbounds_nonempty < 1
    rw [Finset.max'_lt_iff]
    intro x hx
    rcases Finset.mem_insert.mp hx with hxbase | hximage
    · simpa [hxbase] using hbase
    · rcases Finset.mem_image.mp hximage with ⟨j, _, hxeq⟩
      rw [← hxeq]
      exact hthreshold_lt j
  have hbase_le : 1 / κ ≤ b := by
    apply Finset.le_max' bounds (1 / κ)
    exact Finset.mem_insert_self _ _
  have hthreshold_le (j : Fin J) : ℓ * (1 - ν j) / (r j + 1) ≤ b := by
    apply Finset.le_max' bounds _
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨j, Finset.mem_univ j, rfl⟩
  let σ : ℝ := (b + 1) / 2
  have hbσ : b < σ := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by dsimp [σ]; linarith
  have hσ0 : 0 < σ := by
    have : 0 < 1 / κ := by positivity
    dsimp [σ]
    linarith
  refine ⟨σ, hσ0, hσ1, ?_, ?_⟩
  · have hdiv : (1 / κ) * κ = 1 := by field_simp
    calc
      1 = (1 / κ) * κ := hdiv.symm
      _ < σ * κ := mul_lt_mul_of_pos_right (lt_of_le_of_lt hbase_le hbσ) hκpos
  · intro j
    have hjden : 0 < r j + 1 := by linarith [hr j]
    have hmul : ℓ * (1 - ν j) < σ * (r j + 1) := by
      have ht : ℓ * (1 - ν j) / (r j + 1) < σ :=
        lt_of_le_of_lt (hthreshold_le j) hbσ
      exact (div_lt_iff₀ hjden).mp ht
    have hscaled : (1 - ν j) < σ * (r j + 1) / ℓ := by
      apply (lt_div_iff₀ hℓpos).2
      simpa [mul_comm] using hmul
    linarith

end GKEK.Internal.Examples.Defect

end
