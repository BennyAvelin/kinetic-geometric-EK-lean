/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Fixed-σ threshold conditions for defect powers
-/

@[expose] public section

namespace GKEK.Internal.Examples.Defect

/-- The exponent threshold step in the proof of Lemma (lem:ek-defect-powers): the fixed-`σ` power
conditions are equivalent to the corresponding strict thresholds. -/
theorem exponent_threshold (ℓ κ : ℝ) (hℓ : 1 ≤ ℓ) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j) :
    ∀ σ : ℝ, 0 < σ → σ < 1 →
      ((1 < σ * κ ∧ ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) ↔
        (1 / κ < σ ∧ ∀ j, ℓ * (1 - ν j) / (r j + 1) < σ)) := by
  have _hν := hν
  intro σ hσ₀ hσ₁
  constructor
  · rintro ⟨hκσ, hterms⟩
    constructor
    · rw [div_lt_iff₀ (by linarith : 0 < κ)]
      simpa only [mul_comm] using hκσ
    · intro j
      have hpos : 0 < r j + 1 := by linarith [hr j]
      have hbase : 1 - ν j < (σ * (r j + 1)) / ℓ := by
        linarith only [hterms j]
      have hcross : ℓ * (1 - ν j) < σ * (r j + 1) :=
        (by
          simpa only [mul_comm] using
            (lt_div_iff₀ (by linarith : 0 < ℓ)).mp hbase)
      exact (div_lt_iff₀ hpos).2 hcross
  · rintro ⟨hκσ, hterms⟩
    constructor
    · rw [div_lt_iff₀ (by linarith : 0 < κ)] at hκσ
      simpa only [mul_comm] using hκσ
    · intro j
      have hpos : 0 < r j + 1 := by linarith [hr j]
      have hcross : ℓ * (1 - ν j) < σ * (r j + 1) :=
        (div_lt_iff₀ hpos).mp (hterms j)
      have hbase : 1 - ν j < (σ * (r j + 1)) / ℓ :=
        (lt_div_iff₀ (by linarith : 0 < ℓ)).mpr (by
          simpa only [mul_comm] using hcross)
      linarith only [hbase]

end GKEK.Internal.Examples.Defect

end
