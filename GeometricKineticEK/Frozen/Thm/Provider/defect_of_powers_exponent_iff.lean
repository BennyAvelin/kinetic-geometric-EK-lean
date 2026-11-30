/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
import GeometricKineticEK.Helper.Examples.Defect.ExponentThresholdSelection
import GeometricKineticEK.Helper.Examples.Defect.LemEkDefectPowersExponentThreshold

/-!
# Provider for the frozen anchor `GKEK.defect_of_powers_exponent_iff`

The provider proves `GKEK.Internal.defect_of_powers_exponent_iff` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/defect_of_powers_exponent_iff.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

/-- Provider for the exponent remark step in the proof of Lemma (lem:ek-defect-powers).

For a finite family, a single admissible exponent exists exactly when every
unscaled exponent threshold is strict. -/
theorem defect_of_powers_exponent_iff (ℓ κ : ℝ) (hℓ : 1 ≤ ℓ) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j) :
    (∃ σ, 0 < σ ∧ σ < 1 ∧ 1 < σ * κ ∧ ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) ↔
      ∀ j, 1 < (r j + 1) / ℓ + ν j := by
  constructor
  · rintro ⟨σ, hσ0, hσ1, hσκ, hterms⟩
    have hthresholds :=
      (GKEK.Internal.Examples.Defect.exponent_threshold ℓ κ hℓ hκ J r ν hr hν σ hσ0 hσ1).mp
        ⟨hσκ, hterms⟩
    intro j
    have hden : 0 < r j + 1 := by linarith [hr j]
    have hℓpos : 0 < ℓ := by linarith
    have hnum : ℓ * (1 - ν j) < r j + 1 := by
      calc
        ℓ * (1 - ν j) < σ * (r j + 1) :=
          (div_lt_iff₀ hden).mp (hthresholds.2 j)
        _ < 1 * (r j + 1) := mul_lt_mul_of_pos_right hσ1 hden
        _ = r j + 1 := by ring
    have hratio : 1 - ν j < (r j + 1) / ℓ := by
      apply (lt_div_iff₀ hℓpos).2
      simpa only [mul_comm] using hnum
    linarith only [hratio]
  · exact GKEK.Internal.Examples.Defect.exponent_threshold_selection
      ℓ κ hℓ hκ J r ν hr hν

end GKEK.Internal
