/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Comparator challenge for `GKEK.defect_of_powers_exponent_iff`

Source `remark after lem:ek-defect-powers` in `manuscript/manuscript.tex`.

The statement and its context are copied from
`GeometricKineticEK/Frozen/Thm/defect_of_powers_exponent_iff.lean`.
The imports give the frozen definitions used by the statement. The proof is the single
intentional `sorry` of this file.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

theorem defect_of_powers_exponent_iff (ℓ κ : ℝ) (hℓ : 1 ≤ ℓ) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j) :
    (∃ σ, 0 < σ ∧ σ < 1 ∧ 1 < σ * κ ∧ ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) ↔
      ∀ j, 1 < (r j + 1) / ℓ + ν j := by
  sorry

end GKEK

end
