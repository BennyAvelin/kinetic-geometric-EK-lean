/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Thm.Provider.defect_of_powers_exponent_iff


/-!
# FROZEN: `GKEK.defect_of_powers_exponent_iff` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, remark after lem:ek-defect-powers (line 2642).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- The remark after lem:ek-defect-powers: for `κ > 1`, an admissible `σ ∈ (0,1)` exists iff
`(r_j+1)/ℓ + ν_j > 1` for every `j`. -/
theorem defect_of_powers_exponent_iff (ℓ κ : ℝ) (hℓ : 1 ≤ ℓ) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j) :
    (∃ σ, 0 < σ ∧ σ < 1 ∧ 1 < σ * κ ∧ ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) ↔
      ∀ j, 1 < (r j + 1) / ℓ + ν j := by
  exact GKEK.Internal.defect_of_powers_exponent_iff ℓ κ hℓ hκ J r ν hr hν

end GKEK

end
