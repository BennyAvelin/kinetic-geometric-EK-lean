/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib


/-!
# FROZEN: `GKEK.powerKappa` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, cor:ek-power (kappa_a) (line 2490).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- `κ_a = ∏_j 2Γ(1+β_j⁻¹) c_j^{-1/β_j}` (cor:ek-power). -/
def powerKappa (c β : Fin d → ℝ) : ℝ :=
  ∏ j, 2 * Real.Gamma (1 + (β j)⁻¹) * c j ^ (-(β j)⁻¹)

end GKEK

end
