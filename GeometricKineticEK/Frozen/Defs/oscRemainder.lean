/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib


/-!
# FROZEN: `GKEK.oscRemainder` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, sec:ek-examples (value-bound counterexample) (line 2649).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- The scalar remainder `r(s) = ¼ s⁴ sin(s⁻²)`, `r(0) = 0`. -/
def oscRemainder (s : ℝ) : ℝ := if s = 0 then 0 else s ^ 4 * Real.sin (s ^ 2)⁻¹ / 4

end GKEK

end
