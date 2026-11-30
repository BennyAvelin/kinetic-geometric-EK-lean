/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.qsTilt

/-!
# FROZEN: `GKEK.qsDiff` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:ek-quadratic-rate (line 2676).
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

/-- `a = γ/(1+r_γ²)`. -/
def qsDiff (γ lam1 : ℝ) : ℝ := γ / (1 + qsTilt γ lam1 ^ 2)

end GKEK

end
