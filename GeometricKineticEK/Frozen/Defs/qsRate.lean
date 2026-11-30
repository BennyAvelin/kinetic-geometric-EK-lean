/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib


/-!
# FROZEN: `GKEK.qsRate` (FROZEN_LITERAL_DEFINITION)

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

/-- `μ = (√(γ²+4λ₁) − γ)/2` (eq:ek-quadratic-rate). -/
def qsRate (γ lam1 : ℝ) : ℝ := (Real.sqrt (γ ^ 2 + 4 * lam1) - γ) / 2

end GKEK

end
