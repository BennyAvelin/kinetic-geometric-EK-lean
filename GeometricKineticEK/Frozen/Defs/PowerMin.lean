/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# FROZEN: `GKEK.PowerMin` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, cor:ek-power (well expansion) (line 2490).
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

/-- Hypothesis of cor:ek-power: `U(q_a+y) = U(q_a) + Σ c_j|y_j|^{β_j} + o(Σ|y_j|^{β_j})`,
`c_j > 0`, `β_j ≥ 1`. -/
def PowerMin (U : Pos d → ℝ) (qa : Pos d) (c β : Fin d → ℝ) : Prop :=
  (∀ j, 0 < c j) ∧ (∀ j, 1 ≤ β j) ∧
    (fun y : Pos d => U (qa + y) - U qa - ∑ j, c j * |WithLp.ofLp y j| ^ β j)
      =o[𝓝 0] fun y => ∑ j, |WithLp.ofLp y j| ^ β j

end GKEK

end
