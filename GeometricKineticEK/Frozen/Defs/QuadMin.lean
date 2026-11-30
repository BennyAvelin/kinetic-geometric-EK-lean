/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# FROZEN: `GKEK.QuadMin` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:quadratic-minima (line 924).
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

/-- eq:quadratic-minima: `U(q_a+z) = U(q_a) + ½ zᵀQ_a z + o(|z|²)`, `Q_a = Q_aᵀ > 0`.
`Q_a` is a real matrix in the standard coordinates of `ℝ^d`. -/
def QuadMin (U : Pos d → ℝ) (qa : Pos d) (Qa : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Qa.PosDef ∧
    (fun z : Pos d => U (qa + z) - U qa - (1 / 2) * (WithLp.ofLp z ⬝ᵥ Qa *ᵥ WithLp.ofLp z))
      =o[𝓝 0] fun z => ‖z‖ ^ 2

end GKEK

end
