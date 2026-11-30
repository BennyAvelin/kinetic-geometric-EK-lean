/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# FROZEN: `GKEK.QuadSaddleExpansion` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:ek-quadratic-expansion (line 2670).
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

/-- eq:ek-quadratic-expansion with `U` of class `C³` near `q_*`: `U(q_*+ξ) = H_* + ½ξᵀAξ + O(|ξ|³)`. -/
def QuadSaddleExpansion (U : Pos d → ℝ) (qs : Pos d) (Hs : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) :
    Prop :=
  (∃ ρ > 0, ContDiffOn ℝ 3 U (Metric.ball qs ρ)) ∧
    (fun ξ : Pos d => U (qs + ξ) - Hs - (1 / 2) * (WithLp.ofLp ξ ⬝ᵥ A *ᵥ WithLp.ofLp ξ))
      =O[𝓝 0] fun ξ => ‖ξ‖ ^ 3

end GKEK

end
