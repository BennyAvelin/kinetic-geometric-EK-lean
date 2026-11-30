/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# FROZEN: `GKEK.MorseIndexOne` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, subsec:ek-quadratic (line 2665).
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

/-- Nondegenerate saddle Hessian with exactly one negative eigenvalue `-λ₁` and unit
eigenvector `e`: `A` symmetric, `A e = -λ₁ e`, and `A` positive definite on `e^⊥`
(equivalent to: nonsingular with Morse index one). -/
def MorseIndexOne (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : Pos d) : Prop :=
  A.IsSymm ∧ 0 < lam1 ∧ ‖e‖ = 1 ∧ A *ᵥ WithLp.ofLp e = (-lam1) • WithLp.ofLp e ∧
    ∀ v : Pos d, inner ℝ v e = 0 → v ≠ 0 → 0 < WithLp.ofLp v ⬝ᵥ A *ᵥ WithLp.ofLp v

end GKEK

end
