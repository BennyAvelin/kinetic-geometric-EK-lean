/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# FROZEN: `GKEK.Standing` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:confinement (line 107).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Standing assumptions of the introduction: `U ∈ W^{1,∞}_loc` (locally Lipschitz
representative), confinement (eq:confinement), and exactly the two local minima
`q_a ≠ q_b`. -/
structure Standing (U : Pos d → ℝ) (qa qb : Pos d) : Prop where
  lip : LocallyLipschitz U
  nonneg : ∀ q, 0 ≤ U q
  coercive : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q
  ne : qa ≠ qb
  minima : {q | IsLocalMin U q} = {qa, qb}

end GKEK

end
