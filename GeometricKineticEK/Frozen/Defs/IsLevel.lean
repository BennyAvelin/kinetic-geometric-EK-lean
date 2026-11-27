/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.commHeight

/-!
# FROZEN: `GKEK.IsLevel` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:communication-height (level lambda) (line 134).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

namespace GKEK

variable {d : ℕ}

/-- The level `λ` of the introduction: `max(U(q_a),U(q_b)) < λ < 𝓗(x_a;x_b)`. -/
def IsLevel (U : Pos d → ℝ) (qa qb : Pos d) (lam : ℝ) : Prop :=
  max (U qa) (U qb) < lam ∧ lam < commHeight U (Phase.mk qa 0) (Phase.mk qb 0)

end GKEK

end
