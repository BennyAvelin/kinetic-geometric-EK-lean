/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# FROZEN: `GKEK.Raw.commHeight` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:communication-height (line 130).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK.Raw

variable {d : ℕ}

/-- Communication height `𝓗(x_a; x_b)` (eq:communication-height). The real infimum and
supremum represent the source quantity for continuous `U`, which is the only case used. -/
def commHeight (U : Pos d → ℝ) (xa xb : Phase d) : ℝ :=
  ⨅ σ : {σ : C(unitInterval, Phase d) // σ 0 = xa ∧ σ 1 = xb},
    ⨆ t : unitInterval, ham U (σ.1 t)

end GKEK.Raw

end
