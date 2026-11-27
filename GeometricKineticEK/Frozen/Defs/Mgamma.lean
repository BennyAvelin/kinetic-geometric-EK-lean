/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Phase_mk

/-!
# FROZEN: `GKEK.Mγ` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:ek-matrices (line 302).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- The matrices `S_γ`, `M_γ` (eq:ek-matrices) acting on phase space:
`M_γ (q,p) = (p, -q + γ p)`. -/
def Mγ (γ : ℝ) (x : Phase d) : Phase d := Phase.mk x.p (-x.q + γ • x.p)

end GKEK

end
