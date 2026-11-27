/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Phase_mk

/-!
# FROZEN: `GKEK.gradQ` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:adjoint (line 126).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Partial gradient in `q` of a function on time × phase space. -/
def gradQ (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : Pos d :=
  gradient (fun q => ψ (z.1, Phase.mk q z.2.p)) z.2.q

end GKEK

end
