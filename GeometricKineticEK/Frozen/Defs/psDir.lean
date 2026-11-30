/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Chart

/-!
# FROZEN: `GKEK.psDir` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, sh:subsec:flat-power (line 2810).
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

/-- The unstable configuration direction `e₁`: the image of the first chart axis under the
inverse of the linear part of `Ψ`. -/
def psDir (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) : Pos d :=
  Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (1, 0))

end GKEK

end
