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
public import GeometricKineticEK.Frozen.Defs.qsTilt

/-!
# FROZEN: `GKEK.qsNormal` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, subsec:ek-quadratic (chart normal) (line 2676).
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

/-- `𝐧 = (r_γ e, e)/√(1+r_γ²)` for the unit unstable eigenvector `e` (paper: `e = e₁`). -/
def qsNormal (γ lam1 : ℝ) (e : Pos d) : Phase d :=
  (Real.sqrt (1 + qsTilt γ lam1 ^ 2))⁻¹ • Phase.mk (qsTilt γ lam1 • e) e

end GKEK

end
