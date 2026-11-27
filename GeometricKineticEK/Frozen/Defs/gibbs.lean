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
# FROZEN: `GKEK.gibbs` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:gibbs (line 114).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- The unnormalized Gibbs measure `μ_ε = e^{-𝓗/ε} dq dp` (eq:gibbs). -/
def gibbs (U : Pos d → ℝ) (ε : ℝ) : Measure (Phase d) :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp (-ham U x / ε))

end GKEK

end
