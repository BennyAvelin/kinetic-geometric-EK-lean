/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.phaseCuts

/-!
# FROZEN: `GKEK.cutP` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, def:ek-geometry (eq:ek-cut) (line 1799).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- The minimal cut `V_{ε,P}(A,B)` (eq:ek-cut): the `g_P`-surface measure is the image under
`P` of the Euclidean surface measure `μHE[2d-1]` in chart coordinates, so
`∫_Σ e^{-𝓗/ε} dσ_{g_P} = ∫_{P⁻¹Σ} e^{-𝓗(P y)/ε} dμHE[2d-1](y)`. -/
def cutP (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1) (U : Pos d → ℝ)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (A B : Set (Phase d)) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ Sg ∈ phaseCuts hd A B,
    ∫⁻ y in P.symm '' Sg, ENNReal.ofReal (Real.exp (-ham U (P y) / ε)) ∂μHE[2 * d - 1]

end GKEK

end
