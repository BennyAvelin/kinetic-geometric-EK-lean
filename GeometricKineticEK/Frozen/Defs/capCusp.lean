/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.configCuts

/-!
# FROZEN: `GKEK.capCusp` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, sh:eq:geometric-capacity (line 371).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- `𝓖^C_ε(A,B) = ε (2πε)^{(d-1)/2} inf_{Σ ∈ 𝓢_q(A,B)} ∫_Σ e^{-U/ε} dσ`. -/
def capCusp (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (A B : Set (Phase d)) (ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
    ⨅ Sg ∈ configCuts hd U A B, ∫⁻ q in Sg, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1]

end GKEK

end
