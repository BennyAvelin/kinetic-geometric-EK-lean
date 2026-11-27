/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.IsC1Domain
public import GeometricKineticEK.Frozen.Defs.projQ

/-!
# FROZEN: `GKEK.configCuts` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, sh:def:cuts (line 1297).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Configuration cuts `𝓢_q(A,B)`: boundaries of `C¹` domains `O` with `π_q A ⊆ O`,
`π_q B ⊆ ℝ^d \ cl O`, and finite weighted area for all small `ε`. -/
def configCuts (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (A B : Set (Phase d)) : Set (Set (Pos d)) :=
  {Sg | ∃ O : Set (Pos d), Sg = frontier O ∧ IsC1Domain O hd ∧ projQ A ⊆ O ∧
    projQ B ⊆ (closure O)ᶜ ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∫⁻ q in Sg, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ∞}

end GKEK

end
