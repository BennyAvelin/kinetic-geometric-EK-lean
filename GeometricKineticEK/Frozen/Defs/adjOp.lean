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
public import GeometricKineticEK.Frozen.Defs.gradQ
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.lapP

/-!
# FROZEN: `GKEK.adjOp` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:adjoint (line 126).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- The formal Gibbs adjoint
`𝓛*_ε ψ = -p·∇_q ψ + (∇U - γ p)·∇_p ψ + γ ε Δ_p ψ` (eq:adjoint), applied to a test function
on time × phase space; `∇U` is the a.e. gradient (`gradient`, zero where `U` is not
differentiable). -/
def adjOp (U : Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  -inner ℝ z.2.p (gradQ ψ z) + inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP ψ z)
    + γ * ε * lapP ψ z

end GKEK

end
