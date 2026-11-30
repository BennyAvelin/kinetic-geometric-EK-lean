/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.powerKappa

/-!
# FROZEN: `GKEK.powerNumer` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:ek-power (line 2501).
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

/-- Explicit power-well numerator `(2π)^{d/2} κ_a ε^{d/2+σ} e^{-U(q_a)/ε}` (eq:ek-power). -/
def powerNumer {d : ℕ} (U : Pos d → ℝ) (qa : Pos d) (c β : Fin d → ℝ) (ε : ℝ) : ℝ :=
  (2 * Real.pi) ^ ((d : ℝ) / 2) * powerKappa c β * ε ^ ((d : ℝ) / 2 + ∑ j, (β j)⁻¹) *
    Real.exp (-U qa / ε)

end GKEK

end
