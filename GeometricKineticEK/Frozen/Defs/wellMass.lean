/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# FROZEN: `GKEK.wellMass` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:ek-cusp-time; eq:ek-diffusive-time (line 395).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Numerator `(2πε)^{d/2} ∫_{B_d(q_a,r)} e^{-U/ε} dq` of eq:ek-cusp-time / eq:ek-diffusive-time. -/
def wellMass (U : Pos d → ℝ) (qa : Pos d) (r ε : ℝ) : ℝ :=
  (2 * Real.pi * ε) ^ ((d : ℝ) / 2) * ∫ q in Metric.ball qa r, Real.exp (-U q / ε)

end GKEK

end
