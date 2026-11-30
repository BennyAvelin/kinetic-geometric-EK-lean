/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# FROZEN: `GKEK.quadNumer` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:ek-quadratic (line 2474).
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

/-- Explicit quadratic-well numerator `(2πε)^d e^{-U(q_a)/ε}/√det Q_a` (eq:ek-quadratic). -/
def quadNumer {d : ℕ} (U : Pos d → ℝ) (qa : Pos d) (Qa : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  (2 * Real.pi * ε) ^ (d : ℝ) * Real.exp (-U qa / ε) / Real.sqrt Qa.det

end GKEK

end
