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

/-!
# FROZEN: `GKEK.tiltedEllipsoid` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:terminals (line 138).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Tilted ellipsoid `{|q - q₀|² + |p + θ(q - q₀)|² ≤ r²}` (eq:terminals). -/
def tiltedEllipsoid (q₀ : Pos d) (θ r : ℝ) : Set (Phase d) :=
  {x | ‖x.q - q₀‖ ^ 2 + ‖x.p + θ • (x.q - q₀)‖ ^ 2 ≤ r ^ 2}

end GKEK

end
