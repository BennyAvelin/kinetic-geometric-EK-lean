/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Chart

/-!
# FROZEN: `GKEK.bridge` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:ek-neck (line 335).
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

/-- The diffusive bridge `𝓝 = Φ(I × Y)` (eq:ek-neck). -/
def bridge (z : Phase d) (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) : Set (Phase d) :=
  (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))

end GKEK

end
