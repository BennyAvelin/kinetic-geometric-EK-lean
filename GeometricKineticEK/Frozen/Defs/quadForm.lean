/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib


/-!
# FROZEN: `GKEK.quadForm` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, sh:cor:cusp-time (line 2527).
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

/-- The quadratic transverse profile `G(q') = ½ q'ᵀQ_⊥q'`. -/
def quadForm {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * (WithLp.ofLp y ⬝ᵥ Q *ᵥ WithLp.ofLp y)

end GKEK

end
