/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib


/-!
# FROZEN: `GKEK.psZtr` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, sh:subsec:flat-power (Z_tr) (line 2810).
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

/-- `Z_{tr,ε} = (2πε)^{(d-1)/2} ∫_{U_⊥<ρ} e^{-U_⊥/ε} dq'`; it equals `1` when `d = 1`,
`Uperp 0 = 0` and `0 < ρ`, since zero-dimensional Euclidean volume has mass `1`. -/
def psZtr (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (ρ ε : ℝ) : ℝ :=
  (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2) * ∫ y in {y | Uperp y < ρ}, Real.exp (-Uperp y / ε)

end GKEK

end
