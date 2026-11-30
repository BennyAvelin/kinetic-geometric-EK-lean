/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.CuspSepData

/-!
# FROZEN: `GKEK.CuspSaddleSep` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, thm:ek-separable (line 2461).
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

/-- The separable cusp saddle of thm:ek-separable: some data satisfy `CuspSepData`. -/
def CuspSaddleSep (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) : Prop :=
  ∃ (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Hs a₀ r₀ rs : ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (ω : ℝ → ℝ),
    CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g G ω

end GKEK

end
