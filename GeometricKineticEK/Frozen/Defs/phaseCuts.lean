/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.IsC1Hypersurface

/-!
# FROZEN: `GKEK.phaseCuts` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, def:ek-geometry (line 1799).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Phase-space cuts `𝓢(A,B)` (def:ek-geometry): closed embedded `C¹` hypersurfaces without
boundary in `ℝ^{2d} \ (A ∪ B)` meeting every absolutely continuous path from `A` to `B`. -/
def phaseCuts (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1) (A B : Set (Phase d)) :
    Set (Set (Phase d)) :=
  {Sg | IsC1Hypersurface Sg hd ∧ Disjoint Sg (A ∪ B) ∧
    ∀ σ : ℝ → Phase d, AbsolutelyContinuousOnInterval σ 0 1 → σ 0 ∈ A → σ 1 ∈ B →
      ∃ t ∈ Icc (0 : ℝ) 1, σ t ∈ Sg}

end GKEK

end
