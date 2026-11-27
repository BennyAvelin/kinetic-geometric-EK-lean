/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.distP
public import GeometricKineticEK.Frozen.Defs.cutP

/-!
# FROZEN: `GKEK.capDiff` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:geometric-capacity (line 383).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

namespace GKEK

variable {d : ℕ}

/-- `𝓖^D_ε(A,B) = ε a e^{H_*/ε} V_{ε,P}(A,B) / d_{ε,P}(A,B)` (eq:geometric-capacity). -/
def capDiff (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1) (U : Pos d → ℝ)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a : ℝ) (A B : Set (Phase d)) (ε : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (ε * a * Real.exp (Hs / ε)) * cutP hd U P A B ε /
    distP U (P.symm : Phase d →L[ℝ] Chart (2 * d - 1)) A B ε

end GKEK

end
