/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# FROZEN: `GKEK.IsTest` (FROZEN_LITERAL_DEFINITION, version 2)

Author-approved on 2026-11-19; version 2 (order `∞` instead of `⊤`) author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, ca:eq:kinetic-cauchy-weak (line 3155).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian ContDiff

namespace GKEK

variable {d : ℕ}

/-- Test functions: smooth (`C^∞`, order `∞`) with compact support on `ℝ × ℝ^{2d}`.

Version 2 (2026-11-19). Version 1 wrote `ContDiff ℝ ⊤`, which in the pinned Mathlib means
analytic (`⊤ = ω` in `ℕ∞ω`); with compact support that admits only `ψ = 0`. -/
def IsTest (ψ : ℝ × Phase d → ℝ) : Prop := ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ

end GKEK

end
