/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution

/-!
# FROZEN: `GKEK.Raw.hitTime` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:ek-t-selection (line 153).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK.Raw

variable {d : ℕ}

/-- The analytic mean hitting time `T_ε(x) = lim_{t→∞} lim_{k→∞} ∫_0^t w_k(s,x) ds`
(eq:ek-t-selection), for a family `w k` of penalized solutions. The solutions take values in
`[0,1]` and decrease in `k`, so the limits are the infimum over `k` and the supremum over `t`.
This is a raw formula: it agrees with the source iterated limits for families of penalized
solutions (`IsPenalizedSolution`) at points outside `B`, which is the only use. -/
def hitTime (w : ℝ → ℝ → Phase d → ℝ) (x : Phase d) : ℝ≥0∞ :=
  ⨆ t : ℝ≥0, ⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal (∫ s in (0 : ℝ)..t, w k s x)

end GKEK.Raw

end
