/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Frozen.Defs.hessMat

/-!
# FROZEN: `GKEK.MorseDoubleWell` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, lem:ek-morse-global (hypotheses) (line 2750).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- Hypotheses of lem:ek-morse-global: `U ∈ C²`, the standing assumptions (confinement, exactly
the two local minima), a unique critical point `q_*` at the communication height, which is
nondegenerate of index one, and `U ∈ C³` near `q_*`. -/
structure MorseDoubleWell (U : Pos d → ℝ) (qa qb qs : Pos d) (lam1 : ℝ) (e₀ : Pos d) : Prop where
  c2 : ContDiff ℝ 2 U
  standing : Standing U qa qb
  crit : fderiv ℝ U qs = 0
  height : U qs = Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
  unique : ∀ q, fderiv ℝ U q = 0 →
    U q = Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0) → q = qs
  index : MorseIndexOne (hessMat U qs) lam1 e₀
  c3 : ∃ ρ > 0, ContDiffOn ℝ 3 U (Metric.ball qs ρ)

end GKEK

end
