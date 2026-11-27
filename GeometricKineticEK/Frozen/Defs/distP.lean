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
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# FROZEN: `GKEK.Raw.distP` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, def:ek-geometry (eq:ek-distance) (line 1799).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK.Raw

variable {d : ℕ}

/-- The weighted geodesic distance `d_{ε,P}(A,B)` (eq:ek-distance), with `P⁻¹ = Pinv`; used
only with `Pinv` the inverse of the chart equivalence `P`. -/
def distP (U : Pos d → ℝ) (Pinv : Phase d →L[ℝ] Chart (2 * d - 1)) (A B : Set (Phase d))
    (ε : ℝ) : ℝ≥0∞ :=
  ⨅ σ : {σ : ℝ → Phase d // AbsolutelyContinuousOnInterval σ 0 1 ∧ σ 0 ∈ A ∧ σ 1 ∈ B},
    ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (Real.exp (ham U (σ.1 t) / ε)) * ‖Pinv (deriv σ.1 t)‖ₑ

end GKEK.Raw

end
