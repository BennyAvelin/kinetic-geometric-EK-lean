/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.Mgamma

/-!
# FROZEN: `GKEK.DiffChart` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, eq:ek-chart (line 309).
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

/-- COPY OF field `chart` of frozen `DiffusiveSaddle` (eq:ek-chart). -/
def DiffChart (γ : ℝ) (n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (a : ℝ) : Prop :=
  ‖n‖ = 1 ∧ n.p ≠ 0 ∧ (∀ y, inner ℝ n (E y) = 0) ∧ a = γ * ‖n.p‖ ^ 2 ∧
    ∀ s y, P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • Mγ γ n) + E y

end GKEK

end
