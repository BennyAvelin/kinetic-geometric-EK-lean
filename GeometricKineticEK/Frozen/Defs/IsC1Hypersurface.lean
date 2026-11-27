/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Chart

/-!
# FROZEN: `GKEK.IsC1Hypersurface` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, def:ek-geometry (line 1799).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- `Σ ⊆ E` is a closed embedded `C¹` hypersurface without boundary: closed, and near each of
its points, in some orthonormal coordinates `ℝ × ℝ^m`, the graph of a `C¹` function. -/
def IsC1Hypersurface {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (Sg : Set E) (_hm : Module.finrank ℝ E = m + 1) : Prop :=
  IsClosed Sg ∧ ∀ z ∈ Sg, ∃ Ψ : E ≃ᵃⁱ[ℝ] Chart m, ∃ h : EuclideanSpace ℝ (Fin m) → ℝ,
    ContDiff ℝ 1 h ∧ ∃ V ∈ 𝓝 z, ∀ y ∈ V, (y ∈ Sg ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)

end GKEK

end
