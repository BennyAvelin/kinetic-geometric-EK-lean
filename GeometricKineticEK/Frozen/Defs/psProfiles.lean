/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.psL
public import GeometricKineticEK.Frozen.Defs.psTransverse
public import GeometricKineticEK.Frozen.Defs.psDir

/-!
# FROZEN: `GKEK.psProfiles` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, sh:subsec:flat-power (line 2810).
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

/-- The degenerate-saddle profiles of Section `sh:subsec:flat-power`:
`g(s) = Λα^m|s|^m`, `α = L/γ`, and `G = c_* t² + U_⊥(q') + |p'|²/2`, `c_* = γ²/(2L²)`, where for
`y ∈ ℝ^{2d-1}`, `t(y) = ⟪E y, (−e₁, γe₁)/L⟫`, `q'(y)`, `p'(y)` are the `ℝ^{d-1}` parts of
`Ψ.linear (E y).q`, `Ψ.linear (E y).p`. -/
def psProfiles (γ Λ m : ℝ) (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1))
    (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d) :
    (ℝ → ℝ) × (EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) :=
  (fun s => Λ * (psL γ / γ) ^ m * |s| ^ m,
   fun y =>
     γ ^ 2 / (2 * psL γ ^ 2) * (inner ℝ (E y) (psTransverse γ (psDir Ψ))) ^ 2 +
       Uperp (WithLp.ofLp (Ψ.linearIsometryEquiv (E y).q)).2 +
       ‖(WithLp.ofLp (Ψ.linearIsometryEquiv (E y).p)).2‖ ^ 2 / 2)

end GKEK

end
