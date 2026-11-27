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
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.wellMass
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Thm.ek_cusp
public import GeometricKineticEK.Frozen.Thm.Provider.ek_diffusive

/-!
# FROZEN: `GKEK.ek_diffusive` (SEALED)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, thm:ek-diffusive (line 400).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

namespace GKEK

variable {d : ℕ}

/-- **thm:ek-diffusive.** As for `ek_cusp`, `V₀` depends only on `U` and `B`. The chart
need not be oriented (see the approval notes). -/
theorem ek_diffusive (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0,
      ∀ (z n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))),
      DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY →
      Disjoint B (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ B, ham U x ≤ Hs - rs) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      Disjoint A (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))) →
      (∀ x ∈ A, ham U x ≤ Hs - rs) →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capDiff hd U P Hs a A B ε ∧ capDiff hd U P Hs a A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capDiff hd U P Hs a A B ε).toReal := by
  exact GKEK.Internal.ek_diffusive d hd0 hd U qa qb hU B

end GKEK

end
