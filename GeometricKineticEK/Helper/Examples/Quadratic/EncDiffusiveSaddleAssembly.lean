/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffDefect

/-!
# Assembly of the frozen diffusive saddle clauses
-/

@[expose] public section

namespace GKEK.Internal.Examples.Quadratic

variable {d : ℕ}

/-- Assemble the frozen diffusive saddle from its chart, profile, global and defect clauses. -/
theorem encDiffusiveSaddleAssembly
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) :
    GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I ↔
      GKEK.DiffChart γ n E P a ∧
        ∃ (r₀ : ℝ) (g : ℝ → ℝ)
          (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ),
          GKEK.DiffProfiles U z P Hs rs I r₀ g G ω ∧
            GKEK.DiffGlobal U qa qb z n P Hs rs I g ∧
              ∃ δ, GKEK.DiffDefect U z P Hs I g G δ := by
  constructor
  · rintro ⟨hc, hp⟩
    refine ⟨hc, ?_⟩
    simpa only [GKEK.DiffProfiles, GKEK.DiffGlobal, GKEK.DiffDefect, and_assoc] using hp
  · rintro ⟨hc, hp⟩
    refine ⟨hc, ?_⟩
    simpa only [GKEK.DiffProfiles, GKEK.DiffGlobal, GKEK.DiffDefect, and_assoc] using hp

end GKEK.Internal.Examples.Quadratic

end
