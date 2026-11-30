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
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dStanding
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCommHeight
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspSaddle
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCapacity
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCenterTime
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dUniformTime
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCommonNeighborhood

/-!
# Provider for the frozen anchor `GKEK.example_cusp_1d`

The provider proves `GKEK.Internal.example_cusp_1d` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/example_cusp_1d.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

/-- Provider for Section (sh:subsec:examples). -/
theorem example_cusp_1d (hd : Module.finrank ℝ (Pos 1) = (1 - 1) + 1) :
    Standing cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) ∧
    Raw.commHeight cusp1dU (Phase.mk (EuclideanSpace.single 0 (-1)) 0)
        (Phase.mk (EuclideanSpace.single 0 1) 0) = 1 ∧
    CuspSaddle hd cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) ∧
    ∀ B : Set (Phase 1), ∃ V₀ ∈ 𝓝 (Phase.mk (EuclideanSpace.single 0 (-1)) 0),
      ∀ lam : ℝ, IsLevel cusp1dU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam →
      IsTerminal cusp1dU lam (EuclideanSpace.single 0 1) B →
      ∀ γ > 0, ∀ A ⊆ V₀, IsTerminal cusp1dU lam (EuclideanSpace.single 0 (-1)) A →
      ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution cusp1dU γ ε B k (w ε k)) →
        ((fun ε => (capCusp hd cusp1dU A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * Real.exp (-1 / ε)) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk (EuclideanSpace.single 0 (-1)) 0)).toReal)
          ~[𝓝[>] (0 : ℝ)] fun ε => Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) ∧
        ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
          |(Raw.hitTime (w ε) x).toReal / (Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) - 1| ≤ η := by
  have hStanding := GKEK.Internal.Examples.Cusp.cusp1dStanding
  have hCommHeight := GKEK.Internal.Examples.Cusp.cusp1dCommHeight
  have hSaddle := GKEK.Internal.Examples.Cusp.cusp1dSaddle (hd := hd)
  refine ⟨hStanding, hCommHeight, hSaddle, ?_⟩
  intro B
  obtain ⟨Vquad, hQuadPackage⟩ :=
    GKEK.Internal.Examples.Cusp.cusp1dCommonNeighborhood (hd := hd) B
  rcases hQuadPackage with ⟨hVquad, hV₀Package⟩
  obtain ⟨V₀, hV₀Package⟩ := hV₀Package
  rcases hV₀Package with ⟨hV₀, hRest⟩
  rcases hRest with ⟨hV₀quad, hRest⟩
  refine ⟨V₀, hV₀, ?_⟩
  intro lam hlevel hB γ hγ A hAV₀ hA w hw
  rcases hRest with hNoLevel | hData
  · exact False.elim (hNoLevel ⟨lam, hlevel, hB⟩)
  · obtain ⟨ρ, b₁, b₂, b₃, rq, rp, Q₀, Vlev, Δ₀, hRest⟩ := hData
    rcases hRest with
      ⟨hGeometry, hVlev, hV₀lev, hVB, hQuadCallback, hLevCallback⟩
    have hCenterResult :=
      GKEK.Internal.Examples.Cusp.cusp1dCenterTime B Vquad Vlev V₀ hVquad hVlev hV₀ hV₀quad
        hV₀lev hQuadCallback hSaddle lam γ hlevel hB hγ A hAV₀ hA w hw
    have hGeometry' := hGeometry
    rcases hGeometry' with ⟨_, _, _, _, hGeometry'⟩
    rcases hGeometry' with ⟨_, _, _, _, hGeometry'⟩
    rcases hGeometry' with ⟨_, _, _, _, hGeometry'⟩
    rcases hGeometry' with ⟨_, _, _, _, hGeometry'⟩
    rcases hGeometry' with ⟨_, hDeltaPos⟩
    let c₀ : ℝ := Δ₀ / 8
    have hc₀ : 0 < c₀ := by
      dsimp [c₀]
      linarith
    have hcΔ : c₀ < Δ₀ / 4 := by
      dsimp [c₀]
      linarith
    obtain ⟨_, _, _, _, _, _, hCapEquivalent⟩ :=
      GKEK.Internal.Examples.Cusp.cusp1dCapacity (hd := hd) lam hlevel A B hA hB γ hγ
    have hUniform :=
      GKEK.Internal.Examples.Cusp.cusp1dUniformTime B Vquad Vlev V₀ hVquad hVlev hV₀ hV₀quad
        hV₀lev hVB ρ b₁ b₂ b₃ rq rp Q₀ Δ₀ hGeometry hLevCallback hSaddle lam γ hlevel hB hγ
        c₀ hc₀ hcΔ A hAV₀ hA w hw hCenterResult.2.2
    exact ⟨hCapEquivalent, hCenterResult.2.2, hUniform⟩

end GKEK.Internal

end
