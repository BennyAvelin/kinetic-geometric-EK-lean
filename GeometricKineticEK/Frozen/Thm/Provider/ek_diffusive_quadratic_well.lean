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
public import GeometricKineticEK.Frozen.Defs.distP
public import GeometricKineticEK.Frozen.Defs.cutP
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.quadNumer
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkQuadraticDiffusiveApply
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkQuadraticDriftForm

/-!
# Provider for the frozen anchor `GKEK.ek_diffusive_quadratic_well`

The provider proves `GKEK.Internal.ek_diffusive_quadratic_well` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_diffusive_quadratic_well.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

/-- The diffusive step in the proof of Corollary (cor:ek-quadratic). -/
theorem ek_diffusive_quadratic_well (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa) (B : Set (Phase d)) :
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
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), Raw.hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < capDiff hd U P Hs a A B ε ∧ capDiff hd U P Hs a A B ε < ∞) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => quadNumer U qa Qa ε / (capDiff hd U P Hs a A B ε).toReal) ∧
        (fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => quadNumer U qa Qa ε *
            (Raw.distP U (P.symm : Phase d →L[ℝ] Chart (2 * d - 1)) A B ε).toReal /
              (ε * a * Real.exp (Hs / ε) * (cutP hd U P A B ε).toReal) := by
  obtain ⟨V₀, hV₀, hBase⟩ :=
    GKEK.Internal.Examples.WellMass.corEkQuadraticDiffusiveApply d hd0 hd U qa qb hU Qa hQa B
  refine ⟨V₀, hV₀, ?_⟩
  intro lam hLevel hBterminal γ hγ z n E P Hs a rs IY hSaddle hBchart hBenergy
    A hAsub hAterminal hAchart hAenergy w hw
  obtain ⟨hFinite, hCapacity, hNumeratorAsymptotic⟩ :=
    hBase lam hLevel hBterminal γ hγ z n E P Hs a rs IY hSaddle hBchart hBenergy
      A hAsub hAterminal hAchart hAenergy w hw
  have hDrift := GKEK.Internal.Examples.WellMass.corEkQuadraticDriftForm
    hd U qa qb hU Qa hQa lam hLevel γ hγ z n E P Hs a rs IY hSaddle A B hAterminal
      hBterminal hBchart hBenergy hAchart hAenergy
  exact ⟨hFinite, hCapacity, hNumeratorAsymptotic,
    hNumeratorAsymptotic.trans_eventuallyEq hDrift.1⟩

end GKEK.Internal
