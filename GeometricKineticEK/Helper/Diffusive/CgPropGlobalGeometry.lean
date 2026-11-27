/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CgEqGlobalDistanceAsymptotic
public import GeometricKineticEK.Helper.Diffusive.CgEqGlobalCutAsymptotic

/-! # Global distance and cut geometry -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory Filter Set Topology
open scoped Topology ENNReal

/-- Proposition (cg:prop:global-geometry): assemble the distance and cut asymptotics, with their
eventual positivity and finiteness. -/
theorem globalGeometry {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (γ : ℝ) (qa qb : GKEK.Pos d)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hstar a rstar : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hStanding : GKEK.Standing U qa qb)
    (lamA lamB : ℝ) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lamA qa A)
    (hB : GKEK.IsTerminal U lamB qb B)
    (hTerminalPlacement :
      Disjoint (A ∪ B)
        (closure ((fun c : GKEK.Chart (2 * d - 1) => z + P c) ''
          ((WithLp.toLp 2) '' (IY.1 ×ˢ IY.2)))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar)
    (r₀ : ℝ) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (omegaMod : ℝ → ℝ)
    (hγ : 0 < γ)
    (hGeometry : GKEK.Internal.Diffusive.DiffusiveGeometrySource
      hd U γ qa qb z n E P Hstar a rstar r₀ IY g G omegaMod) :
    (∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      0 < GKEK.Raw.distP U
        (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ∧
      GKEK.Raw.distP U
        (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ ∧
      0 < GKEK.cutP hd U P A B ε ∧ GKEK.cutP hd U P A B ε < ⊤ ∧
      0 < GKEK.Internal.Diffusive.profileIntegral g IY.1 ε ∧
      0 < GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε) ∧
    Tendsto
      (fun ε : ℝ => ENNReal.toReal
        (GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε) /
          (Real.exp (Hstar / ε) * GKEK.Internal.Diffusive.profileIntegral g IY.1 ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
    Tendsto
      (fun ε : ℝ => ENNReal.toReal (GKEK.cutP hd U P A B ε) /
        (Real.exp (-Hstar / ε) *
          GKEK.Internal.Diffusive.transverseProfileIntegral G IY.2 ε))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hDistance := globalDistanceAsymptotic hd U γ qa qb z n E P Hstar a rstar IY
    hStanding lamA lamB A B hA hB hTerminalPlacement r₀ g G omegaMod hγ hGeometry
  have hCut := globalCutAsymptotic hd U γ qa qb z n E P Hstar a rstar IY
    hStanding lamA lamB A B hA hB hTerminalPlacement r₀ g G omegaMod hγ hGeometry
  rcases hDistance with ⟨⟨εDistance, hεDistance, hDistanceEventually⟩, hDistanceLimit⟩
  rcases hCut with ⟨⟨εCut, hεCut, hCutEventually⟩, hCutLimit⟩
  refine ⟨?_, hDistanceLimit, hCutLimit⟩
  refine ⟨min εDistance εCut, lt_min hεDistance hεCut, ?_⟩
  intro ε hε hεsmall
  have hεDistanceSmall : ε < εDistance :=
    lt_of_lt_of_le hεsmall (min_le_left _ _)
  have hεCutSmall : ε < εCut :=
    lt_of_lt_of_le hεsmall (min_le_right _ _)
  rcases hDistanceEventually ε hε hεDistanceSmall with
    ⟨hDistancePos, hDistanceFinite, hProfilePos⟩
  rcases hCutEventually ε hε hεCutSmall with ⟨hCutPos, hCutFinite, hTransversePos⟩
  exact ⟨hDistancePos, hDistanceFinite, hCutPos, hCutFinite,
    hProfilePos, hTransversePos⟩

end GKEK.Internal.Diffusive
