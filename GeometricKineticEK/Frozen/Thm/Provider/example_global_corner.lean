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
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Frozen.Defs.cornerU
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleStanding
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleMinimumExpansion
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCommHeight
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleBUniformV0
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleSaddlePackage
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleTargetPlacement
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleTerminalPlacement
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleCapacity
import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleTime

/-!
# Provider for the frozen anchor `GKEK.example_global_corner`

The provider proves `GKEK.Internal.example_global_corner` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/example_global_corner.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

set_option linter.style.longLine false

namespace GKEK.Internal

variable {d : ℕ}

/-- Proposition (prop:ek-global-corner-example), sourced: assemble the fixed neighborhood, shared
diffusive saddle and placement choices, capacity asymptotic, and uniform hitting-time asymptotic
from the corner saddle lemmas. -/
theorem example_global_corner (hd : Module.finrank ℝ (Phase 1) = (2 * 1 - 1) + 1) :
    let qa : Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : Pos 1 := EuclideanSpace.single 0 1
    Standing cornerU qa qb ∧
    (∃ ρ > 0, ∀ q, dist q qa < ρ → q ≠ qa → cornerU qa < cornerU q) ∧
    (∃ ρ > 0, ∀ q, dist q qb < ρ → q ≠ qb → cornerU qb < cornerU q) ∧
    Raw.commHeight cornerU (Phase.mk qa 0) (Phase.mk qb 0) = 1 ∧
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), IsOpen V₀ ∧ ∀ γ > 0, ∀ θA > 0, ∀ θB > 0,
      ∃ (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] Phase 1)
        (P : Chart (2 * 1 - 1) ≃L[ℝ] Phase 1) (rs : ℝ)
        (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1)))),
        DiffusiveSaddle hd cornerU γ qa qb 0 (psNormal γ (EuclideanSpace.single 0 1)) E P 1
          (γ / (1 + γ ^ 2)) rs IY ∧
        ∀ lam ∈ Ioo (0 : ℝ) 1, ∃ ϱB > 0, ∀ rB ∈ Ioo 0 ϱB,
          IsTerminal cornerU lam qb (tiltedEllipsoid qb θB rB) ∧
          DiffPlacement cornerU 0 P 1 rs IY (tiltedEllipsoid qb θB rB) ∧
          Disjoint (closure V₀) (tiltedEllipsoid qb θB rB) ∧
          ∃ ϱA > 0, ∀ rA ∈ Ioo 0 ϱA,
            tiltedEllipsoid qa θA rA ⊆ V₀ ∧
            IsTerminal cornerU lam qa (tiltedEllipsoid qa θA rA) ∧
            DiffPlacement cornerU 0 P 1 rs IY (tiltedEllipsoid qa θA rA) ∧
            ((fun ε => (capDiff hd cornerU P 1 (γ / (1 + γ ^ 2)) (tiltedEllipsoid qa θA rA)
                (tiltedEllipsoid qb θB rB) ε).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => 2 * Real.sqrt (2 * Real.pi) / (γ * Real.Gamma (1 / 4)) *
                ε ^ (5 / 4 : ℝ) * Real.exp (-1 / ε)) ∧
            ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
              (∀ ε > 0, ∀ k > 0,
                IsPenalizedSolution cornerU γ ε (tiltedEllipsoid qb θB rB) k (w ε k)) →
              ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
                fun ε => γ * Real.Gamma (1 / 4) / 4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)) ∧
              ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
                Raw.hitTime (w ε) x < ∞ ∧
                |(Raw.hitTime (w ε) x).toReal /
                  (γ * Real.Gamma (1 / 4) / 4 * ε ^ (1 / 4 : ℝ) * Real.exp (1 / ε)) - 1| ≤ η := by
  classical
  dsimp only
  have hStanding : Standing cornerU (EuclideanSpace.single 0 (-1))
      (EuclideanSpace.single 0 1) := by
    simpa only using GKEK.Internal.Examples.Corner.standing
  have hMinimum := GKEK.Internal.Examples.Corner.minimumExpansion
  rcases hMinimum with ⟨_, _, hMinimumA, hMinimumB⟩
  have hCommHeight := GKEK.Internal.Examples.Corner.commHeight
  refine ⟨hStanding, hMinimumA, hMinimumB, hCommHeight, ?_⟩
  have hGeometry := GKEK.Internal.Examples.Corner.bUniformV0
  dsimp only at hGeometry
  rcases hGeometry with ⟨W, hWClosed, hGeometry⟩
  rcases hGeometry with ⟨hWxb, hGeometry⟩
  rcases hGeometry with ⟨_, hGeometry⟩
  rcases hGeometry with ⟨ρ, hGeometry⟩
  rcases hGeometry with ⟨b₁, hGeometry⟩
  rcases hGeometry with ⟨b₂, hGeometry⟩
  rcases hGeometry with ⟨b₃, hGeometry⟩
  rcases hGeometry with ⟨r_q, hGeometry⟩
  rcases hGeometry with ⟨r_p, hGeometry⟩
  rcases hGeometry with ⟨Q₀, hGeometry⟩
  rcases hGeometry with ⟨V₀, hGeometry⟩
  rcases hGeometry with ⟨Δ₀, hGeometry⟩
  rcases hGeometry with ⟨hρ, hGeometry⟩
  rcases hGeometry with ⟨hBallW, hGeometry⟩
  rcases hGeometry with ⟨hLocalMin, hGeometry⟩
  rcases hGeometry with ⟨_, hGeometry⟩
  rcases hGeometry with ⟨hHamB₁, hGeometry⟩
  rcases hGeometry with ⟨hb₁b₂, hGeometry⟩
  rcases hGeometry with ⟨hb₂b₃, hGeometry⟩
  rcases hGeometry with ⟨hb₃SphereInf, hGeometry⟩
  rcases hGeometry with ⟨hrq, hGeometry⟩
  rcases hGeometry with ⟨hrp, hGeometry⟩
  rcases hGeometry with ⟨hQ₀, hGeometry⟩
  rcases hGeometry with ⟨hQ₀Open, hGeometry⟩
  rcases hGeometry with ⟨hV₀Open, hGeometry⟩
  rcases hGeometry with ⟨hxaV₀, hGeometry⟩
  rcases hGeometry with ⟨hV₀Q₀, hGeometry⟩
  rcases hGeometry with ⟨hQ₀BelowB₁, hGeometry⟩
  rcases hGeometry with ⟨hQ₀Ball, hGeometry⟩
  rcases hGeometry with ⟨hΔEq, hGeometry⟩
  rcases hGeometry with ⟨hΔ, hV₀W⟩
  let xa : Phase 1 := Phase.mk (EuclideanSpace.single 0 (-1)) 0
  have hHamNonneg (x : Phase 1) : 0 ≤ ham cornerU x := by
    change 0 ≤ |1 - WithLp.ofLp x.q 0 ^ 4| + ‖x.p‖ ^ 2 / 2
    positivity
  have hSphereBoundedBelow : BddBelow (ham cornerU '' Metric.sphere xa ρ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact hHamNonneg x
  have hSphereBound : ∀ x, dist x xa = ρ → b₃ < ham cornerU x := by
    intro x hx
    have hxSphere : x ∈ Metric.sphere xa ρ := by
      rw [Metric.mem_sphere]
      exact hx
    have hxImage : ham cornerU x ∈ ham cornerU '' Metric.sphere xa ρ :=
      ⟨x, hxSphere, rfl⟩
    exact lt_of_lt_of_le hb₃SphereInf (csInf_le hSphereBoundedBelow hxImage)
  have hW : IsClosed W ∧ Phase.mk (EuclideanSpace.single 0 1) 0 ∈ interior W :=
    ⟨hWClosed, hWxb⟩
  have hGeom :
      0 < ρ ∧ Disjoint (Metric.closedBall xa ρ) W ∧
      (∀ x ∈ Metric.closedBall xa ρ,
        ham cornerU xa ≤ ham cornerU x ∧ (ham cornerU x = ham cornerU xa → x = xa)) ∧
      ham cornerU xa < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      (∀ x, dist x xa = ρ → b₃ < ham cornerU x) ∧
      0 < r_q ∧ 0 < r_p ∧
      Q₀ = GKEK.Internal.Wells.phaseProductCube xa r_q r_p ∧ IsOpen Q₀ ∧ IsOpen V₀ ∧
      xa ∈ V₀ ∧ closure V₀ ⊆ Q₀ ∧ closure Q₀ ⊆ {x | ham cornerU x < b₁} ∧
      closure Q₀ ⊆ Metric.ball xa ρ ∧ Δ₀ = b₁ - sSup (ham cornerU '' Q₀) ∧
      0 < Δ₀ ∧ Disjoint (closure V₀) W := by
    exact ⟨hρ, hBallW, hLocalMin, hHamB₁, hb₁b₂, hb₂b₃, hSphereBound, hrq, hrp,
      hQ₀, hQ₀Open, hV₀Open, hxaV₀, hV₀Q₀, hQ₀Ball, hQ₀BelowB₁, hΔEq, hΔ, hV₀W⟩
  have hV₀Mem : V₀ ∈ 𝓝 xa := hV₀Open.mem_nhds hxaV₀
  refine ⟨V₀, hV₀Mem, hV₀Open, ?_⟩
  intro γ hγ θA hθA θB hθB
  have hSaddlePackage := GKEK.Internal.Examples.Corner.saddlePackage hd γ hγ
  dsimp only at hSaddlePackage
  rcases hSaddlePackage with
    ⟨Ψ, O, E, P, r₀, rs₀, C, rstar, IY, g, G, hPackage⟩
  rcases hPackage with ⟨hSaddle, hPackage⟩
  rcases hPackage with ⟨hGlobal, hPackage⟩
  rcases hPackage with ⟨hChart, hPackage⟩
  rcases hPackage with ⟨hO, hPackage⟩
  rcases hPackage with ⟨hDir, hPackage⟩
  rcases hPackage with ⟨hΨcenter, hPackage⟩
  rcases hPackage with ⟨hcenter, hPackage⟩
  rcases hPackage with ⟨hloc, hPackage⟩
  rcases hPackage with ⟨hr₀, hPackage⟩
  rcases hPackage with ⟨hrs₀, hPackage⟩
  rcases hPackage with ⟨hbridge, hPackage⟩
  rcases hPackage with ⟨hC, hPackage⟩
  rcases hPackage with ⟨hrstar, hPackage⟩
  rcases hPackage with ⟨_, hPackage⟩
  rcases hPackage with ⟨_, hPackage⟩
  rcases hPackage with ⟨hIY, hPackage⟩
  rcases hPackage with ⟨_, hPackage⟩
  rcases hPackage with ⟨_, hPackage⟩
  rcases hPackage with ⟨hProjection, hPackage⟩
  rcases hPackage with ⟨hLocal, hPower⟩
  refine ⟨E, P, rstar, IY, hSaddle, ?_⟩
  have hBPlacement := GKEK.Internal.Examples.Corner.targetPlacement γ θB hγ hθB W V₀ hW
    ⟨hV₀Open, hxaV₀, hV₀W⟩ hd E P rstar IY hSaddle
  have hUa : cornerU (EuclideanSpace.single 0 (-1)) = 0 := by
    norm_num [GKEK.cornerU]
  have hUb : cornerU (EuclideanSpace.single 0 1) = 0 := by
    norm_num [GKEK.cornerU]
  have hLevel (lam : ℝ) (hlam : lam ∈ Ioo (0 : ℝ) 1) :
      IsLevel cornerU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam := by
    rcases hlam with ⟨hlam₀, hlam₁⟩
    change max (cornerU (EuclideanSpace.single 0 (-1)))
        (cornerU (EuclideanSpace.single 0 1)) < lam ∧
      lam < Raw.commHeight cornerU
        (Phase.mk (EuclideanSpace.single 0 (-1)) 0) (Phase.mk (EuclideanSpace.single 0 1) 0)
    rw [hUa, hUb, hCommHeight]
    simpa only [max_self] using And.intro hlam₀ hlam₁
  intro lam hlam
  rcases hBPlacement lam hlam with ⟨ϱB, hϱB, hForB⟩
  refine ⟨ϱB, hϱB, ?_⟩
  intro rB hrB
  let B : Set (Phase 1) := tiltedEllipsoid (EuclideanSpace.single 0 1) θB rB
  have hBData := hForB rB hrB
  dsimp only [B] at hBData
  rcases hBData with ⟨hBTerminal, hBPlacement, hBV₀Disjoint, hBSubsetW, hBEnergy⟩
  have hAPlacement := GKEK.Internal.Examples.Corner.terminalPlacement γ θA lam rstar hγ hθA
    hlam P IY V₀ ⟨hV₀Open, hxaV₀⟩ B W
    ⟨hBTerminal, hBPlacement, hBV₀Disjoint, hBSubsetW, hBEnergy⟩ hd E hSaddle hStanding
    (hLevel lam hlam)
  rcases hAPlacement with ⟨V_B, _, hAPlacement⟩
  rcases hAPlacement with ⟨ϱA, hϱA, hForA⟩
  refine ⟨hBTerminal, hBPlacement, hBV₀Disjoint, ϱA, hϱA, ?_⟩
  intro rA hrA
  let A : Set (Phase 1) := tiltedEllipsoid (EuclideanSpace.single 0 (-1)) θA rA
  have hAData := hForA rA hrA
  dsimp only [A] at hAData
  rcases hAData with ⟨hASub, hATerminal, hAPlace, _, hProvider⟩
  have hASubV₀ : A ⊆ V₀ := by
    intro x hx
    exact (hASub hx).1
  have hCenterZero : Phase.mk (Ψ.symm 0) 0 = (0 : Phase 1) := by
    rw [hΨcenter, Phase.mk]
    exact WithLp.toLp_zero 2
  have hGlobal' : DiffGlobal cornerU (EuclideanSpace.single 0 (-1))
      (EuclideanSpace.single 0 1) (Phase.mk (Ψ.symm 0) 0)
      (psNormal γ (psDir Ψ)) P 1 rstar IY (psProfiles γ 1 4 Ψ (fun _ => 0) E).1 := by
    rw [hCenterZero, hDir]
    exact hGlobal
  have hCapacity := GKEK.Internal.Examples.Corner.capacity hd γ hγ Ψ hDir hΨcenter O hO hcenter
    hloc E P (by rw [hDir]; exact hChart) r₀ hr₀ hProjection rs₀ hrs₀ hbridge C hC hLocal hPower
    rstar hrstar IY hIY
    hGlobal' A B lam hStanding hSaddle (hLevel lam hlam) ⟨hATerminal, hAPlace⟩
    ⟨hBTerminal, hBPlacement⟩
  have hTime (w : ℝ → ℝ → ℝ → Phase 1 → ℝ)
      (hw : ∀ ε > 0, ∀ k > 0, IsPenalizedSolution cornerU γ ε B k (w ε k)) :=
    GKEK.Internal.Examples.Corner.time hd γ lam rstar hγ hlam E P IY W Q₀ V₀
      ρ b₁ b₂ b₃ r_q r_p Δ₀ hW hGeom A B hBSubsetW w hStanding hSaddle (hLevel lam hlam)
      ⟨hATerminal, hAPlace, hASubV₀⟩ ⟨hBTerminal, hBPlacement⟩ hCapacity hw (hProvider w hw)
  refine ⟨hASubV₀, hATerminal, hAPlace, hCapacity, ?_⟩
  intro w hw
  exact hTime w hw

end GKEK.Internal

end
