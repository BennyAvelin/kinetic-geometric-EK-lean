/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticCapacity
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleStanding
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleBridgeChoice
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleGlobalConditions
public import GeometricKineticEK.Helper.Examples.Corner.PropEkGlobalCornerExampleTerminalPlacement

/-! # Capacity of the corner example -/

@[expose] public section

open Filter Topology Set Asymptotics

set_option linter.style.longLine false
-- Keep the source wrapper telescope, including data packaged by the shared saddle callbacks.
set_option linter.unusedVariables false

namespace GKEK.Internal.Examples.Corner

/-- The capacity step in the proof of Proposition (prop:ek-global-corner-example): the quartic
saddle capacity asymptotic for the corner example. -/
theorem capacity (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1)
    (γ : ℝ)
    (hγ : 0 < γ)
    (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0)
    (hDir : GKEK.psDir Ψ = EuclideanSpace.single 0 1)
    (hΨcenter : Ψ.symm 0 = 0)
    (O : Set (GKEK.Pos 1))
    (hO : IsOpen O)
    (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn GKEK.cornerU (fun q => 1 - |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O)
    (E : EuclideanSpace ℝ (Fin 1) →ₗᵢ[ℝ] GKEK.Phase 1)
    (P : GKEK.Chart 1 ≃L[ℝ] GKEK.Phase 1)
    (hChart : @GKEK.DiffChart 1 γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2)))
    (r₀ : ℝ)
    (hr₀ : 0 < r₀)
    (hprojection : ∀ s y, (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < r₀ → (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < r₀ → (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O)
    (rs₀ : ℝ)
    (hrs₀ : 0 < rs₀)
    (hbridge : 4 * rs₀ < r₀)
    (C : ℝ)
    (hC : 0 ≤ C)
    (hlocal : ∀ rs ∈ Ioc (0 : ℝ) rs₀, GKEK.DiffProfiles GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) r₀ (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 (fun t => C * t ^ (5 / 4 : ℝ)) ∧ GKEK.DiffDefect GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 (fun ε => ε ^ (3 / 4 : ℝ)))
    (hPower : ∀ rs ∈ Ioc (0 : ℝ) rs₀, ∀ qa qb : GKEK.Pos 1, GKEK.Standing GKEK.cornerU qa qb → GKEK.DiffGlobal GKEK.cornerU qa qb (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 → ∀ lam, GKEK.IsLevel GKEK.cornerU qa qb lam → ∀ A B : Set (GKEK.Phase 1), GKEK.IsTerminal GKEK.cornerU lam qa A → GKEK.IsTerminal GKEK.cornerU lam qb B → GKEK.DiffPlacement GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) A → GKEK.DiffPlacement GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0) P 1 rs ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) B → ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, (fun ε => (GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => Real.sqrt (2 * Real.pi) * (1 : ℝ) ^ (1 / 4 : ℝ) / (2 * γ * Real.Gamma (1 + 1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) * Real.exp (-1 / ε) * GKEK.psZtr (d := 1) (fun _ => 0) ρ ε))
    (rs : ℝ)
    (hrs : rs ∈ Ioc (0 : ℝ) rs₀)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin 1)))
    (hIY : IY = ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}))
    (hGlobal : GKEK.DiffGlobal GKEK.cornerU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P 1 rs IY (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1)
    (A B : Set (GKEK.Phase 1))
    (lam : ℝ)
    (hU : GKEK.Standing GKEK.cornerU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1))
    (hSaddle : GKEK.DiffusiveSaddle hd GKEK.cornerU γ (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) 0 (GKEK.psNormal γ (EuclideanSpace.single 0 1)) E P 1 (γ / (1 + γ ^ 2)) rs IY)
    (hLevel : GKEK.IsLevel GKEK.cornerU (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1) lam)
    (hA : GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 (-1)) A ∧ GKEK.DiffPlacement GKEK.cornerU 0 P 1 rs IY A)
    (hB : GKEK.IsTerminal GKEK.cornerU lam (EuclideanSpace.single 0 1) B ∧ GKEK.DiffPlacement GKEK.cornerU 0 P 1 rs IY B) : (fun ε => (GKEK.capDiff hd GKEK.cornerU P 1 (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)] fun ε => 2 * Real.sqrt (2 * Real.pi) / (γ * Real.Gamma (1 / 4)) * ε ^ (5 / 4 : ℝ) * Real.exp (-1 / ε) := by
  have hlocal' :
      EqOn GKEK.cornerU
        (fun q => (1 : ℝ) - (1 : ℝ) * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O := by
    simpa using hloc
  have hquartic :=
    GKEK.Internal.Examples.Power.quarticCapacity
      hd GKEK.cornerU γ 1 1 hγ (by norm_num) Ψ O hO hcenter hlocal' E P hChart
      r₀ hr₀ hprojection rs₀ hrs₀ hbridge C hC hlocal hPower
  have hGlobal' := hGlobal
  rw [hIY] at hGlobal'
  have hCenterZero : GKEK.Phase.mk (Ψ.symm 0) 0 = 0 := by
    rw [hΨcenter, GKEK.Phase.mk]
    exact WithLp.toLp_zero 2
  have hAplace :
      GKEK.DiffPlacement GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0)
        P 1 rs
        ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
          {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) A := by
    simpa only [hCenterZero, hIY] using hA.2
  have hBplace :
      GKEK.DiffPlacement GKEK.cornerU (GKEK.Phase.mk (Ψ.symm 0) 0)
        P 1 rs
        ({s | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
          {y | (GKEK.psProfiles γ 1 4 Ψ (fun _ => 0) E).2 y < rs}) B := by
    simpa only [hCenterZero, hIY] using hB.2
  have hresult :=
    hquartic rs hrs (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1)
      hU hGlobal' lam hLevel A B hA.1 hB.1 hAplace hBplace
  simpa using hresult

end GKEK.Internal.Examples.Corner
