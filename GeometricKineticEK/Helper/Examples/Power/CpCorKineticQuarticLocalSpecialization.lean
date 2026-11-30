/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.Provider.ek_power_saddle

/-!
# Quartic local specialization

The local specialization step in the proof of Remark (cp:cor:kinetic-quartic), specializing the
power-saddle result at configuration dimension one and exponent four. -/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian Matrix

set_option linter.style.longLine false

namespace GKEK.Internal.Examples.Power

/-- The local specialization step in the proof of Remark (cp:cor:kinetic-quartic): specialize the
    power-saddle theorem to quartic profiles in dimension one. -/
theorem quarticLocalSpecialization (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1) (U : GKEK.Pos 1 → ℝ) (γ Λ Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ) (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart (1 - 1)) (O : Set (GKEK.Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O) (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O) (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1) (P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ] GKEK.Phase 1) (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ)) E P (γ / (1 + γ ^ 2))) (r₀ : ℝ) (hr₀ : 0 < r₀) (hprojection : ∀ s y, (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < r₀ → (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < r₀ → (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O) : let z : GKEK.Phase 1 := GKEK.Phase.mk (Ψ.symm 0) 0; let g := (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1; let G := (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2; ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧ (∀ rs ∈ Set.Ioc 0 rs₀, GKEK.DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G (fun u => C * u ^ (5 / 4 : ℝ)) ∧ GKEK.DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ (3 / 4 : ℝ))) ∧ (∀ rs ∈ Set.Ioc 0 rs₀, ∀ qa qb : GKEK.Pos 1, GKEK.Standing U qa qb → GKEK.DiffGlobal U qa qb z (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g → ∀ lam, GKEK.IsLevel U qa qb lam → ∀ A B : Set (GKEK.Phase 1), GKEK.IsTerminal U lam qa A → GKEK.IsTerminal U lam qb B → GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A → GKEK.DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B → (fun ε => (GKEK.capDiff hd U P Hs (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => ε * (γ / (1 + γ ^ 2)) * Real.exp (-Hs / ε) * (∫ y in {y | G y < rs}, Real.exp (-G y / ε)) / (∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε)))) ∧ (∀ rs ∈ Set.Ioc 0 rs₀, ∀ qa qb : GKEK.Pos 1, GKEK.Standing U qa qb → GKEK.DiffGlobal U qa qb (GKEK.Phase.mk (Ψ.symm 0) 0) (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 → ∀ lam, GKEK.IsLevel U qa qb lam → ∀ A B : Set (GKEK.Phase 1), GKEK.IsTerminal U lam qa A → GKEK.IsTerminal U lam qb B → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) A → GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs}, {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) B → ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀, (fun ε => (GKEK.capDiff hd U P Hs (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) / (2 * γ * Real.Gamma (1 + 1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε) * GKEK.psZtr (d := 1) (fun _ => 0) ρ ε)) := by
  classical
  dsimp only
  let Uperp : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ => 0
  have hUc : ConvexOn ℝ Set.univ Uperp := by
    dsimp [Uperp]
    exact convexOn_const 0 convex_univ
  have hUn : ∀ y, 0 ≤ Uperp y := by
    intro y
    simp [Uperp]
  have hU0 : Uperp 0 = 0 := rfl
  have hset : {y : EuclideanSpace ℝ (Fin 0) | Uperp y < (1 : ℝ)} = Set.univ := by
    ext y
    simp [Uperp]
  have hbounded : Bornology.IsBounded (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    intro y hy
    have hy0 : y = 0 := Subsingleton.elim _ _
    rw [hy0]
    norm_num
  have hUsub : ∃ ρ > 0, Bornology.IsBounded {y : EuclideanSpace ℝ (Fin 0) | Uperp y < ρ} := by
    refine ⟨1, by norm_num, ?_⟩
    rw [hset]
    exact hbounded
  have hPower := GKEK.Internal.ek_power_saddle
    (d := 1) (by norm_num) hd U γ hγ Λ (4 : ℝ) hΛ (by norm_num) Hs Ψ Uperp
    hUc hUn hU0 hUsub O hO hcenter (by simpa [Uperp] using hloc) E P hchart
  dsimp only at hPower
  specialize hPower r₀ hr₀ hprojection
  rcases hPower with ⟨rs₀, hrs₀, C, hbridge, hC, hrest⟩
  rcases hrest with ⟨hLocalAll, hCapacityAll⟩
  have hProfileExp : (3 / 2 - 1 / (4 : ℝ)) = (5 / 4 : ℝ) := by norm_num
  refine ⟨rs₀, hrs₀, C, hbridge, hC, ?_, ?_, ?_⟩
  · intro rs hrs
    obtain ⟨hprof, hdef⟩ := hLocalAll rs hrs
    refine ⟨?_, hdef (3 / 4) (by norm_num) (by norm_num)⟩
    simpa only [hProfileExp] using hprof
  · intro rs hrs qa qb hStanding hGlobal lam hlevel A B hA hB hAplace hBplace
    exact (hCapacityAll rs hrs qa qb hStanding hGlobal lam hlevel A B hA hB hAplace hBplace).1
  · intro rs hrs qa qb hStanding hGlobal lam hlevel A B hA hB hAplace hBplace
    obtain ⟨_, hExplicit⟩ :=
      hCapacityAll rs hrs qa qb hStanding hGlobal lam hlevel A B hA hB hAplace hBplace
    rcases hExplicit with ⟨ρ₀, hρ₀, hAsymptotic⟩
    refine ⟨ρ₀, hρ₀, ?_⟩
    intro ρ hρ
    simpa only [hProfileExp] using hAsymptotic ρ hρ

end GKEK.Internal.Examples.Power

end
