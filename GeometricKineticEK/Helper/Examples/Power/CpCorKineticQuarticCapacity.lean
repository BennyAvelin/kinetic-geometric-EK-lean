/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Power.CpCorKineticQuarticLocalSpecialization
public import GeometricKineticEK.Helper.Examples.Std.StdEuclideanFinZeroVolume

/-!
# Quartic capacity

The capacity step in the proof of Remark (cp:cor:kinetic-quartic). -/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian Matrix

set_option linter.style.longLine false
-- The exact target telescope retains source premises already packaged by `hPower`.
set_option linter.unusedVariables false

namespace GKEK.Internal.Examples.Power

private theorem quarticTransversePartition (ρ ε : ℝ) (hρ : 0 < ρ) :
    GKEK.psZtr (d := 1) (fun _ => 0) ρ ε = 1 := by
  rw [GKEK.psZtr]
  have hset :
      {y : EuclideanSpace ℝ (Fin 0) | (fun _ => 0) y < ρ} = Set.univ := by
    ext y
    simp [hρ]
  rw [hset, setIntegral_univ]
  have hvolIntegral := (GKEK.Internal.Examples.Std.euclideanFinZeroVolume).2.1
    (fun _ : EuclideanSpace ℝ (Fin 0) => (1 : ℝ))
  have hExp :
      (fun y : EuclideanSpace ℝ (Fin 0) => Real.exp (-((fun _ => 0) y) / ε)) =
        fun _ => (1 : ℝ) := by
    funext y
    simp
  rw [hExp, hvolIntegral.2]
  simp only [Nat.cast_one, sub_self, zero_div, Real.rpow_zero, one_mul]

private theorem quarticGammaRecurrence :
    Real.Gamma (1 + (1 / 4 : ℝ)) = Real.Gamma (1 / 4) / 4 := by
  have hrec := Real.Gamma_add_one (show (1 / 4 : ℝ) ≠ 0 by norm_num)
  calc
    Real.Gamma (1 + (1 / 4 : ℝ)) = Real.Gamma ((1 / 4 : ℝ) + 1) := by
      congr 1
      ring
    _ = (1 / 4 : ℝ) * Real.Gamma (1 / 4) := hrec
    _ = Real.Gamma (1 / 4) / 4 := by ring

private theorem quarticCapacityCoefficient (γ Λ : ℝ) (hγ : 0 < γ) :
    Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) /
        (2 * γ * Real.Gamma (1 + (1 / 4 : ℝ))) =
      2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) /
        (γ * Real.Gamma (1 / 4)) := by
  have hΓ : 0 < Real.Gamma (1 / 4 : ℝ) :=
    Real.Gamma_pos_of_pos (by norm_num)
  rw [quarticGammaRecurrence]
  field_simp [ne_of_gt hγ, ne_of_gt hΓ]
  ring

/-- The capacity step in the proof of Remark (cp:cor:kinetic-quartic): specialize the explicit
quartic Power capacity callback to remove the unit transverse factor and simplify the Gamma
coefficient. -/
theorem quarticCapacity
    (hd : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1)
    (U : GKEK.Pos 1 → ℝ) (γ Λ Hs : ℝ) (hγ : 0 < γ) (hΛ : 0 < Λ)
    (Ψ : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart (1 - 1))
    (O : Set (GKEK.Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O)
    (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1)
    (P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ] GKEK.Phase 1)
    (hchart : GKEK.DiffChart γ (GKEK.psNormal γ (GKEK.psDir Ψ))
      E P (γ / (1 + γ ^ 2)))
    (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hprojection : ∀ s y,
      (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < r₀ →
      (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < r₀ →
      (GKEK.Phase.mk (Ψ.symm 0) 0 + P (WithLp.toLp 2 (s, y))).q ∈ O)
    (rs₀ : ℝ) (hrs₀ : 0 < rs₀) (hbridge : 4 * rs₀ < r₀)
    (C : ℝ) (hC : 0 ≤ C)
    (hlocal : ∀ rs ∈ Set.Ioc 0 rs₀,
      GKEK.DiffProfiles U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs
        ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
         {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs})
        r₀ (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
        (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 (fun u => C * u ^ (5 / 4 : ℝ)) ∧
      GKEK.DiffDefect U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs
        ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
         {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs})
        (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
        (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 (fun ε => ε ^ (3 / 4 : ℝ)))
    (hPower : ∀ rs ∈ Set.Ioc 0 rs₀, ∀ qa qb : GKEK.Pos 1,
      GKEK.Standing U qa qb →
      GKEK.DiffGlobal U qa qb (GKEK.Phase.mk (Ψ.symm 0) 0)
        (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs
        ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
         {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs})
        (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 →
      ∀ lam, GKEK.IsLevel U qa qb lam → ∀ A B : Set (GKEK.Phase 1),
      GKEK.IsTerminal U lam qa A → GKEK.IsTerminal U lam qb B →
      GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs
        ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
         {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) A →
      GKEK.DiffPlacement U (GKEK.Phase.mk (Ψ.symm 0) 0) P Hs rs
        ({s | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1 s < 4 * rs},
         {y | (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2 y < rs}) B →
      ∃ ρ₀ > 0, ∀ ρ ∈ Set.Ioo 0 ρ₀,
        (fun ε => (GKEK.capDiff hd U P Hs (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
          (fun ε => Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) /
            (2 * γ * Real.Gamma (1 + 1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) *
            Real.exp (-Hs / ε) * GKEK.psZtr (d := 1) (fun _ => 0) ρ ε)) :
    let z : GKEK.Phase 1 := GKEK.Phase.mk (Ψ.symm 0) 0
    let g := (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
    let G := (GKEK.psProfiles γ Λ 4 Ψ (fun _ => 0) E).2
    ∀ rs ∈ Set.Ioc 0 rs₀, ∀ qa qb : GKEK.Pos 1,
      (hStanding : GKEK.Standing U qa qb) →
      GKEK.DiffGlobal U qa qb z (GKEK.psNormal γ (GKEK.psDir Ψ)) P Hs rs
        ({s | g s < 4 * rs}, {y | G y < rs}) g →
      ∀ lam, (hlevel : GKEK.IsLevel U qa qb lam) → ∀ A B : Set (GKEK.Phase 1),
      (hA : GKEK.IsTerminal U lam qa A) → (hB : GKEK.IsTerminal U lam qb B) →
      (hAplace : GKEK.DiffPlacement U z P Hs rs
        ({s | g s < 4 * rs}, {y | G y < rs}) A) →
      (hBplace : GKEK.DiffPlacement U z P Hs rs
        ({s | g s < 4 * rs}, {y | G y < rs}) B) →
      (fun ε => (GKEK.capDiff hd U P Hs (γ / (1 + γ ^ 2)) A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
        (fun ε => 2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) /
          (γ * Real.Gamma (1 / 4)) * ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε)) := by
  classical
  dsimp only
  intro rs hrs qa qb hStanding hGlobal lam hlevel A B hA hB hAplace hBplace
  obtain ⟨ρ₀, hρ₀, hAsymptoticAll⟩ :=
    hPower rs hrs qa qb hStanding hGlobal lam hlevel A B hA hB hAplace hBplace
  have hρ : ρ₀ / 2 ∈ Set.Ioo 0 ρ₀ := by
    constructor <;> linarith
  have hAsymptotic := hAsymptoticAll (ρ₀ / 2) hρ
  have hModel :
      (fun ε => Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) /
        (2 * γ * Real.Gamma (1 + 1 / 4 : ℝ)) * ε ^ (5 / 4 : ℝ) *
        Real.exp (-Hs / ε) * GKEK.psZtr (d := 1) (fun _ => 0) (ρ₀ / 2) ε) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => 2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) /
        (γ * Real.Gamma (1 / 4)) * ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [quarticTransversePartition (ρ₀ / 2) ε hρ.1]
    rw [quarticCapacityCoefficient γ Λ hγ]
    simp only [mul_one]
  exact hAsymptotic.congr_right hModel

end GKEK.Internal.Examples.Power

end
