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
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffDefect
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Frozen.Defs.psDir
public import GeometricKineticEK.Frozen.Defs.psProfiles
public import GeometricKineticEK.Frozen.Defs.psZtr
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleDefect
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleCapacityProfile
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleProfileIntegrals
public import GeometricKineticEK.Helper.Examples.Power.CorEkPowerSaddleProfilesOnR0

/-!
# Provider for the frozen anchor `GKEK.ek_power_saddle`

The provider proves `GKEK.Internal.ek_power_saddle` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_power_saddle.lean`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK.Internal

open GKEK

variable {d : ℕ}

/-- Corollary (cor:ek-power-saddle): the local profile and defect claims and the global capacity
asymptotics at a degenerate power saddle. -/
theorem ek_power_saddle (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (Λ m : ℝ) (hΛ : 0 < Λ) (hm : 2 < m) (Hs : ℝ)
    (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Uperp : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hUc : ConvexOn ℝ univ Uperp) (hUn : ∀ y, 0 ≤ Uperp y) (hU0 : Uperp 0 = 0)
    (hUsub : ∃ ρ > 0, Bornology.IsBounded {y | Uperp y < ρ})
    (O : Set (Pos d)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U
      (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ m + Uperp (WithLp.ofLp (Ψ q)).2) O)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (hchart : DiffChart γ (psNormal γ (psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let z : Phase d := Phase.mk (Ψ.symm 0) 0
    let g := (psProfiles γ Λ m Ψ Uperp E).1
    let G := (psProfiles γ Λ m Ψ Uperp E).2
    let a := γ / (1 + γ ^ 2)
    ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ → (z + P (WithLp.toLp 2 (s, y))).q ∈ O) →
    ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
      (∀ rs ∈ Ioc 0 rs₀,
        DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
            (fun u => C * u ^ (3 / 2 - 1 / m)) ∧
        ∀ σ, m / (2 * m - 2) < σ → σ < 1 →
          DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G (fun ε => ε ^ σ)) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos d, Standing U qa qb →
        DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
          ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase d),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          ((fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * a * Real.exp (-Hs / ε) *
              (∫ y in {y | G y < rs}, Real.exp (-G y / ε)) /
              (∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε))) ∧
          ∃ ρ₀ > 0, ∀ ρ ∈ Ioo 0 ρ₀,
            (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => Real.sqrt (2 * Real.pi) * Λ ^ (1 / m) /
                (2 * γ * Real.Gamma (1 + 1 / m)) * ε ^ (3 / 2 - 1 / m) *
                Real.exp (-Hs / ε) * psZtr Uperp ρ ε) := by
  classical
  dsimp only
  intro r₀ hr₀ hprojection
  let z : Phase d := Phase.mk (Ψ.symm 0) 0
  let g : ℝ → ℝ := (psProfiles γ Λ m Ψ Uperp E).1
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    (psProfiles γ Λ m Ψ Uperp E).2
  let a : ℝ := γ / (1 + γ ^ 2)
  obtain ⟨rs₀, hrs₀, C, h4rs₀, hC, hAt⟩ :=
    GKEK.Internal.Examples.Power.powerCapacityProfile hd0 hd U γ Λ m Hs hγ hΛ hm Ψ Uperp
      hUc hUn hU0 hUsub O hO hcenter hloc E P hchart r₀ hr₀ hprojection
  rcases hAt with ⟨hLocalAll, hCapacityAll⟩
  refine ⟨rs₀, hrs₀, C, h4rs₀, hC, hLocalAll, ?_⟩
  intro rs hrs qa qb hStanding hGlobal' lam hLevel A' B' hA hB hAplace hBplace
  have hCapacity :=
    hCapacityAll rs hrs qa qb hStanding hGlobal' lam hLevel A' B' hA hB hAplace hBplace
  refine ⟨hCapacity, ?_⟩
  obtain ⟨ρmax, hρmax, hUbounded⟩ := hUsub
  obtain ⟨ρ₀, hρ₀, _hρ₀max, hIntegrals⟩ :=
    GKEK.Internal.Examples.Power.powerProfileIntegrals hd0 γ Λ m hγ hΛ hm Ψ Uperp
      hUc hUn hU0 ρmax hρmax hUbounded E P hchart rs hrs.1
  refine ⟨ρ₀, hρ₀, ?_⟩
  intro ρ hρ
  have hIntegrals := hIntegrals ρ hρ
  dsimp only [g, G] at hIntegrals
  rcases hIntegrals with ⟨hLong, hTrans⟩
  have hRatio := hTrans.div hLong
  have hCapacityGrouped :
      (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
        (fun ε => ε * a * Real.exp (-Hs / ε) *
          ((∫ y in {y | G y < rs}, Real.exp (-G y / ε)) /
            (∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε)))) := by
    apply hCapacity.congr_right
    filter_upwards with ε
    simp only [a, g, G, div_eq_mul_inv, mul_assoc]
  have hPrefRatio :
      (fun ε => ε * a * Real.exp (-Hs / ε) *
        ((∫ y in {y | G y < rs}, Real.exp (-G y / ε)) /
          (∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε)))) ~[𝓝[>] (0 : ℝ)]
        (fun ε => ε * a * Real.exp (-Hs / ε) *
          (((GKEK.psL γ / γ) * Real.sqrt (2 * Real.pi * ε) *
            GKEK.psZtr Uperp ρ ε) /
            (2 * Real.Gamma (1 + 1 / m) * ε ^ (1 / m) /
              (Λ ^ (1 / m) * (GKEK.psL γ / γ))))) := by
    have hPref : (fun ε : ℝ => ε * a * Real.exp (-Hs / ε)) ~[𝓝[>] (0 : ℝ)]
        (fun ε => ε * a * Real.exp (-Hs / ε)) := IsEquivalent.refl
    have hscaled := hPref.mul hRatio
    convert hscaled using 1
  have hCapacityModel := hCapacityGrouped.trans hPrefRatio
  let α : ℝ := GKEK.psL γ / γ
  let Γm : ℝ := Real.Gamma (1 + 1 / m)
  let Λm : ℝ := Λ ^ (1 / m)
  have hFormula :
      (fun ε : ℝ => ε * a * Real.exp (-Hs / ε) *
        ((α * Real.sqrt (2 * Real.pi * ε) * GKEK.psZtr Uperp ρ ε) /
          (2 * Γm * ε ^ (1 / m) / (Λm * α)))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε => Real.sqrt (2 * Real.pi) * Λm /
        (2 * γ * Γm) * ε ^ (3 / 2 - 1 / m) *
        Real.exp (-Hs / ε) * GKEK.psZtr Uperp ρ ε) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hΓpos : 0 < Γm := by
      dsimp [Γm]
      exact Real.Gamma_pos_of_pos (by positivity)
    have hαpos : 0 < α := by
      dsimp [α]
      exact div_pos (by dsimp [GKEK.psL]; positivity) hγ
    have hΛmpos : 0 < Λm := Real.rpow_pos_of_pos hΛ _
    have hpow : ε * Real.sqrt ε / ε ^ (1 / m) = ε ^ (3 / 2 - 1 / m) := by
      calc
        ε * Real.sqrt ε / ε ^ (1 / m) = ε * ε ^ (1 / 2 : ℝ) / ε ^ (1 / m) := by
          rw [Real.sqrt_eq_rpow]
        _ = ε ^ (1 : ℝ) * ε ^ (1 / 2 : ℝ) / ε ^ (1 / m) := by
          rw [Real.rpow_one]
        _ = ε ^ ((1 : ℝ) + 1 / 2 : ℝ) / ε ^ (1 / m) := by
          rw [← Real.rpow_add hεpos (1 : ℝ) (1 / 2 : ℝ)]
        _ = ε ^ ((1 : ℝ) + 1 / 2 - 1 / m : ℝ) := by
          rw [← Real.rpow_sub hεpos ((1 : ℝ) + 1 / 2 : ℝ) (1 / m : ℝ)]
        _ = ε ^ (3 / 2 - 1 / m) := by
          congr 1
          ring
    have hLsq : (GKEK.psL γ) ^ 2 = 1 + γ ^ 2 := by
      dsimp [GKEK.psL]
      exact Real.sq_sqrt (by positivity)
    have hcoeff : a * α ^ 2 = 1 / γ := by
      dsimp [a, α]
      rw [div_pow, hLsq]
      field_simp [ne_of_gt hγ]
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      ε * a * Real.exp (-Hs / ε) *
          ((α * (Real.sqrt (2 * Real.pi) * Real.sqrt ε) *
            GKEK.psZtr Uperp ρ ε) /
            (2 * Γm * ε ^ (1 / m) / (Λm * α))) =
          (a * α ^ 2) * Λm / (2 * Γm) * Real.sqrt (2 * Real.pi) *
            (ε * Real.sqrt ε / ε ^ (1 / m)) * Real.exp (-Hs / ε) *
            GKEK.psZtr Uperp ρ ε := by
        field_simp [ne_of_gt hεpos, ne_of_gt hαpos, ne_of_gt hΛmpos,
          ne_of_gt hΓpos]
      _ = Real.sqrt (2 * Real.pi) * Λm / (2 * γ * Γm) *
          ε ^ (3 / 2 - 1 / m) * Real.exp (-Hs / ε) * GKEK.psZtr Uperp ρ ε := by
        rw [hcoeff, hpow]
        field_simp [ne_of_gt hγ, ne_of_gt hΓpos]
  have hFinal := hCapacityModel.congr_right hFormula
  simpa only [Γm, Λm] using hFinal

end GKEK.Internal

end
