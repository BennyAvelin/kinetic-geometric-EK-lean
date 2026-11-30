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
public import GeometricKineticEK.Frozen.Thm.Provider.ek_power_saddle

/-!
# FROZEN: `GKEK.ek_power_saddle` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, cor:ek-power-saddle (line 2833).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **cor:ek-power-saddle.** Local part: for every `r₀` whose chart rectangle projects into `O`,
on small bridges, ass:ek-profiles holds with
`ω(u) = C u^{3/2-1/m}` and ass:ek-defect holds with `δ_ε = ε^σ` for every `m/(2m-2) < σ < 1`.
Global part: if `U` satisfies the standing assumptions and ass:ek-global holds for the bridge,
then eq:ek-capacity-profile holds with `a = γ/(1+γ²)` and sh:eq:flat-capacity holds
(for `𝓖^D_ε`), for every small fixed `Y_⊥ = {U_⊥ < ρ}`. -/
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
              ∫ s in {s | g s < 4 * rs}, Real.exp (-g s / ε)) ∧
          ∃ ρ₀ > 0, ∀ ρ ∈ Ioo 0 ρ₀,
            (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => Real.sqrt (2 * Real.pi) * Λ ^ (1 / m) /
                (2 * γ * Real.Gamma (1 + 1 / m)) * ε ^ (3 / 2 - 1 / m) *
                Real.exp (-Hs / ε) * psZtr Uperp ρ ε) := by
  exact GKEK.Internal.ek_power_saddle hd0 hd U γ hγ Λ m hΛ hm Hs Ψ Uperp hUc hUn hU0 hUsub O hO hcenter hloc E P hchart

end GKEK

end
