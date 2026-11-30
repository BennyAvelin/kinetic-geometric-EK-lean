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
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffDefect
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.psNormal
public import GeometricKineticEK.Frozen.Defs.psDir
public import GeometricKineticEK.Frozen.Defs.psProfiles
public import GeometricKineticEK.Frozen.Thm.Provider.ek_quartic_saddle

/-!
# FROZEN: `GKEK.ek_quartic_saddle` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, cp:cor:kinetic-quartic (line 2873).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **rem cp:cor:kinetic-quartic** (`m = 4`, configuration dimension one): ω ∝ `u^{5/4}`,
ass:ek-defect with `δ_ε = ε^{3/4}`, eq:ek-quartic-capacity, and, with a quadratic starting well
`U(q_a+ξ) = U(q_a) + ½Q_aξ² + o(ξ²)`, eq:ek-quartic-time, also uniformly on `V₀`. -/
theorem ek_quartic_saddle (hd : Module.finrank ℝ (Phase 1) = (2 * 1 - 1) + 1)
    (U : Pos 1 → ℝ) (γ : ℝ) (hγ : 0 < γ) (Λ : ℝ) (hΛ : 0 < Λ) (Hs : ℝ)
    (Ψ : Pos 1 ≃ᵃⁱ[ℝ] Chart (1 - 1))
    (O : Set (Pos 1)) (hO : IsOpen O) (hcenter : Ψ.symm 0 ∈ O)
    (hloc : EqOn U (fun q => Hs - Λ * |(WithLp.ofLp (Ψ q)).1| ^ (4 : ℝ)) O)
    (E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] Phase 1)
    (P : Chart (2 * 1 - 1) ≃L[ℝ] Phase 1)
    (hchart : DiffChart γ (psNormal γ (psDir Ψ)) E P (γ / (1 + γ ^ 2))) :
    let z : Phase 1 := Phase.mk (Ψ.symm 0) 0
    let g := (psProfiles γ Λ 4 Ψ (fun _ => 0) E).1
    let G := (psProfiles γ Λ 4 Ψ (fun _ => 0) E).2
    let a := γ / (1 + γ ^ 2)
    ∀ r₀ > 0, (∀ s y, g s < r₀ → G y < r₀ → (z + P (WithLp.toLp 2 (s, y))).q ∈ O) →
    ∃ rs₀ > 0, ∃ C : ℝ, 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
      (∀ rs ∈ Ioc 0 rs₀,
        DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
            (fun u => C * u ^ (5 / 4 : ℝ)) ∧
        DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G
            (fun ε => ε ^ (3 / 4 : ℝ))) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos 1, Standing U qa qb →
        DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
          ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase 1),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => 2 * Real.sqrt (2 * Real.pi) * Λ ^ (1 / 4 : ℝ) / (γ * Real.Gamma (1 / 4)) *
              ε ^ (5 / 4 : ℝ) * Real.exp (-Hs / ε)) ∧
      (∀ qa qb : Pos 1, Standing U qa qb →
        ∀ Qa : ℝ, QuadMin U qa (Matrix.of fun _ _ => Qa) →
        ∀ B' : Set (Phase 1), ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), IsOpen V₀ ∧ ∀ rs ∈ Ioc 0 rs₀,
          DiffGlobal U qa qb z (psNormal γ (psDir Ψ)) P Hs rs
            ({s | g s < 4 * rs}, {y | G y < rs}) g →
          ∀ lam, IsLevel U qa qb lam → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          Disjoint (closure V₀) B' ∧ ∀ A' ⊆ V₀, IsTerminal U lam qa A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          ∀ w : ℝ → ℝ → ℝ → Phase 1 → ℝ,
            (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B' k (w ε k)) →
            ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) * Real.sqrt Qa) *
                Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) * Real.exp ((Hs - U qa) / ε)) ∧
            ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
              |(Raw.hitTime (w ε) x).toReal / (γ * Real.Gamma (1 / 4) / (Λ ^ (1 / 4 : ℝ) *
                Real.sqrt Qa) * Real.sqrt (Real.pi / 2) * ε ^ (-(1 / 4 : ℝ)) *
                Real.exp ((Hs - U qa) / ε)) - 1| ≤ η) := by
  exact GKEK.Internal.ek_quartic_saddle hd U γ hγ Λ hΛ Hs Ψ O hO hcenter hloc E P hchart

end GKEK

end
