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
public import GeometricKineticEK.Frozen.Thm.Provider.example_global_corner

/-!
# FROZEN: `GKEK.example_global_corner` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, prop:ek-global-corner-example (line 2898).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **prop:ek-global-corner-example.** The only local minima are `∓1`, both strict, and the
communication height is `1`. There is a neighbourhood `V₀` of `x_a`, fixed before `γ`, the tilts,
`λ` and the radii. The manuscript fixes `γ` first in `prop:ek-global-corner-example`, whose
proof uses a fixed ball about `x_a` disjoint from a fixed neighbourhood of `x_b`.
`V₀` is open and its closure is disjoint from each target ellipsoid whose radius is below
the supplied positive threshold. For every `γ > 0` and positive tilts there are a diffusive saddle chart at `(0,0)` with `a = γ/(1+γ²)`
and a fixed bridge (all hypotheses of thm:ek-geometric-capacity / thm:ek-diffusive), and for
every admissible level, small radii with `A ⊆ V₀` such that eq:ek-global-corner-capacity and
eq:ek-global-corner-time hold, the latter uniformly on `V₀`. -/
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
        DiffusiveSaddle hd cornerU γ qa qb 0 (psNormal γ (EuclideanSpace.single 0 1)) E P 1 (γ / (1 + γ ^ 2)) rs IY ∧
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
  exact GKEK.Internal.example_global_corner hd

end GKEK

end
