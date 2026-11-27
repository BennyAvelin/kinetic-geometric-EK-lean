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
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.wellMass
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.CuspSaddle

/-!
# Comparator challenge: the Eyring–Kramers formula at a cusp saddle

Theorem `thm:ek-cusp` of the manuscript `manuscript/manuscript.tex`.

The statement below is byte-identical to the one in the frozen anchor
`GeometricKineticEK/Frozen/Thm/ek_cusp.lean`, in the same context (`open` commands, namespace and
variables). Its proof is the single intentional `sorry` of this file. The definitions it uses are
not repeated here: the file imports exactly the frozen definition modules that the statement needs,
each bound by hash in `formalization/declarations.json`:

* `GeometricKineticEK.Frozen.Defs.Pos`
* `GeometricKineticEK.Frozen.Defs.Phase`
* `GeometricKineticEK.Frozen.Defs.Phase_mk`
* `GeometricKineticEK.Frozen.Defs.Standing`
* `GeometricKineticEK.Frozen.Defs.IsPenalizedSolution`
* `GeometricKineticEK.Frozen.Defs.hitTime`
* `GeometricKineticEK.Frozen.Defs.IsTerminal`
* `GeometricKineticEK.Frozen.Defs.IsLevel`
* `GeometricKineticEK.Frozen.Defs.wellMass`
* `GeometricKineticEK.Frozen.Defs.capCusp`
* `GeometricKineticEK.Frozen.Defs.CuspSaddle`

Besides these modules and Mathlib, nothing is imported; in particular no proof from the library.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open GKEK.Raw

namespace GKEK

variable {d : ℕ}

/-- **thm:ek-cusp.** The neighborhood `V₀` depends only on `U` (with its minima) and `B`; it is
chosen before the level `λ`, the friction `γ` and the saddle data. -/
theorem ek_cusp (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B → ∀ γ > 0, CuspSaddle hd U qa qb →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), hitTime (w ε) (Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < capCusp hd U A B ε ∧ capCusp hd U A B ε < ∞) ∧
        ∀ᶠ r in 𝓝[>] (0 : ℝ),
          (fun ε => (hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => wellMass U qa r ε / (capCusp hd U A B ε).toReal := by
  sorry

end GKEK

end
