/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution

/-!
# Comparator challenge: existence of penalized solutions

The existence part of Lemma `ca:lem:pde-kinetic-evolution` of the manuscript
`manuscript/manuscript.tex`. It shows that the hypothesis on the family `w` in `GKEK.ek_cusp` and
`GKEK.ek_diffusive` can be met.

The statement below is byte-identical to the one in the frozen anchor
`GeometricKineticEK/Frozen/Thm/penalized_exists.lean`, in the same context (`open` commands,
namespace and variables). Its proof is the single intentional `sorry` of this file. The definitions
it uses are not repeated here: the file imports exactly the frozen definition modules that the
statement needs, each bound by hash in `formalization/declarations.json`:

* `GeometricKineticEK.Frozen.Defs.Pos`
* `GeometricKineticEK.Frozen.Defs.Phase`
* `GeometricKineticEK.Frozen.Defs.IsPenalizedSolution`

Besides these modules and Mathlib, nothing is imported; in particular no proof from the library.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- **Existence of the penalized solutions** (part of `ca:lem:pde-kinetic-evolution`), stated
separately so that the main theorems are not vacuous. Only the standing regularity and
confinement are assumed; `B` is any Borel set. -/
theorem penalized_exists (d : ℕ) (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ) (U : Pos d → ℝ)
    (hlip : LocallyLipschitz U) (hnn : ∀ q, 0 ≤ U q)
    (hcoer : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (Phase d)) (hB : MeasurableSet B) :
    ∃ w : ℝ → ℝ → ℝ → Phase d → ℝ, ∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k) := by
  sorry

end GKEK

end
