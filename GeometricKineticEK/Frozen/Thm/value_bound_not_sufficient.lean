/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.oscRemainder
public import GeometricKineticEK.Frozen.Thm.Provider.value_bound_not_sufficient

/-!
# FROZEN: `GKEK.value_bound_not_sufficient` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, sec:ek-examples (value-bound counterexample) (line 2649).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **Value bound alone does not suffice** (manuscript, `sec:ek-examples`).
With `g(s) = s²` and `R(s,y) = r(s)`,
`r` is locally Lipschitz and `|r| ≤ g²/4`, but for every transverse profile and set with finite
positive Gibbs integral and every scale allowed by `ass:ek-defect`, the defect integral is not
`o(ε Z_{G,ε})`; indeed `D_ε/(ε Z_{G,ε}) → ∞`. -/
theorem value_bound_not_sufficient :
    LocallyLipschitz oscRemainder ∧ (∀ s, |oscRemainder s| ≤ (s ^ 2) ^ 2 / 4) ∧
    ∀ (N : ℕ) (Y : Set (EuclideanSpace ℝ (Fin N))) (G : EuclideanSpace ℝ (Fin N) → ℝ),
      MeasurableSet Y → Measurable G →
      (∀ ε > 0, 0 < ∫ y in Y, Real.exp (-G y / ε) ∧
        IntegrableOn (fun y => Real.exp (-G y / ε)) Y) →
      ∀ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) → Tendsto δ (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop →
        Tendsto (fun ε =>
            (∫ c in ({s : ℝ | s ^ 2 < 2 * δ ε} ×ˢ Y),
              Real.exp (-(G c.2 + oscRemainder c.1) / ε) * |deriv oscRemainder c.1|) /
            (ε * ∫ y in Y, Real.exp (-G y / ε)))
          (𝓝[>] 0) atTop := by
  exact GKEK.Internal.value_bound_not_sufficient

end GKEK

end
