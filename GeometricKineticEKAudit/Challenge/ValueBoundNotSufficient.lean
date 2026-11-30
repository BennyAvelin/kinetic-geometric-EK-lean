/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.oscRemainder

/-!
# Comparator challenge for `GKEK.value_bound_not_sufficient`

Source `sec:ek-examples (value-bound counterexample)` in `manuscript/manuscript.tex`.

The statement and its context are copied from
`GeometricKineticEK/Frozen/Thm/value_bound_not_sufficient.lean`.
The imports give the frozen definitions used by the statement. The proof is the single
intentional `sorry` of this file.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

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
  sorry

end GKEK

end
