/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# FROZEN: `GKEK.DiffDefect` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, ass:ek-defect (line 357).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- COPY OF the ass:ek-defect clause of field `profiles` of frozen `DiffusiveSaddle`, with the
scale `δ` explicit. -/
def DiffDefect (U : Pos d → ℝ) (z : Phase d) (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (δ : ℝ → ℝ) : Prop :=
  (∀ ε > 0, 0 < δ ε) ∧ MonotoneOn δ (Ioi 0) ∧ Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop ∧
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    (fun ε => ∫ c in ({s | g s < 2 * δ ε} ×ˢ I.2),
        Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|)
      =o[𝓝[>] 0] fun ε => ε * ∫ y in I.2, Real.exp (-G y / ε)

end GKEK

end
