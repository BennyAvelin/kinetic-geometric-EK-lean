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
public import GeometricKineticEK.Frozen.Defs.ham

/-!
# FROZEN: `GKEK.DiffGlobal` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, ass:ek-global (line 349).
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

/-- COPY OF the ass:ek-global clause of field `profiles` of frozen `DiffusiveSaddle`. -/
def DiffGlobal (U : Pos d → ℝ) (qa qb : Pos d) (z n : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1)))) (g : ℝ → ℝ) : Prop :=
  let N : Set (Phase d) := (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))
  let sOf : Phase d → ℝ := fun x => inner ℝ n (x - z)
  let Ws : Set (Phase d) := {x | ham U x < Hs + rs / 8}
  let Ic : Set ℝ := {s | g s < rs / 8}
  let AN : Set (Phase d) := {Phase.mk qa 0} ∪ {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, sOf x ≤ s}
  let BN : Set (Phase d) := {Phase.mk qb 0} ∪ {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, s ≤ sOf x}
  Phase.mk qa 0 ∉ closure N ∧ Phase.mk qb 0 ∉ closure N ∧ max (U qa) (U qb) < Hs - rs ∧
  (∃ δ₀ > 0, ∃ sm sp : ℝ, I.1 = Ioo sm sp ∧
    (fun c => z + P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I.2)) ⊆
        connectedComponentIn {x | ham U x < Hs - δ₀} (Phase.mk qa 0) ∧
    (fun c => z + P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I.2)) ⊆
        connectedComponentIn {x | ham U x < Hs - δ₀} (Phase.mk qb 0)) ∧
  ∀ x ∈ Ws \ closure N,
    ¬ ((closure (connectedComponentIn (Ws \ closure N) x) ∩ AN).Nonempty ∧
       (closure (connectedComponentIn (Ws \ closure N) x) ∩ BN).Nonempty)

end GKEK

end
