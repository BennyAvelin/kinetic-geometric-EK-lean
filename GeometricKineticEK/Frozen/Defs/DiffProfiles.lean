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
# FROZEN: `GKEK.DiffProfiles` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, ass:ek-profiles; eq:ek-neck (line 316).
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

/-- COPY OF the profile and bridge clauses of field `profiles` of frozen `DiffusiveSaddle`
(ass:ek-profiles, eq:ek-neck), with `r₀, g, G, ω` explicit. -/
def DiffProfiles (U : Pos d → ℝ) (z : Phase d) (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (Hs rs : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ) : Prop :=
    0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧
    g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀} ∧ Bornology.IsBounded {y | G y < r₀} ∧
    Hs = ham U z ∧
    MonotoneOn ω (Icc 0 r₀) ∧ (∀ t ∈ Icc 0 r₀, 0 ≤ ω t) ∧ ω 0 = 0 ∧
    Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s y, g s < r₀ → G y < r₀ →
      |ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤ ω (g s) + ω (G y)) ∧
    0 < rs ∧ 4 * rs < r₀ ∧ (∀ t ∈ Icc 0 (4 * rs), ω t ≤ t / 8) ∧
    I = ({s | g s < 4 * rs}, {y | G y < rs})

end GKEK

end
