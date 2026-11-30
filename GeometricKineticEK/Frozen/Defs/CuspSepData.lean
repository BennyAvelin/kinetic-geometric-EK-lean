/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.IsC1Domain

/-!
# FROZEN: `GKEK.CuspSepData` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, thm:ek-separable; sh:ass:geometry; sh:ass:separation; sh:ass:sharp (line 2461).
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

/-- Separable cusp saddle data for `thm:ek-separable` with explicit parameters.
The conditions are `sh:ass:geometry` and `sh:ass:separation` as in `CuspSaddle`,
together with `sh:ass:sharp` and `R̃ = 0` on `(-a₀,a₀) × Y₀`. -/
def CuspSepData (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d)
    (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Hs a₀ r₀ rs : ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (ω : ℝ → ℝ) : Prop :=
    0 < a₀ ∧ IsOpen Y₀ ∧ Convex ℝ Y₀ ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ Y₀ ∧
    ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧
    (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
    MonotoneOn ω (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧
    Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
      |U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤ ω (g s) + ω (G y)) ∧
    0 < r₀ ∧ IsCompact (closure {y | G y < r₀}) ∧ closure {y | G y < r₀} ⊆ Y₀ ∧
    0 < rs ∧ rs ≤ r₀ ∧ (∀ t ∈ Icc 0 rs, ω t ≤ t / 8) ∧
    (∃ (ηs ε₁ : ℝ) (Os : Set (Pos d)),
      0 < ηs ∧ 0 < ε₁ ∧ qa ∈ Os ∧ qb ∉ closure Os ∧ IsC1Domain Os hd ∧
      ∫⁻ q in frontier Os, ENNReal.ofReal (Real.exp (-U q / ε₁)) ∂μHE[d - 1] < ∞ ∧
      frontier Os ∩ Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) a₀ ×ˢ Y₀)) =
        Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ Y₀)) ∧
      Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) 0 ×ˢ Y₀)) ⊆ Os ∧
      ∀ q ∈ frontier Os \ Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ {y | G y < rs})), Hs + ηs ≤ U q) ∧
    (∀ σ ∈ ({-1, 1} : Set ℝ), Tendsto (fun t : ℝ => g (σ * t) / t ^ 2) (𝓝[>] 0) atTop) ∧
    (let R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
        fun s y => U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
     ∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀, R s y - R 0 y = 0)

end GKEK

end
