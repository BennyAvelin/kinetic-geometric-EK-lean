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
# FROZEN: `GKEK.CuspSaddle` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, sh:ass:geometry; sh:ass:separation; sh:ass:force (line 262).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- The data and hypotheses of Assumptions `sh:ass:geometry`, `sh:ass:separation` and
`sh:ass:force`, in coordinates `Ψ q = (q₁, q') ∈ ℝ × ℝ^{d-1}` given by a rigid motion. -/
-- `ω` is a nondecreasing modulus with `ω(0)=0` and `ω(t)/t → 0` (continuity is not required;
-- a continuous majorant with the same properties exists).
structure CuspSaddle (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) : Prop where
  data : ∃ (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Hs a₀ r₀ rs : ℝ) (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
      (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (ω : ℝ → ℝ),
    -- sh:ass:geometry
    0 < a₀ ∧ IsOpen Y₀ ∧ Convex ℝ Y₀ ∧ (0 : EuclideanSpace ℝ (Fin (d - 1))) ∈ Y₀ ∧
    ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
    MonotoneOn ω (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ ω t) ∧ ω 0 = 0 ∧
    Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
      |U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤ ω (g s) + ω (G y)) ∧
    0 < r₀ ∧ IsCompact (closure {y | G y < r₀}) ∧ closure {y | G y < r₀} ⊆ Y₀ ∧
    -- the fixed threshold r_* and Y = {G < r_*}
    0 < rs ∧ rs ≤ r₀ ∧ (∀ t ∈ Icc 0 rs, ω t ≤ t / 8) ∧
    -- sh:ass:separation
    (∃ (ηs ε₁ : ℝ) (Os : Set (Pos d)), 0 < ηs ∧ 0 < ε₁ ∧ qa ∈ Os ∧ qb ∉ closure Os ∧
      IsC1Domain Os hd ∧
      ∫⁻ q in frontier Os, ENNReal.ofReal (Real.exp (-U q / ε₁)) ∂μHE[d - 1] < ∞ ∧
      frontier Os ∩ Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) a₀ ×ˢ Y₀))
        = Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ Y₀)) ∧
      Ψ.symm '' (WithLp.toLp 2 '' (Ioo (-a₀) 0 ×ˢ Y₀)) ⊆ Os ∧
      ∀ q ∈ frontier Os \ Ψ.symm '' (WithLp.toLp 2 '' ({0} ×ˢ {y | G y < rs})), Hs + ηs ≤ U q) ∧
    -- sh:ass:force, with the remainder R(q₁,q') = U - (H_* - g + G) and R̃ = R(q₁,q') - R(0,q')
    (∃ a₁ C : ℝ, 0 < a₁ ∧ a₁ < a₀ ∧
      (∀ sg ∈ ({-1, 1} : Set ℝ),
        AntitoneOn (fun t => g (sg * t) / t ^ 2) (Ioo 0 a₁) ∧
        ∫⁻ t in Ioc 0 a₁, (ENNReal.ofReal (Real.sqrt (g (sg * t))))⁻¹ < ∞) ∧
      let R : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ :=
        fun s y => U (Ψ.symm (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      let Rt : ℝ → EuclideanSpace ℝ (Fin (d - 1)) → ℝ := fun s y => R s y - R 0 y
      ∀ᵐ z ∂(volume.restrict (Ioo (-a₁) a₁ ×ˢ Y₀)),
        |deriv (fun s => Rt s z.2) z.1| ≤ C * (|z.1| + Real.sqrt (G z.2)) ∧
        ‖gradient (fun y => Rt z.1 y) z.2‖ ≤ C * |z.1|)

end GKEK

end
