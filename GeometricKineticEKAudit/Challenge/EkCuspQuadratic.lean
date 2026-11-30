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
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capCusp
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.CuspSepData
public import GeometricKineticEK.Frozen.Defs.quadForm

/-!
# Comparator challenge for `GKEK.ek_cusp_quadratic`

Source `sh:cor:cusp-time` in `manuscript/manuscript.tex`.

The statement and its context are copied from
`GeometricKineticEK/Frozen/Thm/ek_cusp_quadratic.lean`.
The imports give the frozen definitions used by the statement. The proof is the single
intentional `sorry` of this file.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

theorem ek_cusp_quadratic (d : ℕ) (hd0 : 0 < d) (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hU : Standing U qa qb)
    (Qa : Matrix (Fin d) (Fin d) ℝ) (hQa : QuadMin U qa Qa) (B : Set (Phase d)) :
    ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam : ℝ, IsLevel U qa qb lam → IsTerminal U lam qb B →
      ∀ γ > 0,
      ∀ (Ψ : Pos d ≃ᵃⁱ[ℝ] Chart (d - 1)) (Hs a₀ r₀ rs : ℝ)
        (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1)))) (g ω : ℝ → ℝ)
        (Qp : Matrix (Fin (d - 1)) (Fin (d - 1)) ℝ), Qp.PosDef →
        CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g (quadForm Qp) ω →
        (∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀, U (Ψ.symm (WithLp.toLp 2 (s, y))) = Hs - g s + quadForm Qp y) →
      ∀ A ⊆ V₀, IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B k (w ε k)) →
        ((fun ε => (capCusp hd U A B ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => ε * (2 * Real.pi * ε) ^ ((d : ℝ) - 1) / Real.sqrt Qp.det *
              Real.exp (-Hs / ε)) ∧
        ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          fun ε => 2 * Real.pi * Real.sqrt (Qp.det / Qa.det) * Real.exp ((Hs - U qa) / ε)) ∧
        ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
          |(Raw.hitTime (w ε) x).toReal /
            (2 * Real.pi * Real.sqrt (Qp.det / Qa.det) * Real.exp ((Hs - U qa) / ε)) - 1| ≤ η := by
  sorry

end GKEK

end
