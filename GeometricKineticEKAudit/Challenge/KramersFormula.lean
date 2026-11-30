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
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.hessMat
public import GeometricKineticEK.Frozen.Defs.MorseDoubleWell

/-!
# Comparator challenge for `GKEK.kramers_formula`

Source `cor:ek-morse` in `manuscript/manuscript.tex`.

The statement and its context are copied from
`GeometricKineticEK/Frozen/Thm/kramers_formula.lean`.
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

theorem kramers_formula (U : Pos d → ℝ) (qa qb qs : Pos d) (lam1 : ℝ) (e₀ : Pos d)
    (hM : MorseDoubleWell U qa qb qs lam1 e₀) (hQa : (hessMat U qa).PosDef) :
    let Hs := Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
    ∀ γ > 0,
      let F : ℝ → ℝ := fun ε => 2 * Real.pi / qsRate γ lam1 *
        Real.sqrt (|(hessMat U qs).det| / (hessMat U qa).det) * Real.exp ((Hs - U qa) / ε)
      ∀ θB > 0, ∃ ϱB > 0, ∀ rB ∈ Ioo 0 ϱB,
        ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ lam, IsLevel U qa qb lam →
          IsTerminal U lam qb (tiltedEllipsoid qb θB rB) →
          ∀ θA > 0, ∃ ϱA > 0, ∀ rA ∈ Ioo 0 ϱA,
            tiltedEllipsoid qa θA rA ⊆ V₀ → IsTerminal U lam qa (tiltedEllipsoid qa θA rA) →
            ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
              (∀ ε > 0, ∀ k > 0,
                IsPenalizedSolution U γ ε (tiltedEllipsoid qb θB rB) k (w ε k)) →
              ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)] F) ∧
              ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
                Raw.hitTime (w ε) x < ∞ ∧ |(Raw.hitTime (w ε) x).toReal / F ε - 1| ≤ η := by
  sorry

end GKEK

end
