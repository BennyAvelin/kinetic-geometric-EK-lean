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
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.tiltedEllipsoid
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.hamHessForm
public import GeometricKineticEK.Frozen.Defs.hessMat
public import GeometricKineticEK.Frozen.Defs.MorseDoubleWell

/-!
# Comparator challenge for `GKEK.morse_double_well_global`

Source `lem:ek-morse-global` in `manuscript/manuscript.tex`.

The statement and its context are copied from
`GeometricKineticEK/Frozen/Thm/morse_double_well_global.lean`.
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

theorem morse_double_well_global (U : Pos d → ℝ) (qa qb qs : Pos d) (lam1 : ℝ) (e₀ : Pos d)
    (hM : MorseDoubleWell U qa qb qs lam1 e₀) :
    ∃ e : Pos d, (e = e₀ ∨ e = -e₀) ∧
      ∀ γ > 0, ∀ (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
        (P : Chart (2 * d - 1) ≃L[ℝ] Phase d),
        DiffChart γ (qsNormal γ lam1 e) E P (qsDiff γ lam1) →
        let g : ℝ → ℝ := fun s => qsRate γ lam1 / (2 * qsDiff γ lam1) * s ^ 2
        let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
          fun y => (1 / 2) * hamHessForm (hessMat U qs) (E y)
        let Hs := Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0)
        ∃ r₁ > 0, ∀ rs ∈ Ioc 0 r₁,
          DiffGlobal U qa qb (Phase.mk qs 0) (qsNormal γ lam1 e) P Hs rs
            ({s | g s < 4 * rs}, {y | G y < rs}) g ∧
          ∀ θA > 0, ∀ θB > 0, ∃ ϱ > 0, ∀ rA ∈ Ioo 0 ϱ, ∀ rB ∈ Ioo 0 ϱ,
            DiffPlacement U (Phase.mk qs 0) P Hs rs ({s | g s < 4 * rs}, {y | G y < rs})
              (tiltedEllipsoid qa θA rA) ∧
            DiffPlacement U (Phase.mk qs 0) P Hs rs ({s | g s < 4 * rs}, {y | G y < rs})
              (tiltedEllipsoid qb θB rB) := by
  sorry

end GKEK

end
