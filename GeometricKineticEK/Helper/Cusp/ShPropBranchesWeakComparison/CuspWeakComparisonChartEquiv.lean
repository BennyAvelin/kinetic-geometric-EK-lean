/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
import GeometricKineticEK.Helper.Cusp.ShEqPositiveFlux

/-!
# Chart equivalence for weak comparison

The weak comparison step in the proof of Proposition (sh:prop:branches). -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Cusp

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches): the cusp chart
gives a measure-preserving homeomorphism between product chart coordinates and phase space. -/
theorem cuspWeakComparisonChartEquiv {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    ∃ e : (Chart (d - 1) × Chart (d - 1)) ≃ₜ Phase d,
      (∀ z, e z = cuspChartPhase Ψ (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ∧
      (∀ x, e.symm x = cuspPhaseCoordinates Ψ x) ∧
      MeasurePreserving e (volume : Measure (Chart (d - 1) × Chart (d - 1)))
        (volume : Measure (Phase d)) := by
  let e : (Chart (d - 1) × Chart (d - 1)) ≃ₜ Phase d :=
    (Homeomorph.prodCongr Ψ.symm.toHomeomorph Ψ.linearIsometryEquiv.symm.toHomeomorph).trans
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).symm
  refine ⟨e, ?_, ?_, ?_⟩
  · intro z
    rfl
  · intro x
    rfl
  · have hcoords : MeasurePreserving
        (fun z : Chart (d - 1) × Chart (d - 1) =>
          (WithLp.ofLp z.1, WithLp.ofLp z.2))
        (volume : Measure (Chart (d - 1) × Chart (d - 1)))
        (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) := by
      let E := EuclideanSpace ℝ (Fin (d - 1))
      let A := ℝ × E
      have h := (WithLp.volume_preserving_ofLp ℝ E).prod
        (WithLp.volume_preserving_ofLp ℝ E)
      rw [Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
        Measure.volume_eq_prod A A]
      convert h using 1
      funext z
      rfl
    have h := (cuspPositiveFluxChartMeasurePreserving Ψ).comp hcoords
    convert h using 1
    funext z
    rfl

end GKEK.Internal.Cusp
