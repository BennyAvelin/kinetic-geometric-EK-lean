/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # Measure properties of centered kinetic cylinders

The coercive limit step in the proof of the kinetic energy estimate. -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Regularity

private def centeredKineticPhaseBall {d : ℕ} (R : ℝ) : Set (GKEK.Phase d) :=
  {x | ‖x.q‖ < R ^ 3 ∧ ‖x.p‖ < R}

private theorem centeredKineticOpenCylinder_eq_prod {d : ℕ} (R : ℝ) (hR : 0 < R) :
    GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) =
      (Set.Ioo (-R ^ 2) (0 : ℝ) : Set ℝ) ×ˢ centeredKineticPhaseBall (d := d) R := by
  ext z
  dsimp [GKEK.kineticOpenCylinder, centeredKineticPhaseBall, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]
  simp only [zero_sub, sub_zero, smul_zero]
  constructor
  · rintro ⟨ht₁, ht₂, hq, hp⟩
    exact ⟨⟨ht₁, ht₂⟩, hq, hp⟩
  · rintro ⟨⟨ht₁, ht₂⟩, hq, hp⟩
    exact ⟨ht₁, ht₂, hq, hp⟩

private theorem centeredKineticCylinder_eq_prod {d : ℕ} (R : ℝ) (hR : 0 < R) :
    GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) =
      (Set.Ioc (-R ^ 2) (0 : ℝ) : Set ℝ) ×ˢ centeredKineticPhaseBall (d := d) R := by
  ext z
  dsimp [GKEK.kineticCylinder, centeredKineticPhaseBall, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]
  simp only [zero_sub, sub_zero, smul_zero]
  constructor
  · rintro ⟨ht₁, ht₂, hq, hp⟩
    exact ⟨⟨ht₁, ht₂⟩, hq, hp⟩
  · rintro ⟨⟨ht₁, ht₂⟩, hq, hp⟩
    exact ⟨ht₁, ht₂, hq, hp⟩

/-- The centered open and half-closed kinetic cylinders agree as restricted Lebesgue measures, and
the half-closed cylinder has finite measure (the coercive limit step in the proof of the kinetic
energy estimate). -/
theorem centered_kinetic_cylinder_measure {d : ℕ} (R : ℝ) (hR : 0 < R) :
    let z₀ : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 0);
    volume.restrict (GKEK.kineticOpenCylinder R hR z₀) =
        volume.restrict (GKEK.kineticCylinder R hR z₀) ∧
      volume (GKEK.kineticCylinder R hR z₀) < (∞ : ℝ≥0∞) := by
  let V := centeredKineticPhaseBall (d := d) R
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hopen : GKEK.kineticOpenCylinder R hR (0, GKEK.Phase.mk 0 0) =
      Set.Ioo (-R ^ 2) 0 ×ˢ V := by
    simpa [V] using centeredKineticOpenCylinder_eq_prod (d := d) R hR
  have hclosed : GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) =
      Set.Ioc (-R ^ 2) 0 ×ˢ V := by
    simpa [V] using centeredKineticCylinder_eq_prod (d := d) R hR
  constructor
  · apply Measure.restrict_congr_set
    rw [Measure.volume_eq_prod]
    simpa only [hopen, hclosed] using
      (Measure.set_prod_ae_eq
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure (GKEK.Phase d)))
        (Ioo_ae_eq_Ioc : Set.Ioo (-R ^ 2) (0 : ℝ) =ᵐ[volume] Set.Ioc (-R ^ 2) 0)
        (Filter.Eventually.of_forall (fun _ => Iff.rfl) :
          V =ᵐ[(volume : Measure (GKEK.Phase d))] V))
  · let K : Set (ℝ × GKEK.Phase d) :=
      Set.Icc (-R ^ 2) 0 ×ˢ
        (e.symm '' (Metric.closedBall (0 : GKEK.Pos d) (R ^ 3) ×ˢ
          Metric.closedBall (0 : GKEK.Pos d) R))
    have hKcomp : IsCompact K := by
      apply isCompact_Icc.prod
      exact ((isCompact_closedBall (0 : GKEK.Pos d) (R ^ 3)).prod
        (isCompact_closedBall (0 : GKEK.Pos d) R)).image e.symm.continuous
    have hsub : GKEK.kineticCylinder R hR (0, GKEK.Phase.mk 0 0) ⊆ K := by
      rw [hclosed]
      intro z hz
      rcases hz with ⟨ht, hx⟩
      refine ⟨?_, ?_⟩
      · exact ⟨le_of_lt ht.1, ht.2⟩
      · refine ⟨e z.2, ?_, ?_⟩
        · constructor
          · simpa [e, GKEK.Phase.q, Metric.mem_closedBall, dist_eq_norm] using
              (le_of_lt hx.1)
          · simpa [e, GKEK.Phase.p, Metric.mem_closedBall, dist_eq_norm] using
              (le_of_lt hx.2)
        · exact e.symm_apply_apply z.2
    exact (measure_mono hsub).trans_lt hKcomp.measure_lt_top

end GKEK.Internal.Regularity

end
