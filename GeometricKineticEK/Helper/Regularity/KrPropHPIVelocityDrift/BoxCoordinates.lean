/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Time and phase integrals in box coordinates -/

@[expose] public section

open MeasureTheory
open ENNReal

namespace GKEK.Internal.Regularity

private def hpiBoxPhaseCoordEquiv {d : ℕ} : GKEK.Phase d ≃ᵐ
    (GKEK.Pos d × GKEK.Pos d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toHomeomorph.toMeasurableEquiv

private theorem hpiBoxPhaseCoordMeasurePreserving {d : ℕ} :
    MeasurePreserving (hpiBoxPhaseCoordEquiv (d := d))
      (volume : Measure (GKEK.Phase d)) (volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
  change MeasurePreserving (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d) _ _
  exact WithLp.volume_preserving_ofLp _ _

private def hpiBoxSpaceTimeCoordEquiv {d : ℕ} : ℝ × GKEK.Phase d ≃ᵐ
    (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
  (MeasurableEquiv.refl ℝ).prodCongr hpiBoxPhaseCoordEquiv

private theorem hpiBoxSpaceTimeCoordMeasurePreserving {d : ℕ} :
    MeasurePreserving (hpiBoxSpaceTimeCoordEquiv (d := d))
      (volume : Measure (ℝ × GKEK.Phase d))
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) := by
  rw [Measure.volume_eq_prod ℝ (GKEK.Phase d),
    Measure.volume_eq_prod ℝ (GKEK.Pos d × GKEK.Pos d)]
  change MeasurePreserving (Prod.map id (hpiBoxPhaseCoordEquiv (d := d)))
    ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
    ((volume : Measure ℝ).prod (volume : Measure (GKEK.Pos d × GKEK.Pos d)))
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    hpiBoxPhaseCoordMeasurePreserving

private theorem hpiBoxLintegralEquivPreimage {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (μ : Measure α) (ν : Measure β)
    (hmp : MeasurePreserving e μ ν) (A : Set β)
    (F : β → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x in e ⁻¹' A, F (e x) ∂μ = ∫⁻ y in A, F y ∂ν := by
  calc
    ∫⁻ x in e ⁻¹' A, F (e x) ∂μ =
        ∫⁻ y, F y ∂((μ.restrict (e ⁻¹' A)).map e) := by
          exact (lintegral_map hF e.measurable).symm
    _ = ∫⁻ y in A, F y ∂ν := by
          rw [← hmp.map_eq, e.restrict_map]

private theorem hpiBoxCoordPreimage {d : ℕ} (T : Set ℝ)
    (Q P : Set (GKEK.Pos d)) :
    (hpiBoxSpaceTimeCoordEquiv (d := d)) ⁻¹' (T ×ˢ (Q ×ˢ P)) =
      {z : ℝ × GKEK.Phase d | z.1 ∈ T ∧ z.2.q ∈ Q ∧ z.2.p ∈ P} := by
  ext z
  have he : hpiBoxSpaceTimeCoordEquiv z = (z.1, (z.2.q, z.2.p)) := by
    change (z.1, hpiBoxPhaseCoordEquiv z.2) = _
    rfl
  change hpiBoxSpaceTimeCoordEquiv z ∈ T ×ˢ (Q ×ˢ P) ↔ _
  rw [he]
  rfl

private theorem hpiBoxCoordSymmApply {d : ℕ} (t : ℝ)
    (q p : GKEK.Pos d) :
    (hpiBoxSpaceTimeCoordEquiv (d := d)).symm (t, (q, p)) =
      (t, GKEK.Phase.mk q p) := by
  rfl

/-- The velocity drift step in the proof of the kinetic Poincaré inequality with error: Lebesgue
integration on time--phase boxes factors into time, position, and velocity coordinates. -/
theorem hpi_lintegral_timePhase_box {d : ℕ} (T : Set ℝ)
    (Q P : Set (GKEK.Pos d)) (H : ℝ × GKEK.Phase d → ℝ≥0∞)
    (hH : Measurable H) :
    (∫⁻ z in {z : ℝ × GKEK.Phase d | z.1 ∈ T ∧ z.2.q ∈ Q ∧ z.2.p ∈ P},
      H z ∂volume) =
    ∫⁻ t in T, ∫⁻ q in Q, ∫⁻ p in P,
      H (t, GKEK.Phase.mk q p) ∂volume ∂volume ∂volume := by
  let e := hpiBoxSpaceTimeCoordEquiv (d := d)
  let A : Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) := T ×ˢ (Q ×ˢ P)
  let H' : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ≥0∞ := fun y => H (e.symm y)
  have hpre : e ⁻¹' A =
      {z : ℝ × GKEK.Phase d | z.1 ∈ T ∧ z.2.q ∈ Q ∧ z.2.p ∈ P} := by
    exact hpiBoxCoordPreimage T Q P
  have hH' : Measurable H' := hH.comp e.symm.measurable
  have hmp : MeasurePreserving e
      (volume : Measure (ℝ × GKEK.Phase d))
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) :=
    hpiBoxSpaceTimeCoordMeasurePreserving
  calc
    (∫⁻ z in {z : ℝ × GKEK.Phase d | z.1 ∈ T ∧ z.2.q ∈ Q ∧ z.2.p ∈ P},
        H z ∂volume) = ∫⁻ z in e ⁻¹' A, H' (e z) ∂volume := by
          rw [← hpre]
          apply lintegral_congr
          intro z
          simp [H']
    _ = ∫⁻ y in A, H' y ∂volume :=
      hpiBoxLintegralEquivPreimage e volume volume hmp A H' hH'
    _ = ∫⁻ t in T, ∫⁻ u in Q ×ˢ P, H' (t, u) ∂volume ∂volume := by
          rw [Measure.volume_eq_prod ℝ (GKEK.Pos d × GKEK.Pos d),
            ← Measure.prod_restrict T (Q ×ˢ P)]
          exact lintegral_prod _ hH'.aemeasurable
    _ = ∫⁻ t in T, ∫⁻ q in Q, ∫⁻ p in P,
          H' (t, (q, p)) ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          rw [Measure.volume_eq_prod (GKEK.Pos d) (GKEK.Pos d),
            ← Measure.prod_restrict Q P]
          exact lintegral_prod _ (hH'.comp (by fun_prop :
            Measurable (fun u : GKEK.Pos d × GKEK.Pos d => (t, u)))).aemeasurable
    _ = ∫⁻ t in T, ∫⁻ q in Q, ∫⁻ p in P,
          H (t, GKEK.Phase.mk q p) ∂volume ∂volume ∂volume := by
          apply lintegral_congr
          intro t
          apply lintegral_congr
          intro q
          apply lintegral_congr
          intro p
          change H (e.symm (t, (q, p))) = H (t, GKEK.Phase.mk q p)
          rw [hpiBoxCoordSymmApply]

end GKEK.Internal.Regularity
