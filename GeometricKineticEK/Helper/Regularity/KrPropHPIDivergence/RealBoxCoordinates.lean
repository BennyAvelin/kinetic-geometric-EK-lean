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
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Prod

/-! # Closed-box integrals in real time--phase coordinates -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

private def hpiRealBoxCoordEquiv {d : ℕ} : ℝ × GKEK.Phase d ≃ᵐ
    (ℝ × (GKEK.Pos d × GKEK.Pos d)) :=
  (MeasurableEquiv.refl ℝ).prodCongr
    ((WithLp.prodContinuousLinearEquiv
      2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toHomeomorph.toMeasurableEquiv)

private theorem hpiRealBoxCoordMeasurePreserving {d : ℕ} :
    MeasurePreserving (hpiRealBoxCoordEquiv (d := d))
      (volume : Measure (ℝ × GKEK.Phase d))
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) := by
  rw [Measure.volume_eq_prod ℝ (GKEK.Phase d),
    Measure.volume_eq_prod ℝ (GKEK.Pos d × GKEK.Pos d)]
  change MeasurePreserving (Prod.map id
    ((WithLp.prodContinuousLinearEquiv
      2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toHomeomorph.toMeasurableEquiv))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Phase d)))
      ((volume : Measure ℝ).prod (volume : Measure (GKEK.Pos d × GKEK.Pos d)))
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d))

private theorem hpiRealBoxCoordPreimage {d : ℕ} (η : ℝ) :
    hpiRealBoxCoordEquiv (d := d) ⁻¹'
        (Set.Icc (-3 : ℝ) (-η) ×ˢ
          (Metric.closedBall (0 : GKEK.Pos d) 2 ×ˢ Metric.closedBall 0 3)) =
      {z : ℝ × GKEK.Phase d | -3 ≤ z.1 ∧ z.1 ≤ -η ∧
        ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3} := by
  ext z
  change (z.1 ∈ Set.Icc (-3 : ℝ) (-η) ∧
      z.2.q ∈ Metric.closedBall 0 2 ∧ z.2.p ∈ Metric.closedBall 0 3) ↔ _
  simp [Set.mem_Icc, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
    and_assoc]

private theorem hpiRealBoxCoordSymmApply {d : ℕ} (σ : ℝ)
    (q p : GKEK.Pos d) :
    (hpiRealBoxCoordEquiv (d := d)).symm (σ, (q, p)) =
      (σ, GKEK.Phase.mk q p) := rfl

private theorem hpiRealBoxCoordSymmContinuous {d : ℕ} :
    Continuous (fun y : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
      (y.1, GKEK.Phase.mk y.2.1 y.2.2)) := by
  change Continuous (fun y : ℝ × (GKEK.Pos d × GKEK.Pos d) =>
    (y.1, WithLp.toLp 2 y.2))
  exact continuous_fst.prodMk
    ((WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp continuous_snd)

/-- The divergence step in the proof of the kinetic Poincaré inequality with error: the space--time
integral over a closed time--phase box equals its iterated real-coordinate integral. -/
theorem hpi_integral_timePhase_closed_box {d : ℕ} (η : ℝ)
    (g : ℝ × GKEK.Phase d → ℝ) (hg : Continuous g) :
    (∫ σ in Set.Icc (-3 : ℝ) (-η),
      ∫ yw in Metric.closedBall (0 : GKEK.Pos d) 2 ×ˢ Metric.closedBall 0 3,
        g (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume ∂volume) =
      ∫ z in {z : ℝ × GKEK.Phase d | -3 ≤ z.1 ∧ z.1 ≤ -η ∧
        ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}, g z ∂volume := by
  let e := hpiRealBoxCoordEquiv (d := d)
  let T : Set ℝ := Set.Icc (-3 : ℝ) (-η)
  let Q : Set (GKEK.Pos d) := Metric.closedBall 0 2
  let P : Set (GKEK.Pos d) := Metric.closedBall 0 3
  let A : Set (ℝ × (GKEK.Pos d × GKEK.Pos d)) := T ×ˢ (Q ×ˢ P)
  let F : ℝ × (GKEK.Pos d × GKEK.Pos d) → ℝ := fun y => g (e.symm y)
  have hQPcompact : IsCompact (Q ×ˢ P) := by
    exact (isCompact_closedBall (0 : GKEK.Pos d) 2).prod
      (isCompact_closedBall (0 : GKEK.Pos d) 3)
  have hAcompact : IsCompact A := by
    dsimp [A, T, Q, P]
    exact isCompact_Icc.prod hQPcompact
  have hFcontinuous : Continuous F := by
    dsimp [F, e]
    exact hg.comp hpiRealBoxCoordSymmContinuous
  have hFint : IntegrableOn F A volume := hFcontinuous.continuousOn.integrableOn_compact hAcompact
  have hpre : e ⁻¹' A =
      {z : ℝ × GKEK.Phase d | -3 ≤ z.1 ∧ z.1 ≤ -η ∧
        ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3} := by
    exact hpiRealBoxCoordPreimage η
  have hmp : MeasurePreserving e
      (volume : Measure (ℝ × GKEK.Phase d))
      (volume : Measure (ℝ × (GKEK.Pos d × GKEK.Pos d))) :=
    hpiRealBoxCoordMeasurePreserving
  have hcoord :
      (∫ z in {z : ℝ × GKEK.Phase d | -3 ≤ z.1 ∧ z.1 ≤ -η ∧
        ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}, g z ∂volume) =
      ∫ y in A, F y ∂volume := by
    rw [← hpre]
    simpa [F, e] using
      hmp.setIntegral_preimage_emb e.measurableEmbedding F A
  have htime :
      (∫ y in A, F y ∂volume) =
        ∫ σ in T, ∫ yw in Q ×ˢ P, F (σ, yw) ∂volume ∂volume := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Pos d × GKEK.Pos d),
      ← Measure.prod_restrict T (Q ×ˢ P)]
    have hFprod : Integrable F ((volume.restrict T).prod (volume.restrict (Q ×ˢ P))) := by
      change Integrable F ((volume.prod volume).restrict (T ×ˢ (Q ×ˢ P))) at hFint
      rw [← Measure.prod_restrict T (Q ×ˢ P)] at hFint
      exact hFint
    exact integral_prod _ hFprod
  have hFpair (σ : ℝ) (yw : GKEK.Pos d × GKEK.Pos d) :
      F (σ, yw) = g (σ, GKEK.Phase.mk yw.1 yw.2) := by
    simpa [F, e] using congrArg g (hpiRealBoxCoordSymmApply σ yw.1 yw.2)
  calc
    (∫ σ in T, ∫ yw in Q ×ˢ P, g (σ, GKEK.Phase.mk yw.1 yw.2) ∂volume ∂volume) =
        ∫ σ in T, ∫ yw in Q ×ˢ P, F (σ, yw) ∂volume ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with σ
      apply integral_congr_ae
      filter_upwards [] with yw
      exact (hFpair σ yw).symm
    _ = ∫ y in A, F y ∂volume := htime.symm
    _ = ∫ z in {z : ℝ × GKEK.Phase d | -3 ≤ z.1 ∧ z.1 ≤ -η ∧
          ‖z.2.q‖ ≤ 2 ∧ ‖z.2.p‖ ≤ 3}, g z ∂volume := hcoord.symm

end GKEK.Internal.Regularity
