/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Chart
import TauCeti.Analysis.Calculus.Rademacher

/-!
# A.e. differentiability of the longitudinal correction

The longitudinal barrier step in the proof of Proposition (sh:prop:branches). -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cusp

private theorem cuspLongitudinalCorrectionChartFirstQuasiMeasurePreserving {n : ℕ} :
    MeasureTheory.QuasiMeasurePreserving
      (fun z : Chart n × Chart n => (WithLp.ofLp z.1).1)
      (volume : Measure (Chart n × Chart n)) (volume : Measure ℝ) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A := ℝ × E
  have hbase : MeasurePreserving
      (fun z : Chart n × Chart n => (WithLp.ofLp z.1, WithLp.ofLp z.2))
      (volume : Measure (Chart n × Chart n)) (volume : Measure (A × A)) := by
    have hp := (WithLp.volume_preserving_ofLp ℝ E).prod
      (WithLp.volume_preserving_ofLp ℝ E)
    rw [MeasureTheory.Measure.volume_eq_prod (Chart n) (Chart n),
      MeasureTheory.Measure.volume_eq_prod A A]
    exact hp
  have hfstAA : MeasureTheory.QuasiMeasurePreserving (Prod.fst : A × A → A)
      (volume : Measure (A × A)) (volume : Measure A) := by
    rw [MeasureTheory.Measure.volume_eq_prod A A]
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hfstA : MeasureTheory.QuasiMeasurePreserving (Prod.fst : A → ℝ)
      (volume : Measure A) (volume : Measure ℝ) := by
    change MeasureTheory.QuasiMeasurePreserving Prod.fst
      ((volume : Measure ℝ).prod (volume : Measure E)) (volume : Measure ℝ)
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have h := hfstA.comp (hfstAA.comp hbase.quasiMeasurePreserving)
  convert h using 1
  funext z
  rfl

/-- Proves the longitudinal barrier step in the proof of Proposition (sh:prop:branches): on the
longitudinal slab, the convex profile and the backward integral correction have their expected
derivatives almost everywhere. -/
theorem cuspLongitudinalCorrectionDerivative
    {n : ℕ} {S : Set (Chart n × Chart n)} {f j : ℝ → ℝ} {δ : ℝ}
    (hS : ∀ z ∈ S, (WithLp.ofLp z.1).1 ∈ Ioo 0 δ)
    (hfconv : ConvexOn ℝ Set.univ f)
    (hj : IntervalIntegrable j volume 0 δ) :
    ∀ᵐ z ∂(volume.restrict S),
      let s := (WithLp.ofLp z.1).1
      s ∈ Ioo 0 δ ∧ DifferentiableAt ℝ f s ∧
        HasDerivAt (fun q : ℝ => ∫ t in q..δ, j t) (-j s) s := by
  let slab : Set (Chart n × Chart n) :=
    {z | (WithLp.ofLp z.1).1 ∈ Ioo (0 : ℝ) δ}
  have hslab_meas : MeasurableSet slab := by
    have hcont : Continuous (fun z : Chart n × Chart n => (WithLp.ofLp z.1).1) := by
      change Continuous (Prod.fst ∘ (WithLp.ofLp ∘ Prod.fst))
      exact continuous_fst.comp
        ((WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin n))).comp continuous_fst)
    exact measurableSet_Ioo.preimage hcont.measurable
  have hf_ae : ∀ᵐ s ∂(volume : Measure ℝ), DifferentiableAt ℝ f s := by
    filter_upwards [hfconv.ae_differentiableAt_of_mem (μ := volume)] with s hs
    exact hs (Set.mem_univ s)
  have hj_ae := hj.ae_hasDerivAt_integral
  have hqmp := cuspLongitudinalCorrectionChartFirstQuasiMeasurePreserving (n := n)
  have hf_chart : ∀ᵐ z ∂(volume : Measure (Chart n × Chart n)),
      DifferentiableAt ℝ f ((WithLp.ofLp z.1).1) := hqmp.ae hf_ae
  have hj_chart := hqmp.ae hj_ae
  have hf_slab : ∀ᵐ z ∂(volume.restrict slab),
      DifferentiableAt ℝ f ((WithLp.ofLp z.1).1) := ae_restrict_of_ae hf_chart
  have hj_slab : ∀ᵐ z ∂(volume.restrict slab),
      (WithLp.ofLp z.1).1 ∈ uIcc 0 δ →
        ∀ c ∈ uIcc 0 δ,
          HasDerivAt (fun q : ℝ => ∫ t in c..q, j t)
            (j ((WithLp.ofLp z.1).1)) ((WithLp.ofLp z.1).1) := ae_restrict_of_ae hj_chart
  have hresult_slab : ∀ᵐ z ∂(volume.restrict slab),
      let s := (WithLp.ofLp z.1).1
      s ∈ Ioo 0 δ ∧ DifferentiableAt ℝ f s ∧
        HasDerivAt (fun q : ℝ => ∫ t in q..δ, j t) (-j s) s := by
    filter_upwards [ae_restrict_mem hslab_meas, hf_slab, hj_slab] with z hz hf hjz
    change (WithLp.ofLp z.1).1 ∈ Ioo (0 : ℝ) δ at hz
    let s := (WithLp.ofLp z.1).1
    have hδ0 : 0 ≤ δ := le_trans hz.1.le hz.2.le
    have hs_uIcc : s ∈ uIcc 0 δ := by
      rw [uIcc_of_le hδ0]
      exact ⟨hz.1.le, hz.2.le⟩
    have hδ_uIcc : δ ∈ uIcc 0 δ := by
      rw [uIcc_of_le hδ0]
      exact ⟨hδ0, le_rfl⟩
    have hforward : HasDerivAt (fun q : ℝ => ∫ t in δ..q, j t) (j s) s :=
      hjz hs_uIcc δ hδ_uIcc
    have hbackward : HasDerivAt (fun q : ℝ => ∫ t in q..δ, j t) (-j s) s := by
      have hsymm : (fun q : ℝ => ∫ t in q..δ, j t) =
          fun q => -(∫ t in δ..q, j t) := by
        funext q
        exact intervalIntegral.integral_symm δ q
      rw [hsymm]
      exact hforward.neg
    exact ⟨hz, hf, hbackward⟩
  have hSsub : S ⊆ slab := by
    intro z hz
    exact hS z hz
  exact ae_restrict_of_ae_restrict_of_subset hSsub hresult_slab

end GKEK.Internal.Cusp
