/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import TauCeti.MeasureTheory.Measure.Haar.Prod
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Weak momentum derivative from almost-everywhere smooth slices
-/

@[expose] public noncomputable section

open MeasureTheory Measure Set Filter
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem forceEnergyPhaseVolumeIsAddHaar {d : ℕ} :
    IsAddHaarMeasure (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
private theorem forceEnergy_locallyIntegrableOn_of_locallyMemLpOn {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (f : ℝ × Phase d → ℝ)
    (hf : LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  letI forceEnergySliceFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (hf K hK hKD).integrable (by norm_num)

private theorem forceEnergy_sliceCoord {d : ℕ} (z : ℝ × Phase d) (i : Fin d)
    (s : ℝ) :
    (z.1, Phase.mk z.2.q (z.2.p + s • EuclideanSpace.single i 1)) =
      z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  apply Prod.ext
  · simp
  · apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [Phase.mk, Phase.q, Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul]

private theorem forceEnergy_hasLineDeriv {d : ℕ}
    (D : Set (ℝ × Phase d)) (f : ℝ × Phase d → ℝ) (i : Fin d)
    (T : Set ℝ) [forceEnergySliceDecidableMembership :
      DecidablePred (fun t : ℝ => t ∈ T)]
    (hT : ∀ t ∈ T, ∀ x : Phase d, (t, x) ∈ D →
      DifferentiableAt ℝ (fun p : Pos d => f (t, Phase.mk x.q p)) x.p)
    (z : ℝ × Phase d) (hz : z ∈ D)
    (g g' : ℝ × Phase d → ℝ)
    (hg : ∀ y, g y = if y.1 ∈ T then f y else 0)
    (hg' : ∀ y, g' y = if y.1 ∈ T then GKEK.spacetimeMomentumPartial f i y else 0) :
    HasLineDerivAt ℝ g (g' z) z (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  classical
  by_cases hzT : z.1 ∈ T
  · let slice : Pos d → ℝ := fun p => f (z.1, Phase.mk z.2.q p)
    have hdiff : DifferentiableAt ℝ slice z.2.p := by
      exact hT z.1 hzT z.2 hz
    let e : Pos d := EuclideanSpace.single i 1
    have hlineMomentum : HasDerivAt (fun s : ℝ => z.2.p + s • e)
        e 0 := by
      simpa [e] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add z.2.p
    have hsliceAt : HasFDerivAt slice (fderiv ℝ slice z.2.p)
        (z.2.p + (0 : ℝ) • e) := by
      simpa using hdiff.hasFDerivAt
    have hsliceLine : HasDerivAt (fun s : ℝ => slice (z.2.p + s • e))
        (fderiv ℝ slice z.2.p e) 0 := by
      simpa [Function.comp_def] using hsliceAt.comp_hasDerivAt 0 hlineMomentum
    have hcoord (s : ℝ) :
        (z.1, Phase.mk z.2.q (z.2.p + s • e)) =
          z + s • (0, Phase.mk 0 e) := by
      simpa [e] using forceEnergy_sliceCoord z i s
    have hcurve : (fun s : ℝ => g (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) =
        (fun s : ℝ => slice (z.2.p + s • e)) := by
      funext s
      rw [← hcoord s]
      rw [hg]
      simp [hzT, slice]
    have hpartial : fderiv ℝ slice z.2.p e =
        GKEK.spacetimeMomentumPartial f i z := by
      rfl
    change HasDerivAt (fun s : ℝ => g (z + s • (0, Phase.mk 0 e)))
      (g' z) 0
    have hlineRep : HasDerivAt
        (fun s : ℝ => g (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1))))
        (fderiv ℝ slice z.2.p e) 0 :=
      hsliceLine.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hcurve)
    simpa [hg', hzT, hpartial] using hlineRep
  · have hcurve : (fun s : ℝ => g (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) =
        fun _ => 0 := by
      funext s
      rw [hg]
      have htime : (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1))).1 = z.1 := by
        simp
      rw [htime]
      simp [hzT]
    change HasDerivAt (fun s : ℝ => g (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1))))
      (g' z) 0
    have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 :=
      hasDerivAt_const 0 0
    have hlineRep : HasDerivAt
        (fun s : ℝ => g (z + s • (0, Phase.mk 0 (EuclideanSpace.single i 1)))) 0 0 :=
      hconst.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hcurve)
    simpa [hg', hzT] using hlineRep

set_option linter.style.haveILetI false in
/-- Prove a step in the proof of equation (ca:eq:kinetic-force-energy-error): almost-everywhere
differentiability of the momentum slices gives the corresponding local weak line derivative on the
open spacetime domain. -/
theorem forceEnergySliceWeakDerivative {d : ℕ} (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (f : ℝ × Phase d → ℝ) (i : Fin d)
    (hf : LocallyMemLpOn volume D f)
    (hf' : LocallyMemLpOn volume D (GKEK.spacetimeMomentumPartial f i))
    (hsmooth : ∀ᵐ t ∂volume, ∀ x : Phase d, (t, x) ∈ D →
      DifferentiableAt ℝ (fun p : Pos d => f (t, Phase.mk x.q p)) x.p) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ f (GKEK.spacetimeMomentumPartial f i)
      (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
  classical
  letI forceEnergySlicePhaseVolumeHaar :
      IsAddHaarMeasure (volume : Measure (Phase d)) :=
    forceEnergyPhaseVolumeIsAddHaar
  letI forceEnergySliceSpacetimeVolumeHaar :
      IsAddHaarMeasure (volume : Measure (ℝ × Phase d)) := by
    rw [Measure.volume_eq_prod]
    infer_instance
  let good : ℝ → Prop := fun t =>
    ∀ x : Phase d, (t, x) ∈ D →
      DifferentiableAt ℝ (fun p : Pos d => f (t, Phase.mk x.q p)) x.p
  have hbad : volume {t | ¬ good t} = 0 := by
    rw [← MeasureTheory.ae_iff]
    exact hsmooth
  obtain ⟨N, hbadN, hNmeas, hNzero⟩ :=
    MeasureTheory.exists_measurable_superset_of_null hbad
  let T : Set ℝ := Nᶜ
  have hTmeas : MeasurableSet T := hNmeas.compl
  have hTgood : ∀ t ∈ T, good t := by
    intro t ht
    by_contra hnot
    exact ht (hbadN (by simpa [good] using hnot))
  have hTae : ∀ᵐ t ∂volume, t ∈ T := by
    rw [MeasureTheory.ae_iff]
    simpa [T] using hNzero
  have hTprod : ∀ᵐ z : ℝ × Phase d ∂volume, z.1 ∈ T := by
    have hprod : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume),
        z ∈ T ×ˢ (Set.univ : Set (Phase d)) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (hTmeas.prod MeasurableSet.univ)]
      filter_upwards [hTae] with t ht
      filter_upwards with x
      exact ⟨ht, mem_univ x⟩
    simpa only [Measure.volume_eq_prod, Set.mem_prod, Set.mem_univ, and_true] using hprod
  let g : ℝ × Phase d → ℝ := fun z => if z.1 ∈ T then f z else 0
  let g' : ℝ × Phase d → ℝ := fun z =>
    if z.1 ∈ T then GKEK.spacetimeMomentumPartial f i z else 0
  have hfg : f =ᵐ[volume] g := by
    filter_upwards [hTprod] with z hz
    simp [g, hz]
  have hderiv : GKEK.spacetimeMomentumPartial f i =ᵐ[volume] g' := by
    filter_upwards [hTprod] with z hz
    simp [g', hz]
  have hfgD : f =ᵐ[volume.restrict D] g := ae_restrict_of_ae hfg
  have hderivD : GKEK.spacetimeMomentumPartial f i =ᵐ[volume.restrict D] g' :=
    ae_restrict_of_ae hderiv
  have hfi : LocallyIntegrableOn f D volume :=
    forceEnergy_locallyIntegrableOn_of_locallyMemLpOn D hD f hf
  have hfi' : LocallyIntegrableOn (GKEK.spacetimeMomentumPartial f i) D volume :=
    forceEnergy_locallyIntegrableOn_of_locallyMemLpOn D hD _ hf'
  have hgi : LocallyIntegrableOn g D volume := LocallyIntegrableOn.congr hfgD hfi
  have hg'i : LocallyIntegrableOn g' D volume := LocallyIntegrableOn.congr hderivD hfi'
  have hwg : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ g g'
      (0, Phase.mk 0 (EuclideanSpace.single i 1)) := by
    apply TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt (Ω := ⟨D, hD⟩)
    · exact hgi
    · exact hg'i
    · intro z hz
      change z ∈ D at hz
      exact forceEnergy_hasLineDeriv D f i T (fun t ht => hTgood t ht) z hz g g'
        (fun y => rfl) (fun y => rfl)
  exact (hwg.congr_ae hfgD.symm).congr_ae_deriv hderivD.symm

end GKEK.Internal.Cauchy

end
