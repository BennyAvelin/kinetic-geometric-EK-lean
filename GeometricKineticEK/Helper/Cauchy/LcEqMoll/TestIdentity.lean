/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.ForceSliceIbp
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Test identity for the mollified equation
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsMollifiedTestIdentity_partialContDiff {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1)) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    ψ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have htime : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d =>
        (z.1.1, Phase.mk z.1.2.q z.2)) := htime.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hψ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [f] using hpartial

private theorem lionsMollifiedTestIdentity_gradP_component {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d) :
    GKEK.gradP ψ z i =
      fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
        (EuclideanSpace.single i 1) := by
  unfold GKEK.gradP
  calc
    (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p) i =
        inner ℝ (gradient (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p
          (EuclideanSpace.single i 1) := inner_gradient_left

private theorem lionsMollifiedTestIdentity_gradP_zero_of_notMem_tsupport {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hψ : z ∉ tsupport ψ) :
    GKEK.gradP ψ z = 0 := by
  ext i
  rw [lionsMollifiedTestIdentity_gradP_component]
  have hslice : z.2.p ∉ tsupport
      (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) := by
    intro hp
    have hpair : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
      contDiff_const.prodMk contDiff_id
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hpair
    have hmap : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
      (Continuous.prodMk_right z.1).comp hphase.continuous
    have hpull := tsupport_comp_subset_preimage
      (f := fun p : Pos d => (z.1, Phase.mk z.2.q p)) ψ hmap hp
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;>
        simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply,
          WithLp.ofLp_fst, WithLp.ofLp_snd]
    exact hψ (by simpa [hmk] using hpull)
  have hfd : fderiv ℝ (fun p : Pos d => ψ (z.1, Phase.mk z.2.q p)) z.2.p = 0 :=
    fderiv_of_notMem_tsupport (𝕜 := ℝ) hslice
  rw [hfd]
  simp

private theorem lionsMollifiedTestIdentity_gradP_data {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) :
    Continuous (GKEK.gradP ψ) ∧ tsupport (GKEK.gradP ψ) ⊆ tsupport ψ := by
  have hcoords : Continuous (fun z => WithLp.ofLp (GKEK.gradP ψ z)) := by
    apply continuous_pi
    intro i
    have hi : Continuous (fun z => (GKEK.gradP ψ z) i) := by
      convert (lionsMollifiedTestIdentity_partialContDiff ψ hψ i).continuous using 1
      funext z
      exact lionsMollifiedTestIdentity_gradP_component ψ z i
    exact hi
  refine ⟨(PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hcoords, ?_⟩
  change closure (Function.support (GKEK.gradP ψ)) ⊆ tsupport ψ
  apply closure_minimal
  · intro z hz
    by_contra hnot
    have hzero : GKEK.gradP ψ z = 0 :=
      lionsMollifiedTestIdentity_gradP_zero_of_notMem_tsupport ψ z hnot
    exact (Function.mem_support.mp hz) hzero
  · exact isClosed_tsupport (f := ψ)

private theorem lionsMollifiedTestIdentity_phaseSliceTest {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (t : ℝ) (K : Set (Phase d)) (hK : IsCompact K)
    (hproj : Prod.snd '' tsupport ψ ⊆ K) :
    GKEK.IsPhaseTest (fun x => ψ (t, x)) := by
  change ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ at hψ
  have hψsmooth : ContDiff ℝ ∞ ψ := hψ.1
  let e : Phase d → ℝ × Phase d := fun x => (t, x)
  have he : Continuous e := by fun_prop
  have hpre : tsupport (fun x => ψ (t, x)) ⊆ e ⁻¹' tsupport ψ :=
    tsupport_comp_subset_preimage ψ he
  have hcompact : IsCompact (tsupport (fun x => ψ (t, x))) := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    intro x hx
    have hx' : e x ∈ tsupport ψ := hpre hx
    exact hproj ⟨e x, hx', rfl⟩
  refine ⟨hψsmooth.comp (contDiff_const.prodMk contDiff_id), hcompact⟩

set_option linter.style.haveILetI false in
/-- A step in the proof of the mollified equation through the initial time; testing the mollified
equation and integrating the force commutator by parts in momentum. -/
theorem lionsMollifiedEquation_testIdentity {d : ℕ} (U : Pos d → ℝ)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (I : Set ℝ) (hI : IsOpen I)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ Set.univ) (volume.prod volume))
    (D A : ℝ × Phase d → ℝ)
    (hEq : ∀ᵐ t ∂(volume.restrict I), ∀ x,
      D (t, x) = A (t, x) + momentumDivergence
        (fun z => forceCommutator U φ δ w z.1 z.2) (t, x))
    (hLocal : ∀ K : Set (Phase d), IsCompact K →
      MemLp D 2 (volume.restrict (I ×ˢ K)) ∧
      MemLp A 2 (volume.restrict (I ×ˢ K)) ∧
      MemLp (fun z => forceCommutator U φ δ w z.1 z.2) 2
        (volume.restrict (I ×ˢ K))) :
    ∀ ψ : ℝ × Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ I ×ˢ Set.univ →
      (∫ z in I ×ˢ Set.univ, D z * ψ z ∂(volume.prod volume)) =
        (∫ z in I ×ˢ Set.univ, A z * ψ z ∂(volume.prod volume)) -
          ∫ z in I ×ˢ Set.univ,
            inner ℝ (forceCommutator U φ δ w z.1 z.2) (GKEK.gradP ψ z)
              ∂(volume.prod volume) := by
  classical
  intro ψ hψ hψI
  change ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ at hψ
  let J : Set ℝ := Prod.fst '' tsupport ψ
  let K : Set (Phase d) := Prod.snd '' tsupport ψ
  let rect : Set (ℝ × Phase d) := J ×ˢ K
  let μJ : Measure ℝ := volume.restrict J
  let μK : Measure (Phase d) := volume.restrict K
  let μJK : Measure (ℝ × Phase d) := μJ.prod μK
  let μI : Measure ℝ := volume.restrict I
  let μStrip : Measure (ℝ × Phase d) := μI.prod volume
  let fD : ℝ × Phase d → ℝ := fun z => D z * ψ z
  let fA : ℝ × Phase d → ℝ := fun z => A z * ψ z
  let fF : ℝ × Phase d → ℝ := fun z =>
    inner ℝ (forceCommutator U φ δ w z.1 z.2) (GKEK.gradP ψ z)
  have hJ : IsCompact J := by
    dsimp [J]
    exact hψ.2.isCompact.image continuous_fst
  have hK : IsCompact K := by
    dsimp [K]
    exact hψ.2.isCompact.image continuous_snd
  have hJI : J ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hψI hz).1
  have hψsupport : tsupport ψ ⊆ rect := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hgradData := lionsMollifiedTestIdentity_gradP_data ψ hψ.1
  have hGradSupport : tsupport (GKEK.gradP ψ) ⊆ tsupport ψ := hgradData.2
  have hGradRect : tsupport (GKEK.gradP ψ) ⊆ rect := hGradSupport.trans hψsupport
  have hGradCompact : HasCompactSupport (GKEK.gradP ψ) := by
    change IsCompact (tsupport (GKEK.gradP ψ))
    exact hψ.2.isCompact.of_isClosed_subset (isClosed_tsupport _)
      hGradSupport
  obtain ⟨Bψ₀, hBψ₀⟩ := hψ.1.continuous.bounded_above_of_compact_support hψ.2
  let Bψ : ℝ := max Bψ₀ 0
  have hBψ : ∀ z, ‖ψ z‖ ≤ Bψ := fun z =>
    (hBψ₀ z).trans (le_max_left _ _)
  obtain ⟨Bgrad₀, hBgrad₀⟩ := hgradData.1.bounded_above_of_compact_support hGradCompact
  let Bgrad : ℝ := max Bgrad₀ 0
  have hBgrad : ∀ z, ‖GKEK.gradP ψ z‖ ≤ Bgrad := fun z =>
    (hBgrad₀ z).trans (le_max_left _ _)
  have hBgrad_nonneg : 0 ≤ Bgrad := le_max_right _ _
  have hLocalK := hLocal K hK
  have hDprod : MemLp D 2 ((volume.restrict I).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hLocalK.1
  have hAprod : MemLp A 2 ((volume.restrict I).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hLocalK.2.1
  have hFprod : MemLp (fun z => forceCommutator U φ δ w z.1 z.2) 2
      ((volume.restrict I).prod (volume.restrict K)) := by
    rw [Measure.prod_restrict]
    exact hLocalK.2.2
  have hJmeasure : volume.restrict J ≤ volume.restrict I :=
    Measure.restrict_mono hJI le_rfl
  have hJKmeasure : μJK ≤ (volume.restrict I).prod (volume.restrict K) := by
    exact Measure.prod_mono (by simpa [μJ] using hJmeasure) le_rfl
  have hDJK : MemLp D 2 μJK := by
    exact hDprod.mono_measure hJKmeasure
  have hAJK : MemLp A 2 μJK := by
    exact hAprod.mono_measure hJKmeasure
  have hFJK : MemLp (fun z => forceCommutator U φ δ w z.1 z.2) 2 μJK := by
    exact hFprod.mono_measure hJKmeasure
  letI instCauchyTestIdentityFiniteTime : IsFiniteMeasure μJ := by
    refine ⟨?_⟩
    simpa [μJ] using hJ.measure_lt_top
  letI instCauchyTestIdentityFinitePhase : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hK.measure_lt_top
  letI instCauchyTestIdentityFiniteProduct : IsFiniteMeasure μJK := inferInstance
  have hDint : Integrable D μJK := hDJK.integrable (by norm_num)
  have hAint : Integrable A μJK := hAJK.integrable (by norm_num)
  have hFint : Integrable (fun z => forceCommutator U φ δ w z.1 z.2) μJK :=
    hFJK.integrable (by norm_num)
  have hψaem : AEStronglyMeasurable ψ μJK := hψ.1.continuous.measurable.aestronglyMeasurable
  have hgradAEM : AEStronglyMeasurable (GKEK.gradP ψ) μJK :=
    hgradData.1.measurable.aestronglyMeasurable
  have hDψRect : Integrable fD μJK := by
    exact hDint.mul_bdd hψaem (Filter.Eventually.of_forall fun z => hBψ z)
  have hAψRect : Integrable fA μJK := by
    exact hAint.mul_bdd hψaem (Filter.Eventually.of_forall fun z => hBψ z)
  have hFNorm : Integrable
      (fun z => ‖forceCommutator U φ δ w z.1 z.2‖) μJK := hFint.norm
  have hFmajor : Integrable
      (fun z => ‖forceCommutator U φ δ w z.1 z.2‖ * Bgrad) μJK :=
    hFNorm.mul_const Bgrad
  have hFpairAEM : AEStronglyMeasurable fF μJK :=
    hFint.aestronglyMeasurable.inner hgradAEM
  have hFpairRect : Integrable fF μJK := by
    refine Integrable.mono' hFmajor hFpairAEM ?_
    filter_upwards with z
    change ‖inner ℝ (forceCommutator U φ δ w z.1 z.2) (GKEK.gradP ψ z)‖ ≤ _
    calc
      _ ≤ ‖forceCommutator U φ δ w z.1 z.2‖ * ‖GKEK.gradP ψ z‖ :=
        norm_inner_le_norm _ _
      _ ≤ ‖forceCommutator U φ δ w z.1 z.2‖ * Bgrad :=
        mul_le_mul_of_nonneg_left (hBgrad z) (norm_nonneg _)
  have hDψOn : IntegrableOn fD rect (volume.prod volume) := by
    change Integrable fD ((volume.prod volume).restrict rect)
    rw [← Measure.prod_restrict]
    exact hDψRect
  have hAψOn : IntegrableOn fA rect (volume.prod volume) := by
    change Integrable fA ((volume.prod volume).restrict rect)
    rw [← Measure.prod_restrict]
    exact hAψRect
  have hFOn : IntegrableOn fF rect (volume.prod volume) := by
    change Integrable fF ((volume.prod volume).restrict rect)
    rw [← Measure.prod_restrict]
    exact hFpairRect
  have hDψAmbient : Integrable fD (volume.prod volume) :=
    hDψOn.integrable_of_forall_notMem_eq_zero (by
      intro z hz
      have hzψ : z ∉ tsupport ψ := fun hzψ => hz (hψsupport hzψ)
      simp [fD, image_eq_zero_of_notMem_tsupport hzψ])
  have hAψAmbient : Integrable fA (volume.prod volume) :=
    hAψOn.integrable_of_forall_notMem_eq_zero (by
      intro z hz
      have hzψ : z ∉ tsupport ψ := fun hzψ => hz (hψsupport hzψ)
      simp [fA, image_eq_zero_of_notMem_tsupport hzψ])
  have hFambient : Integrable fF (volume.prod volume) :=
    hFOn.integrable_of_forall_notMem_eq_zero (by
      intro z hz
      have hzgrad : z ∉ tsupport (GKEK.gradP ψ) := fun hzg => hz (hGradRect hzg)
      simp [fF, image_eq_zero_of_notMem_tsupport hzgrad])
  have hStrip : μStrip = (volume.prod volume).restrict (I ×ˢ Set.univ) := by
    simpa [μStrip, μI] using
      (Measure.restrict_prod_eq_prod_univ
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Phase d))) (s := I))
  have hDstrip : Integrable fD μStrip := by
    rw [hStrip]
    exact hDψAmbient.mono_measure Measure.restrict_le_self
  have hAstrip : Integrable fA μStrip := by
    rw [hStrip]
    exact hAψAmbient.mono_measure Measure.restrict_le_self
  have hFstrip : Integrable fF μStrip := by
    rw [hStrip]
    exact hFambient.mono_measure Measure.restrict_le_self
  have hDslice := hDstrip.prod_right_ae
  have hAslice := hAstrip.prod_right_ae
  have hTimeSlices := aeLocallyIntegrableOnTimeSlice I Set.univ hI isOpen_univ w hw
  have hSliceIdentity : ∀ᵐ t ∂μI,
      (∫ x, D (t, x) * ψ (t, x) ∂volume) =
        (∫ x, A (t, x) * ψ (t, x) ∂volume) -
          ∫ x, inner ℝ (forceCommutator U φ δ w t x)
            (GKEK.gradP ψ (t, x)) ∂volume := by
    filter_upwards [hEq, hTimeSlices, hDslice, hAslice] with t hEqT hwT hDT hAT
    have hψt := lionsMollifiedTestIdentity_phaseSliceTest ψ hψ t K hK (by simp [K])
    let ψt : Phase d → ℝ := fun x => ψ (t, x)
    have hψtest : GKEK.IsPhaseTest ψt := by
      simpa [ψt] using hψt
    let F : ℝ × Phase d → Pos d := fun z =>
      forceCommutator U φ δ w z.1 z.2
    have hIBP := lionsForceCommutator_sliceIbp U hLip φ hφ δ w t
      (locallyIntegrableOn_univ.mp hwT) ψt hψtest
    have hgradSlice (x : Phase d) :
        GKEK.gradP (fun z : ℝ × Phase d => ψt z.2) (0, x) = GKEK.gradP ψ (t, x) := rfl
    have hdivInt : Integrable
        (fun x => ψ (t, x) * momentumDivergence F (t, x)) volume := by
      have heq : (fun x => fD (t, x) - fA (t, x)) =
          fun x => ψ (t, x) * momentumDivergence F (t, x) := by
        funext x
        change D (t, x) * ψ (t, x) - A (t, x) * ψ (t, x) = _
        rw [hEqT x]
        ring
      exact (hDT.sub hAT).congr
        (Filter.Eventually.of_forall fun x => congrFun heq x)
    calc
      _ = ∫ x, A (t, x) * ψ (t, x) +
          ψ (t, x) * momentumDivergence F (t, x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hEqT x]
        ring
      _ = (∫ x, A (t, x) * ψ (t, x) ∂volume) +
          ∫ x, ψ (t, x) * momentumDivergence F (t, x) ∂volume :=
        integral_add hAT hdivInt
      _ = (∫ x, A (t, x) * ψ (t, x) ∂volume) -
          ∫ x, inner ℝ (F (t, x))
            (GKEK.gradP (fun z : ℝ × Phase d => ψt z.2) (0, x)) ∂volume := by
        rw [hIBP]
        ring
      _ = _ := by
        apply congrArg (fun y : ℝ => (∫ x, A (t, x) * ψ (t, x) ∂volume) - y)
        apply integral_congr_ae
        filter_upwards with x
        simpa [F] using congrArg
          (fun v : Pos d => inner ℝ (F (t, x)) v) (hgradSlice x)
  have hDiter :
      (∫ z in I ×ˢ Set.univ, D z * ψ z ∂(volume.prod volume)) =
        ∫ t, (∫ x, D (t, x) * ψ (t, x) ∂volume) ∂μI := by
    calc
      _ = ∫ z, fD z ∂μStrip := by rw [hStrip]
      _ = _ := by simpa [fD, μStrip, μI] using integral_prod fD hDstrip
  have hAiter :
      (∫ z in I ×ˢ Set.univ, A z * ψ z ∂(volume.prod volume)) =
        ∫ t, (∫ x, A (t, x) * ψ (t, x) ∂volume) ∂μI := by
    calc
      _ = ∫ z, fA z ∂μStrip := by rw [hStrip]
      _ = _ := by simpa [fA, μStrip, μI] using integral_prod fA hAstrip
  have hFiter :
      (∫ z in I ×ˢ Set.univ,
        inner ℝ (forceCommutator U φ δ w z.1 z.2) (GKEK.gradP ψ z)
          ∂(volume.prod volume)) =
        ∫ t, (∫ x, inner ℝ (forceCommutator U φ δ w t x)
          (GKEK.gradP ψ (t, x)) ∂volume) ∂μI := by
    calc
      _ = ∫ z, fF z ∂μStrip := by rw [hStrip]
      _ = _ := by simpa [fF, μStrip, μI] using integral_prod fF hFstrip
  have hDouter := hDstrip.integral_prod_left
  have hAouter := hAstrip.integral_prod_left
  have hFouter := hFstrip.integral_prod_left
  calc
    _ = ∫ t, (∫ x, D (t, x) * ψ (t, x) ∂volume) ∂μI := hDiter
    _ = (∫ t, (∫ x, A (t, x) * ψ (t, x) ∂volume) ∂μI) -
        ∫ t, (∫ x, inner ℝ (forceCommutator U φ δ w t x)
          (GKEK.gradP ψ (t, x)) ∂volume) ∂μI := by
      rw [integral_congr_ae hSliceIdentity, integral_sub hAouter hFouter]
    _ = _ := by rw [← hAiter, ← hFiter]

end GKEK.Internal.Cauchy

end
