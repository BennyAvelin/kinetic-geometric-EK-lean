/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# Derivatives of the kinetic comparison convolution
-/

@[expose] public noncomputable section

open MeasureTheory
open Measure
open scoped Convolution ContDiff Laplacian

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem phaseVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (GKEK.Phase d)) := by
  letI instCauchyComparisonConvolutionDerivativesPosVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (GKEK.Pos d)) := by
    infer_instance
  letI instCauchyComparisonConvolutionDerivativesPosProductHaar :
      Measure.IsAddHaarMeasure ((volume : Measure (GKEK.Pos d)).prod volume) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (GKEK.Pos d))
      (volume : Measure (GKEK.Pos d))
  letI instCauchyComparisonConvolutionDerivativesPhasePairHaar :
      Measure.IsAddHaarMeasure (volume : Measure (GKEK.Pos d × GKEK.Pos d)) := by
    simpa only [← Measure.volume_eq_prod] using
      instCauchyComparisonConvolutionDerivativesPosProductHaar
  have hmp : MeasurePreserving (WithLp.toLp 2)
      ((volume : Measure (GKEK.Pos d)).prod volume)
      (volume : Measure (GKEK.Phase d)) :=
    WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d)
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
private instance instCauchyComparisonConvolutionDerivativesSpacetimeVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  letI instCauchyComparisonConvolutionDerivativesPhaseVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (GKEK.Phase d)) :=
    phaseVolumeHaar
  rw [Measure.volume_eq_prod]
  infer_instance

private def phaseQInclusion {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))

private def phasePInclusion {d : ℕ} : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private def qEmbed {d : ℕ} : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d)).comp phaseQInclusion

private def pEmbed {d : ℕ} : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d)).comp phasePInclusion

private def timeEmbed {d : ℕ} : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
  ContinuousLinearMap.inl ℝ ℝ (GKEK.Phase d)

private def timeDir {d : ℕ} : ℝ × GKEK.Phase d := (1, 0)

private def qDir {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  qEmbed (EuclideanSpace.single i 1)

private def pDir {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d))
    (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem phaseQInclusion_apply {d : ℕ} (q : GKEK.Pos d) :
    phaseQInclusion q = GKEK.Phase.mk q 0 := by
  simp [phaseQInclusion, GKEK.Phase.mk]

private theorem phasePInclusion_apply {d : ℕ} (p : GKEK.Pos d) :
    phasePInclusion p = GKEK.Phase.mk 0 p := by
  simp [phasePInclusion, GKEK.Phase.mk]

private theorem qEmbed_apply {d : ℕ} (q : GKEK.Pos d) :
    qEmbed q = (0, GKEK.Phase.mk q 0) := by
  simp [qEmbed, phaseQInclusion_apply]

private theorem pEmbed_apply {d : ℕ} (p : GKEK.Pos d) :
    pEmbed p = (0, GKEK.Phase.mk 0 p) := by
  simp [pEmbed, phasePInclusion_apply]

private theorem qShift {d : ℕ} (z : ℝ × GKEK.Phase d) (i : Fin d) (s : ℝ) :
    (z.1, GKEK.Phase.mk (z.2.q + s • EuclideanSpace.single i 1) z.2.p) =
      z + s • qDir i := by
  apply Prod.ext
  · simp [qDir, qEmbed_apply]
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [qDir, qEmbed_apply, GKEK.Phase.mk, WithLp.ofLp_add, WithLp.ofLp_smul]
      rfl
    · simp [qDir, qEmbed_apply, GKEK.Phase.mk, WithLp.ofLp_add, WithLp.ofLp_smul]
      rfl

private theorem pShift {d : ℕ} (z : ℝ × GKEK.Phase d) (i : Fin d) (s : ℝ) :
    (z.1, GKEK.Phase.mk z.2.q (z.2.p + s • EuclideanSpace.single i 1)) =
      z + s • pDir i := by
  apply Prod.ext
  · simp [pDir]
  · apply WithLp.ofLp_injective
    apply Prod.ext
    · simp [pDir, GKEK.Phase.mk, WithLp.ofLp_add, WithLp.ofLp_smul]
      rfl
    · simp [pDir, GKEK.Phase.mk, WithLp.ofLp_add, WithLp.ofLp_smul]
      rfl

private theorem timeShift {d : ℕ} (z : ℝ × GKEK.Phase d) (s : ℝ) :
    (z.1 + s, z.2) = z + s • timeDir := by
  apply Prod.ext <;> simp [timeDir]

private theorem dT_eq_fderiv {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ 1 f) (z : ℝ × GKEK.Phase d) :
    GKEK.dT f z = fderiv ℝ f z (timeDir (d := d)) := by
  let slice : ℝ → ℝ := fun t => f (t, z.2)
  let tmap : ℝ → ℝ × GKEK.Phase d := fun t => timeEmbed t + (0, z.2)
  have hmap : (fun t : ℝ => (t, z.2)) = tmap := by
    funext t
    simp [tmap, timeEmbed]
  have hfdMap : HasFDerivAt tmap timeEmbed z.1 := by
    exact timeEmbed.hasFDerivAt.add_const (0, z.2)
  have hcomp : HasFDerivAt (f ∘ tmap)
      ((fderiv ℝ f z).comp timeEmbed) z.1 := by
    have hf' : DifferentiableAt ℝ f z :=
      (hf.differentiable (by norm_num)).differentiableAt
    have hmap' : tmap z.1 = z := by simp [tmap, timeEmbed]
    have hfAt : HasFDerivAt f (fderiv ℝ f (tmap z.1)) (tmap z.1) := by
      rw [hmap']
      exact hf'.hasFDerivAt
    have hfAt : HasFDerivAt f (fderiv ℝ f (tmap z.1)) (tmap z.1) := by
      rw [hmap']
      exact hf'.hasFDerivAt
    have hcomp' := hfAt.comp z.1 hfdMap
    simpa only [hmap'] using hcomp'
  have hslice : slice = f ∘ tmap := by
    funext t
    rw [← hmap]
    rfl
  change deriv slice z.1 = _
  rw [hslice]
  have hderiv := (hasFDerivAt_iff_hasDerivAt).mp hcomp
  simpa [timeEmbed, timeDir, Function.comp_def] using hderiv.deriv

private theorem gradQ_coord_eq_fderiv {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ 1 f) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradQ f z i = fderiv ℝ f z (qDir i) := by
  let slice : GKEK.Pos d → ℝ := fun q => f (z.1, GKEK.Phase.mk q z.2.p)
  let qmap : GKEK.Pos d → ℝ × GKEK.Phase d := fun q => qEmbed q + (z.1, GKEK.Phase.mk 0 z.2.p)
  have hqmap : (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) = qmap := by
    funext q
    apply Prod.ext
    · simp [qmap, qEmbed_apply]
    · apply WithLp.ofLp_injective
      apply Prod.ext <;> simp [qmap, qEmbed_apply, GKEK.Phase.mk, WithLp.ofLp_add]
  have hqderiv : HasFDerivAt qmap qEmbed z.2.q := by
    exact qEmbed.hasFDerivAt.add_const (z.1, GKEK.Phase.mk 0 z.2.p)
  have hcomp : HasFDerivAt (f ∘ qmap)
      ((fderiv ℝ f z).comp qEmbed) z.2.q := by
    have hf' : DifferentiableAt ℝ f z :=
      (hf.differentiable (by norm_num)).differentiableAt
    have hmap' : qmap z.2.q = z := by
      apply Prod.ext
      · simp [qmap, qEmbed_apply]
      · apply WithLp.ofLp_injective
        simp [qmap, qEmbed_apply, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        rfl
    have hfAt : HasFDerivAt f (fderiv ℝ f (qmap z.2.q)) (qmap z.2.q) := by
      rw [hmap']
      exact hf'.hasFDerivAt
    have hfAt : HasFDerivAt f (fderiv ℝ f (qmap z.2.q)) (qmap z.2.q) := by
      rw [hmap']
      exact hf'.hasFDerivAt
    have hcomp' := hfAt.comp z.2.q hqderiv
    simpa only [hmap'] using hcomp'
  have hsliceEq : slice = f ∘ qmap := by
    funext q
    rw [← hqmap]
    rfl
  have hsliceDeriv : HasFDerivAt slice ((fderiv ℝ f z).comp qEmbed) z.2.q := by
    rw [hsliceEq]
    exact hcomp
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have hcoord : GKEK.Phase.mk e 0 = phaseQInclusion e := by
    symm
    exact phaseQInclusion_apply e
  change gradient slice z.2.q i = _
  calc
    gradient slice z.2.q i = fderiv ℝ slice z.2.q e := by
      calc
        gradient slice z.2.q i = inner ℝ (gradient slice z.2.q) e := by
          rw [EuclideanSpace.inner_single_right]
          simp
        _ = fderiv ℝ slice z.2.q e := inner_gradient_left
    _ = ((fderiv ℝ f z).comp qEmbed) e := by
      rw [hsliceDeriv.fderiv]
    _ = fderiv ℝ f z (qDir i) := by
      change _ = fderiv ℝ f z (qEmbed e)
      rfl

private theorem gradP_coord_eq_fderiv {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ 1 f) (z : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP f z i = fderiv ℝ f z (pDir i) := by
  let slice : GKEK.Pos d → ℝ := fun p => f (z.1, GKEK.Phase.mk z.2.q p)
  let pmap : GKEK.Pos d → ℝ × GKEK.Phase d := fun p => pEmbed p + (z.1, GKEK.Phase.mk z.2.q 0)
  have hpmap : (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) = pmap := by
    funext p
    apply Prod.ext
    · simp [pmap, pEmbed_apply]
    · apply WithLp.ofLp_injective
      apply Prod.ext <;> simp [pmap, pEmbed_apply, GKEK.Phase.mk, WithLp.ofLp_add]
  have hpderiv : HasFDerivAt pmap pEmbed z.2.p := by
    exact pEmbed.hasFDerivAt.add_const (z.1, GKEK.Phase.mk z.2.q 0)
  have hcomp : HasFDerivAt (f ∘ pmap)
      ((fderiv ℝ f z).comp pEmbed) z.2.p := by
    have hf' : DifferentiableAt ℝ f z :=
      (hf.differentiable (by norm_num)).differentiableAt
    have hmap' : pmap z.2.p = z := by
      apply Prod.ext
      · simp [pmap, pEmbed_apply]
      · apply WithLp.ofLp_injective
        simp [pmap, pEmbed_apply, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
        rfl
    have hfAt : HasFDerivAt f (fderiv ℝ f (pmap z.2.p)) (pmap z.2.p) := by
      rw [hmap']
      exact hf'.hasFDerivAt
    have hcomp' := hfAt.comp z.2.p hpderiv
    simpa only [hmap'] using hcomp'
  have hsliceEq : slice = f ∘ pmap := by
    funext p
    rw [← hpmap]
    rfl
  have hsliceDeriv : HasFDerivAt slice ((fderiv ℝ f z).comp pEmbed) z.2.p := by
    rw [hsliceEq]
    exact hcomp
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  change gradient slice z.2.p i = _
  calc
    gradient slice z.2.p i = fderiv ℝ slice z.2.p e := by
      calc
        gradient slice z.2.p i = inner ℝ (gradient slice z.2.p) e := by
          rw [EuclideanSpace.inner_single_right]
          simp
        _ = fderiv ℝ slice z.2.p e := inner_gradient_left
    _ = ((fderiv ℝ f z).comp pEmbed) e := by
      rw [hsliceDeriv.fderiv]
    _ = fderiv ℝ f z (pDir i) := by
      change _ = fderiv ℝ f z (pEmbed e)
      rfl

private theorem conv_smooth {d : ℕ} (w k : ℝ × GKEK.Phase d → ℝ)
    (hw : Integrable w) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k) :
    ContDiff ℝ ∞ (fun z => ∫ y, w y * k (z-y) ∂volume) := by
  let v : (ℝ × GKEK.Phase d) → ℝ := fun z => ∫ y, w y * k (z-y) ∂volume
  change ContDiff ℝ ∞ v
  have hv : v = w ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k := by
    funext z
    rw [MeasureTheory.convolution_def]
    simp [v]
  rw [hv]
  exact hkc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hw.locallyIntegrable hk

set_option linter.style.haveILetI false in
private theorem conv_fderiv {d : ℕ} (w k : ℝ × GKEK.Phase d → ℝ)
    (hw : Integrable w) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (z u : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun x => ∫ y, w y * k (x-y) ∂volume) z u =
      ∫ y, w y * fderiv ℝ k (z-y) u ∂volume := by
  let v : (ℝ × GKEK.Phase d) → ℝ := fun x => ∫ y, w y * k (x-y) ∂volume
  change fderiv ℝ v z u = _
  have hv : v = w ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k := by
    funext x
    rw [MeasureTheory.convolution_def]
    simp [v]
  have h := hkc.fderiv_convolution_right_apply (ContinuousLinearMap.mul ℝ ℝ)
    hw.locallyIntegrable hk z u
  rw [← hv] at h
  simpa [MeasureTheory.convolution_def] using h

private theorem conv_direction_integrable {d : ℕ} (w k : ℝ × GKEK.Phase d → ℝ)
    (hw : Integrable w) (hk : ContDiff ℝ 1 k) (hkc : HasCompactSupport k)
    (z u : ℝ × GKEK.Phase d) :
    Integrable (fun y => w y * fderiv ℝ k (z-y) u) := by
  let kD : (ℝ × GKEK.Phase d) → ℝ := fun x => fderiv ℝ k x u
  have hDCompact : HasCompactSupport kD := by
    exact (hkc.fderiv ℝ).comp_left (g := fun A : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => A u)
      (by simp)
  have hDCont : Continuous kD := by
    exact (hk.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hExists : ConvolutionExistsAt w kD z (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hDCompact.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hw.locallyIntegrable
      hDCont z
  have hInt := hExists.integrable
  simpa [mul_apply_eq_comp] using hInt

private theorem fderiv_reflection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : E → ℝ) (hk : ContDiff ℝ 1 k) (z y u : E) :
    fderiv ℝ (fun x => k (z-x)) y u = - fderiv ℝ k (z-y) u := by
  have hreflect : HasFDerivAt (fun x : E => z-x)
      (-ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_id y).const_sub z
  have hkAt : HasFDerivAt k (fderiv ℝ k (z-y)) (z-y) :=
    (hk.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hcomp := hkAt.comp y hreflect
  have hu := congrArg (fun A : E →L[ℝ] ℝ => A u) hcomp.fderiv
  change fderiv ℝ (fun x => k (z-x)) y u = _ at hu
  simpa only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] using hu

private theorem dT_reflection_formula {d : ℕ} (k : ℝ × GKEK.Phase d → ℝ)
    (hk : ContDiff ℝ 1 k) (z y : ℝ × GKEK.Phase d) :
    GKEK.dT (fun x => k (z-x)) y = - fderiv ℝ k (z-y) (timeDir (d := d)) := by
  have hψ : ContDiff ℝ 1 (fun x => k (z-x)) := hk.comp (by fun_prop)
  rw [dT_eq_fderiv (fun x => k (z-x)) hψ y]
  exact fderiv_reflection k hk z y (timeDir (d := d))

private theorem gradQ_reflection_formula {d : ℕ} (k : ℝ × GKEK.Phase d → ℝ)
    (hk : ContDiff ℝ 1 k) (z y : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradQ (fun x => k (z-x)) y i =
      - fderiv ℝ k (z-y) (qDir i) := by
  have hψ : ContDiff ℝ 1 (fun x => k (z-x)) := hk.comp (by fun_prop)
  rw [gradQ_coord_eq_fderiv (fun x => k (z-x)) hψ y i]
  exact fderiv_reflection k hk z y (qDir i)

private theorem gradP_reflection_formula {d : ℕ} (k : ℝ × GKEK.Phase d → ℝ)
    (hk : ContDiff ℝ 1 k) (z y : ℝ × GKEK.Phase d) (i : Fin d) :
    GKEK.gradP (fun x => k (z-x)) y i =
      - fderiv ℝ k (z-y) (pDir i) := by
  have hψ : ContDiff ℝ 1 (fun x => k (z-x)) := hk.comp (by fun_prop)
  rw [gradP_coord_eq_fderiv (fun x => k (z-x)) hψ y i]
  exact fderiv_reflection k hk z y (pDir i)

private theorem conv_gradQ {d : ℕ} (w k : ℝ × GKEK.Phase d → ℝ)
    (hw : Integrable w) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gradQ (fun x => ∫ y, w y * k (x-y) ∂volume) z =
      -(∫ y, w y • GKEK.gradQ (fun y => k (z-y)) y ∂volume) := by
  let v : (ℝ × GKEK.Phase d) → ℝ := fun x => ∫ y, w y * k (x-y) ∂volume
  let ψ : (ℝ × GKEK.Phase d) → ℝ := fun y => k (z-y)
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := by
    exact hk1.comp (by fun_prop)
  have hv1 : ContDiff ℝ 1 v :=
    (conv_smooth w k hw hk hkc).of_le (by norm_num)
  have hpoint (i : Fin d) :
      (fun y => (w y • GKEK.gradQ ψ y).ofLp i) =
        fun y => -(w y * fderiv ℝ k (z-y) (qDir i)) := by
    funext y
    change w y • GKEK.gradQ ψ y i = _
    rw [gradQ_reflection_formula k hk1 z y i]
    simp [smul_eq_mul]
  have hInt : Integrable (fun y => w y • GKEK.gradQ ψ y) volume := by
    apply Integrable.of_eval_piLp
    intro i
    rw [hpoint i]
    simpa [smul_eq_mul] using
      (conv_direction_integrable w k hw hk1 hkc z (qDir i)).neg
  apply WithLp.ofLp_injective
  funext i
  change GKEK.gradQ v z i = (-(∫ y, w y • GKEK.gradQ ψ y ∂volume)) i
  rw [gradQ_coord_eq_fderiv v hv1 z i]
  rw [conv_fderiv w k hw hk1 hkc z (qDir i)]
  change ∫ y, w y * fderiv ℝ k (z-y) (qDir i) ∂volume =
    -((∫ y, w y • GKEK.gradQ ψ y ∂volume).ofLp i)
  rw [eval_integral_piLp hInt.eval_piLp i]
  rw [hpoint i]
  simp only [integral_neg, neg_neg]

private theorem conv_gradP {d : ℕ} (w k : ℝ × GKEK.Phase d → ℝ)
    (hw : Integrable w) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (z : ℝ × GKEK.Phase d) :
    GKEK.gradP (fun x => ∫ y, w y * k (x-y) ∂volume) z =
      -(∫ y, w y • GKEK.gradP (fun y => k (z-y)) y ∂volume) := by
  let v : (ℝ × GKEK.Phase d) → ℝ := fun x => ∫ y, w y * k (x-y) ∂volume
  let ψ : (ℝ × GKEK.Phase d) → ℝ := fun y => k (z-y)
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := by
    exact hk1.comp (by fun_prop)
  have hv1 : ContDiff ℝ 1 v :=
    (conv_smooth w k hw hk hkc).of_le (by norm_num)
  have hpoint (i : Fin d) :
      (fun y => (w y • GKEK.gradP ψ y).ofLp i) =
        fun y => -(w y * fderiv ℝ k (z-y) (pDir i)) := by
    funext y
    change w y • GKEK.gradP ψ y i = _
    rw [gradP_reflection_formula k hk1 z y i]
    simp [smul_eq_mul]
  have hInt : Integrable (fun y => w y • GKEK.gradP ψ y) volume := by
    apply Integrable.of_eval_piLp
    intro i
    rw [hpoint i]
    simpa [smul_eq_mul] using
      (conv_direction_integrable w k hw hk1 hkc z (pDir i)).neg
  apply WithLp.ofLp_injective
  funext i
  change GKEK.gradP v z i = (-(∫ y, w y • GKEK.gradP ψ y ∂volume)) i
  rw [gradP_coord_eq_fderiv v hv1 z i]
  rw [conv_fderiv w k hw hk1 hkc z (pDir i)]
  change ∫ y, w y * fderiv ℝ k (z-y) (pDir i) ∂volume =
    -((∫ y, w y • GKEK.gradP ψ y ∂volume).ofLp i)
  rw [eval_integral_piLp hInt.eval_piLp i]
  rw [hpoint i]
  simp only [integral_neg, neg_neg]

private theorem conv_dT {d : ℕ} (w k : ℝ × GKEK.Phase d → ℝ)
    (hw : Integrable w) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT (fun x => ∫ y, w y * k (x-y) ∂volume) z =
      -(∫ y, w y * GKEK.dT (fun y => k (z-y)) y ∂volume) := by
  let v : (ℝ × GKEK.Phase d) → ℝ := fun x => ∫ y, w y * k (x-y) ∂volume
  let ψ : (ℝ × GKEK.Phase d) → ℝ := fun y => k (z-y)
  have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v :=
    (conv_smooth w k hw hk hkc).of_le (by norm_num)
  have hpoint : (fun y => w y * GKEK.dT ψ y) =
      fun y => -(w y * fderiv ℝ k (z-y) (timeDir (d := d))) := by
    funext y
    rw [dT_reflection_formula k hk1 z y]
    ring
  rw [dT_eq_fderiv v hv1 z]
  rw [conv_fderiv w k hw hk1 hkc z (timeDir (d := d))]
  change (∫ y, w y * fderiv ℝ k (z-y) (timeDir (d := d)) ∂volume) =
    -(∫ y, w y * GKEK.dT ψ y ∂volume)
  rw [hpoint]
  simp only [integral_neg, neg_neg]

private theorem lapP_eq_sum_spacetime_iteratedFDeriv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f)
    (z : ℝ × GKEK.Phase d) :
    GKEK.lapP f z = ∑ i : Fin d,
      iteratedFDeriv ℝ 2 f z ![pDir i, pDir i] := by
  let phaseLift : GKEK.Phase d →L[ℝ] (ℝ × GKEK.Phase d) :=
    ContinuousLinearMap.inr ℝ ℝ (GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (z.1, 0)
  let g : GKEK.Phase d → ℝ := fun x => f (z.1, x)
  let shifted : (ℝ × GKEK.Phase d) → ℝ := fun x => f (a + x)
  have hg : ContDiff ℝ 2 g := hf.comp (by fun_prop)
  have hshifted : ContDiff ℝ 2 shifted := hf.comp (by fun_prop)
  have hslice : g = shifted ∘ phaseLift := by
    funext x
    simp [g, shifted, a, phaseLift]
  have hphase := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv g hg z.2
  have hbase : a + phaseLift z.2 = z := by
    apply Prod.ext
    · simp [a, phaseLift]
    · simp [a, phaseLift]
  calc
    GKEK.lapP f z = GKEK.lapP (fun x => g x.2) (0, z.2) := by rfl
    _ = ∑ i : Fin d,
        iteratedFDeriv ℝ 2 g z.2
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] := hphase
    _ = ∑ i : Fin d, iteratedFDeriv ℝ 2 f z ![pDir i, pDir i] := by
      apply Finset.sum_congr rfl
      intro i hi
      let eP : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
      have hcomp : iteratedFDeriv ℝ 2 g z.2 ![eP, eP] =
          iteratedFDeriv ℝ 2 shifted (phaseLift z.2)
            ![phaseLift eP, phaseLift eP] := by
        rw [hslice]
        rw [phaseLift.iteratedFDeriv_comp_right hshifted z.2 (i := 2) (by norm_num)]
        simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
        congr 1
        funext j
        fin_cases j <;> rfl
      rw [hcomp, iteratedFDeriv_comp_add_left, hbase]
      rfl

private theorem lapP_reflection {d : ℕ} (k : ℝ × GKEK.Phase d → ℝ)
    (z x : ℝ × GKEK.Phase d) :
    GKEK.lapP (fun y => k (z-y)) x = GKEK.lapP k (z-x) := by
  let g : GKEK.Pos d → ℝ := fun p =>
    k (z.1 - x.1, GKEK.Phase.mk (z.2.q - x.2.q) p)
  have hslice :
      (fun p : GKEK.Pos d => k (z - (x.1, GKEK.Phase.mk x.2.q p))) =
        fun p => g (z.2.p - p) := by
    funext p
    congr 1
  have hreflect := congrFun (TauCeti.laplacian_comp_sub_left g z.2.p) x.2.p
  change Δ (fun p : GKEK.Pos d => k (z - (x.1, GKEK.Phase.mk x.2.q p))) x.2.p = _
  rw [hslice, hreflect]
  rfl

private theorem conv_second_direction_integrable {d : ℕ}
    (w k : ℝ × GKEK.Phase d → ℝ) (hw : Integrable w)
    (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    (z u v : ℝ × GKEK.Phase d) :
    Integrable (fun y => w y *
      fderiv ℝ (fun x => fderiv ℝ k x u) (z-y) v) := by
  let kD : (ℝ × GKEK.Phase d) → ℝ := fun x => fderiv ℝ k x u
  let kDD : (ℝ × GKEK.Phase d) → ℝ := fun x => fderiv ℝ kD x v
  have hDCompact : HasCompactSupport kD := by
    exact (hkc.fderiv ℝ).comp_left (g := fun A : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => A u)
      (by simp)
  have hD1 : ContDiff ℝ 1 kD := by
    exact (hk.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hDDCompact : HasCompactSupport kDD := by
    exact (hDCompact.fderiv ℝ).comp_left
      (g := fun A : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => A v) (by simp)
  have hDDCont : Continuous kDD := by
    exact (hD1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hExists : ConvolutionExistsAt w kDD z (ContinuousLinearMap.mul ℝ ℝ) volume :=
    hDDCompact.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hw.locallyIntegrable
      hDDCont z
  simpa [mul_apply_eq_comp] using hExists.integrable

private theorem fderiv_fderiv_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (hf : ContDiff ℝ 2 f) (x u v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x u =
      fderiv ℝ (fderiv ℝ f) x u v := by
  have hDiff : DifferentiableAt ℝ (fderiv ℝ f) x := by
    have hCont : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      hf.contDiffAt.fderiv_right (by norm_num)
    exact hCont.differentiableAt (by norm_num)
  have h := fderiv_clm_apply hDiff (differentiableAt_const v)
  simpa using congrArg (fun F : E →L[ℝ] ℝ => F u) h

private theorem conv_lapP {d : ℕ} (w k : ℝ × GKEK.Phase d → ℝ)
    (hw : Integrable w) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (z : ℝ × GKEK.Phase d) :
    GKEK.lapP (fun x => ∫ y, w y * k (x-y) ∂volume) z =
      ∫ y, w y * GKEK.lapP (fun y => k (z-y)) y ∂volume := by
  let v : (ℝ × GKEK.Phase d) → ℝ := fun x => ∫ y, w y * k (x-y) ∂volume
  let ψ : (ℝ × GKEK.Phase d) → ℝ := fun y => k (z-y)
  have hk2 : ContDiff ℝ 2 k := hk.of_le (by norm_num)
  have hvC2 : ContDiff ℝ 2 v := (conv_smooth w k hw hk hkc).of_le (by norm_num)
  have hvConv : v = w ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k := by
    funext x
    rw [MeasureTheory.convolution_def]
    simp [v]
  have hScalarIntegrable (i : Fin d) : Integrable
      (fun y => w y * fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i)) volume :=
    conv_second_direction_integrable w k hw hk2 hkc z (pDir i) (pDir i)
  have hterm (i : Fin d) :
      iteratedFDeriv ℝ 2 v z ![pDir i, pDir i] =
        ∫ y, w y * fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i) ∂volume := by
    have h := hkc.fderiv_fderiv_convolution_right_apply
      (ContinuousLinearMap.mul ℝ ℝ) hw.locallyIntegrable hk2 z (pDir i) (pDir i)
    rw [← hvConv] at h
    rw [MeasureTheory.convolution_def] at h
    calc
      iteratedFDeriv ℝ 2 v z ![pDir i, pDir i] =
          fderiv ℝ (fun y => fderiv ℝ v y (pDir i)) z (pDir i) := by
        rw [iteratedFDeriv_two_apply]
        simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] using
          (fderiv_fderiv_apply v hvC2 z (pDir i) (pDir i)).symm
      _ = ∫ y, w y * fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i) ∂volume := by
        simpa [mul_apply_eq_comp] using h
  have hKernelLap (y : ℝ × GKEK.Phase d) :
      GKEK.lapP ψ y = ∑ i : Fin d,
        fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i) := by
    rw [lapP_reflection k z y]
    calc
      GKEK.lapP k (z-y) = ∑ i : Fin d,
          iteratedFDeriv ℝ 2 k (z-y) ![pDir i, pDir i] :=
        lapP_eq_sum_spacetime_iteratedFDeriv k hk2 (z-y)
      _ = ∑ i : Fin d,
          fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [iteratedFDeriv_two_apply]
        simpa only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] using
          (fderiv_fderiv_apply k hk2 (z-y) (pDir i) (pDir i)).symm
  rw [lapP_eq_sum_spacetime_iteratedFDeriv v hvC2 z]
  calc
    _ = ∑ i : Fin d, ∫ y,
        w y * fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i) ∂volume := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [iteratedFDeriv_two_apply]
      simpa only [iteratedFDeriv_two_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hterm i
    _ = ∫ y, ∑ i : Fin d,
        w y * fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i) ∂volume :=
      (integral_finsetSum _ fun i hi => hScalarIntegrable i).symm
    _ = ∫ y, w y * ∑ i : Fin d,
        fderiv ℝ (fun x => fderiv ℝ k x (pDir i)) (z-y) (pDir i) ∂volume := by
      congr 1
      funext y
      rw [Finset.mul_sum]
    _ = ∫ y, w y * GKEK.lapP ψ y ∂volume := by
      congr 1
      funext y
      rw [hKernelLap]

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): smooth compact
convolution kernels commute with the time, position, momentum, and momentum-Laplacian operators,
with the reflection signs shown. -/
theorem comparisonConvolutionDerivatives {d : ℕ}
    (w k : ℝ × GKEK.Phase d → ℝ) (hw : Integrable w)
    (hk : GKEK.IsSmoothCompactTimePhaseTest k) :
    let v := fun z : ℝ × GKEK.Phase d => ∫ y, w y * k (z-y)
    ContDiff ℝ ∞ v ∧ ∀ z : ℝ × GKEK.Phase d,
      let ψ := fun y : ℝ × GKEK.Phase d => k (z-y)
      GKEK.dT v z = -(∫ y, w y * GKEK.dT ψ y) ∧
      GKEK.gradQ v z = -(∫ y, w y • GKEK.gradQ ψ y) ∧
      GKEK.gradP v z = -(∫ y, w y • GKEK.gradP ψ y) ∧
      GKEK.lapP v z = (∫ y, w y * GKEK.lapP ψ y) := by
  rcases hk with ⟨hk, hkc⟩
  constructor
  · exact conv_smooth w k hw hk hkc
  · intro z
    dsimp
    exact ⟨conv_dT w k hw hk hkc z,
      ⟨conv_gradQ w k hw hk hkc z,
        ⟨conv_gradP w k hw hk hkc z, conv_lapP w k hw hk hkc z⟩⟩⟩

end GKEK.Internal.Cauchy

end
