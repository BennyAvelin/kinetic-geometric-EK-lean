/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ConvolutionDerivatives
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# Mollified linear test for kinetic comparison
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Cauchy

private theorem comparisonMollifiedLinearTestPhaseMkSelf {d : ℕ} (x : Phase d) :
    Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private def comparisonMollifiedLinearTestQInclusion {d : ℕ} :
    Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))

private def comparisonMollifiedLinearTestPInclusion {d : ℕ} :
    Pos d →L[ℝ] Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))

private theorem comparisonMollifiedLinearTestQInclusionApply {d : ℕ} (q : Pos d) :
    comparisonMollifiedLinearTestQInclusion q = Phase.mk q 0 := by
  simp [comparisonMollifiedLinearTestQInclusion, Phase.mk]

private theorem comparisonMollifiedLinearTestPInclusionApply {d : ℕ} (p : Pos d) :
    comparisonMollifiedLinearTestPInclusion p = Phase.mk 0 p := by
  simp [comparisonMollifiedLinearTestPInclusion, Phase.mk]

private def comparisonMollifiedLinearTestQDir {d : ℕ} (i : Fin d) :
    ℝ × Phase d :=
  (ContinuousLinearMap.inr ℝ ℝ (Phase d))
    (comparisonMollifiedLinearTestQInclusion (EuclideanSpace.single i 1))

private def comparisonMollifiedLinearTestPDir {d : ℕ} (i : Fin d) :
    ℝ × Phase d :=
  (ContinuousLinearMap.inr ℝ ℝ (Phase d))
    (comparisonMollifiedLinearTestPInclusion (EuclideanSpace.single i 1))

private theorem comparisonMollifiedLinearTestGradQCoordinate {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ 1 f)
    (z : ℝ × Phase d) (i : Fin d) :
    gradQ f z i = fderiv ℝ f z (comparisonMollifiedLinearTestQDir i) := by
  let slice : Pos d → ℝ := fun q => f (z.1, Phase.mk q z.2.p)
  let qmap : Pos d → ℝ × Phase d := fun q =>
    (ContinuousLinearMap.inr ℝ ℝ (Phase d))
      (comparisonMollifiedLinearTestQInclusion q) + (z.1, Phase.mk 0 z.2.p)
  have hqmap : (fun q : Pos d => (z.1, Phase.mk q z.2.p)) = qmap := by
    funext q
    apply Prod.ext
    · simp [qmap, comparisonMollifiedLinearTestQInclusionApply]
    · apply WithLp.ofLp_injective
      apply Prod.ext <;>
        simp [qmap, comparisonMollifiedLinearTestQInclusionApply, Phase.mk,
          WithLp.ofLp_add]
  have hqderiv : HasFDerivAt qmap
      ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
        comparisonMollifiedLinearTestQInclusion) z.2.q := by
    exact ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
      comparisonMollifiedLinearTestQInclusion).hasFDerivAt.add_const
        (z.1, Phase.mk 0 z.2.p)
  have hcomp : HasFDerivAt (f ∘ qmap)
      ((fderiv ℝ f z).comp
        ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
          comparisonMollifiedLinearTestQInclusion)) z.2.q := by
    have hf' : DifferentiableAt ℝ f z :=
      (hf.differentiable (by norm_num)).differentiableAt
    have hmap' : qmap z.2.q = z := by
      apply Prod.ext
      · simp [qmap, comparisonMollifiedLinearTestQInclusionApply]
      · apply WithLp.ofLp_injective
        simp [qmap, comparisonMollifiedLinearTestQInclusionApply, Phase.mk,
          Phase.q, Phase.p, WithLp.ofLp_add]
        rfl
    have hfAt : HasFDerivAt f (fderiv ℝ f (qmap z.2.q)) (qmap z.2.q) := by
      rw [hmap']
      exact hf'.hasFDerivAt
    have hcomp' := hfAt.comp z.2.q hqderiv
    simpa only [hmap'] using hcomp'
  have hsliceEq : slice = f ∘ qmap := by
    funext q
    rw [← hqmap]
    rfl
  have hsliceDeriv : HasFDerivAt slice
      ((fderiv ℝ f z).comp
        ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
          comparisonMollifiedLinearTestQInclusion)) z.2.q := by
    rw [hsliceEq]
    exact hcomp
  let e : Pos d := EuclideanSpace.single i 1
  change gradient slice z.2.q i = _
  calc
    gradient slice z.2.q i = fderiv ℝ slice z.2.q e := by
      calc
        gradient slice z.2.q i =
            inner ℝ (gradient slice z.2.q) e := by
          rw [EuclideanSpace.inner_single_right]
          simp
        _ = fderiv ℝ slice z.2.q e := inner_gradient_left
    _ = ((fderiv ℝ f z).comp
        ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
          comparisonMollifiedLinearTestQInclusion)) e := by
      rw [hsliceDeriv.fderiv]
    _ = fderiv ℝ f z (comparisonMollifiedLinearTestQDir i) := by
      rfl

private theorem comparisonMollifiedLinearTestGradPCoordinate {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ 1 f)
    (z : ℝ × Phase d) (i : Fin d) :
    gradP f z i = fderiv ℝ f z (comparisonMollifiedLinearTestPDir i) := by
  let slice : Pos d → ℝ := fun p => f (z.1, Phase.mk z.2.q p)
  let pmap : Pos d → ℝ × Phase d := fun p =>
    (ContinuousLinearMap.inr ℝ ℝ (Phase d))
      (comparisonMollifiedLinearTestPInclusion p) + (z.1, Phase.mk z.2.q 0)
  have hpmap : (fun p : Pos d => (z.1, Phase.mk z.2.q p)) = pmap := by
    funext p
    apply Prod.ext
    · simp [pmap, comparisonMollifiedLinearTestPInclusionApply]
    · apply WithLp.ofLp_injective
      apply Prod.ext <;>
        simp [pmap, comparisonMollifiedLinearTestPInclusionApply, Phase.mk,
          WithLp.ofLp_add]
  have hpderiv : HasFDerivAt pmap
      ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
        comparisonMollifiedLinearTestPInclusion) z.2.p := by
    exact ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
      comparisonMollifiedLinearTestPInclusion).hasFDerivAt.add_const
        (z.1, Phase.mk z.2.q 0)
  have hcomp : HasFDerivAt (f ∘ pmap)
      ((fderiv ℝ f z).comp
        ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
          comparisonMollifiedLinearTestPInclusion)) z.2.p := by
    have hf' : DifferentiableAt ℝ f z :=
      (hf.differentiable (by norm_num)).differentiableAt
    have hmap' : pmap z.2.p = z := by
      apply Prod.ext
      · simp [pmap, comparisonMollifiedLinearTestPInclusionApply]
      · apply WithLp.ofLp_injective
        simp [pmap, comparisonMollifiedLinearTestPInclusionApply, Phase.mk,
          Phase.q, Phase.p, WithLp.ofLp_add]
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
  have hsliceDeriv : HasFDerivAt slice
      ((fderiv ℝ f z).comp
        ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
          comparisonMollifiedLinearTestPInclusion)) z.2.p := by
    rw [hsliceEq]
    exact hcomp
  let e : Pos d := EuclideanSpace.single i 1
  change gradient slice z.2.p i = _
  calc
    gradient slice z.2.p i = fderiv ℝ slice z.2.p e := by
      calc
        gradient slice z.2.p i =
            inner ℝ (gradient slice z.2.p) e := by
          rw [EuclideanSpace.inner_single_right]
          simp
        _ = fderiv ℝ slice z.2.p e := inner_gradient_left
    _ = ((fderiv ℝ f z).comp
        ((ContinuousLinearMap.inr ℝ ℝ (Phase d)).comp
          comparisonMollifiedLinearTestPInclusion)) e := by
      rw [hsliceDeriv.fderiv]
    _ = fderiv ℝ f z (comparisonMollifiedLinearTestPDir i) := by
      rfl

private theorem comparisonMollifiedLinearTestDifferentialCongr {d : ℕ}
    (f g : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hfg : f =ᶠ[𝓝 z] g) :
    dT f z = dT g z ∧ gradQ f z = gradQ g z ∧
      gradP f z = gradP g z ∧ lapP f z = lapP g z := by
  have ht : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => g (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    have hm : Tendsto (fun t : ℝ => (t, z.2)) (𝓝 z.1) (𝓝 z) := by
      simpa using hc.tendsto
    exact hfg.comp_tendsto hm
  have hq : (fun q : Pos d => f (z.1, Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => g (z.1, Phase.mk q z.2.p)) := by
    have hc : ContinuousAt (fun q : Pos d => (z.1, Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hm : Tendsto (fun q : Pos d => (z.1, Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
      simpa [comparisonMollifiedLinearTestPhaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : Pos d => (z.1, Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : Pos d => (z.1, Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [comparisonMollifiedLinearTestPhaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => f (t, z.2)) z.1 = _
    exact ht.deriv_eq
  · change gradient (fun q : Pos d => f (z.1, Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem comparisonMollifiedLinearTestGradQContinuous {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (gradQ f) := by
  change Continuous (fun z : ℝ × Phase d =>
    WithLp.toLp 2 (fun i : Fin d => gradQ f z i))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  have hcoord (z : ℝ × Phase d) : gradQ f z i =
      fderiv ℝ f z (comparisonMollifiedLinearTestQDir i) :=
    comparisonMollifiedLinearTestGradQCoordinate f
      (hf.of_le (by norm_num)) z i
  exact ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).congr
    (fun z => (hcoord z).symm)

private theorem comparisonMollifiedLinearTestGradPContinuous {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (gradP f) := by
  change Continuous (fun z : ℝ × Phase d =>
    WithLp.toLp 2 (fun i : Fin d => gradP f z i))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
  apply continuous_pi
  intro i
  have hcoord (z : ℝ × Phase d) : gradP f z i =
      fderiv ℝ f z (comparisonMollifiedLinearTestPDir i) :=
    comparisonMollifiedLinearTestGradPCoordinate f
      (hf.of_le (by norm_num)) z i
  exact ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).congr
    (fun z => (hcoord z).symm)

private theorem comparisonMollifiedLinearTestGradQContDiff {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradQ f) := by
  change ContDiff ℝ ∞
    (fun z : ℝ × Phase d => WithLp.toLp 2 (fun i : Fin d => gradQ f z i))
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord (z : ℝ × Phase d) : gradQ f z i =
      fderiv ℝ f z (comparisonMollifiedLinearTestQDir i) :=
    comparisonMollifiedLinearTestGradQCoordinate f
      (hf.of_le (by norm_num)) z i
  have hfd : ContDiff ℝ ∞
      (fun p : (ℝ × Phase d) × (ℝ × Phase d) =>
        fderiv ℝ f p.1 p.2) :=
    hf.contDiff_fderiv_apply (m := ∞) (by simp)
  have hmap : ContDiff ℝ ∞
      (fun z : ℝ × Phase d => (z, comparisonMollifiedLinearTestQDir i)) :=
    contDiff_id.prodMk contDiff_const
  have hEq : (fun z : ℝ × Phase d => gradQ f z i) =
      fun z => fderiv ℝ f z (comparisonMollifiedLinearTestQDir i) := by
    funext z
    exact hcoord z
  rw [hEq]
  exact hfd.comp hmap

private theorem comparisonMollifiedLinearTestGradPContDiff {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (gradP f) := by
  change ContDiff ℝ ∞
    (fun z : ℝ × Phase d => WithLp.toLp 2 (fun i : Fin d => gradP f z i))
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord (z : ℝ × Phase d) : gradP f z i =
      fderiv ℝ f z (comparisonMollifiedLinearTestPDir i) :=
    comparisonMollifiedLinearTestGradPCoordinate f
      (hf.of_le (by norm_num)) z i
  have hfd : ContDiff ℝ ∞
      (fun p : (ℝ × Phase d) × (ℝ × Phase d) =>
        fderiv ℝ f p.1 p.2) :=
    hf.contDiff_fderiv_apply (m := ∞) (by simp)
  have hmap : ContDiff ℝ ∞
      (fun z : ℝ × Phase d => (z, comparisonMollifiedLinearTestPDir i)) :=
    contDiff_id.prodMk contDiff_const
  have hEq : (fun z : ℝ × Phase d => gradP f z i) =
      fun z => fderiv ℝ f z (comparisonMollifiedLinearTestPDir i) := by
    funext z
    exact hcoord z
  rw [hEq]
  exact hfd.comp hmap

private theorem comparisonMollifiedLinearTestGradQZeroOutside {d : ℕ}
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport f) : gradQ f z = 0 := by
  have hlocal : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have hcongr := comparisonMollifiedLinearTestDifferentialCongr f
    (fun _ => (0 : ℝ)) z hlocal
  simpa [gradQ, gradient] using hcongr.2.1

private theorem comparisonMollifiedLinearTestGradPZeroOutside {d : ℕ}
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport f) : gradP f z = 0 := by
  have hlocal : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz
  have hcongr := comparisonMollifiedLinearTestDifferentialCongr f
    (fun _ => (0 : ℝ)) z hlocal
  simpa [gradP, gradient] using hcongr.2.2.1

private theorem comparisonMollifiedLinearTestGradQIntegrable {d : ℕ}
    (w : ℝ × Phase d → ℝ) (hw : Integrable w)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ) :
    Integrable (fun y => w y • gradQ ψ y) volume := by
  have hcont := comparisonMollifiedLinearTestGradQContinuous ψ hψ.1
  obtain ⟨C, hC⟩ := hψ.2.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  have hbound : ∀ᵐ y ∂volume, ‖gradQ ψ y‖ ≤ max C 0 := by
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport ψ
    · exact (hC y hy).trans (le_max_left C 0)
    · rw [comparisonMollifiedLinearTestGradQZeroOutside ψ y hy]
      simp
  exact Integrable.smul_bdd (f := gradQ ψ) (φ := w) hw (max C 0)
    hcont.aestronglyMeasurable hbound

private theorem comparisonMollifiedLinearTestGradPIntegrable {d : ℕ}
    (w : ℝ × Phase d → ℝ) (hw : Integrable w)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ) :
    Integrable (fun y => w y • gradP ψ y) volume := by
  have hcont := comparisonMollifiedLinearTestGradPContinuous ψ hψ.1
  obtain ⟨C, hC⟩ := hψ.2.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  have hbound : ∀ᵐ y ∂volume, ‖gradP ψ y‖ ≤ max C 0 := by
    filter_upwards [] with y
    by_cases hy : y ∈ tsupport ψ
    · exact (hC y hy).trans (le_max_left C 0)
    · rw [comparisonMollifiedLinearTestGradPZeroOutside ψ y hy]
      simp
  exact Integrable.smul_bdd (f := gradP ψ) (φ := w) hw (max C 0)
    hcont.aestronglyMeasurable hbound

private theorem comparisonMollifiedLinearTestSetIntegralEqFull {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : MeasurableSet D)
    (F : ℝ × Phase d → ℝ) (hOff : ∀ z, z ∉ D → F z = 0) :
    ∫ z in D, F z ∂volume = ∫ z, F z ∂volume := by
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ D
  · simp [Set.indicator_of_mem, hz]
  · simp [Set.indicator_of_notMem, hz, hOff z hz]

private theorem comparisonMollifiedLinearTestKernel {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    IsSmoothCompactTimePhaseTest
      (fun z : ℝ × Phase d => θ z.1 * phaseMollifier φ δ z.2) := by
  let m : Phase d → ℝ := phaseMollifier φ δ
  let k : ℝ × Phase d → ℝ := fun z => θ z.1 * m z.2
  have hm := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hksmooth : ContDiff ℝ ∞ k := by
    dsimp [k]
    exact (hθ.comp contDiff_fst).mul (hm.1.1.comp contDiff_snd)
  have hcompact : HasCompactSupport k := by
    let K : Set (ℝ × Phase d) := tsupport θ ×ˢ tsupport m
    have hK : IsCompact K := hθc.isCompact.prod hm.1.2.isCompact
    have hsupp : Function.support k ⊆ K := by
      intro z hz
      have hne : k z ≠ 0 := by simpa [Function.mem_support] using hz
      have ht : θ z.1 ≠ 0 := by
        intro hzero
        exact hne (by simp [k, hzero])
      have hx : m z.2 ≠ 0 := by
        intro hzero
        exact hne (by simp [k, hzero])
      exact ⟨subset_tsupport θ (Function.mem_support.mpr ht),
        subset_tsupport m (Function.mem_support.mpr hx)⟩
    have htsupp : tsupport k ⊆ K :=
      closure_minimal hsupp hK.isClosed
    exact hK.of_isClosed_subset (isClosed_tsupport (f := k)) htsupp
  exact ⟨by simpa [k, m] using hksmooth, by simpa [k, m] using hcompact⟩

private theorem comparisonMollifiedLinearTestReflectionTest {d : ℕ}
    (k : ℝ × Phase d → ℝ) (hk : IsSmoothCompactTimePhaseTest k)
    (z : ℝ × Phase d) : IsSmoothCompactTimePhaseTest (fun y => k (z-y)) := by
  let τ : (ℝ × Phase d) ≃ₜ (ℝ × Phase d) := Homeomorph.subLeft z
  have hEq : (fun y : ℝ × Phase d => k (z-y)) = k ∘ τ := by
    funext y
    simp [τ, Homeomorph.subLeft]
  rcases hk with ⟨hks, hkc⟩
  have hτsmooth : ContDiff ℝ ∞ (τ : (ℝ × Phase d) → (ℝ × Phase d)) := by
    change ContDiff ℝ ∞ (fun y : ℝ × Phase d => z-y)
    fun_prop
  refine ⟨?_, ?_⟩
  · rw [hEq]
    exact hks.comp hτsmooth
  · rw [hEq]
    exact hkc.comp_homeomorph τ

private theorem comparisonMollifiedLinearTestTimeContDiff {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dT f) := by
  let F : (ℝ × Phase d) → ℝ → ℝ := fun z t => f (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry F) := by
    exact hf.comp (contDiff_snd.prodMk (by fun_prop))
  have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (F z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : dT f = fun z => fderiv ℝ (F z) z.1 (1 : ℝ) := by
    funext z
    change deriv (F z) z.1 = fderiv ℝ (F z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := F z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem comparisonMollifiedLinearTestLapPSum {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 2 g) (x : Phase d) :
    lapP (fun z => g z.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 g x
        ![Phase.mk 0 (EuclideanSpace.single i 1),
          Phase.mk 0 (EuclideanSpace.single i 1)] := by
  classical
  let s := comparisonMollifiedLinearTestPInclusion (d := d)
  let c : Phase d := Phase.mk x.q 0
  let gc : Phase d → ℝ := fun z => g (c + z)
  let slice : Pos d → ℝ := fun p => gc (s p)
  have hgc : ContDiff ℝ 2 gc := hg.comp (by fun_prop)
  have hslice : (fun p : Pos d => g (Phase.mk x.q p)) = slice := by
    funext p
    change g (Phase.mk x.q p) = g (c + s p)
    congr 1
    simp [c, s, comparisonMollifiedLinearTestPInclusionApply, Phase.mk,
      ← WithLp.toLp_add]
  rw [lapP, hslice]
  change Δ slice x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis slice
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]
  change (∑ i : Fin d, iteratedFDeriv ℝ 2 slice x.p
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) = _
  apply Finset.sum_congr rfl
  intro i hi
  have hcomp : iteratedFDeriv ℝ 2 slice x.p
      ![(EuclideanSpace.basisFun (Fin d) ℝ) i,
        (EuclideanSpace.basisFun (Fin d) ℝ) i] =
      iteratedFDeriv ℝ 2 gc (s x.p)
        ![s ((EuclideanSpace.basisFun (Fin d) ℝ) i),
          s ((EuclideanSpace.basisFun (Fin d) ℝ) i)] := by
    rw [show slice = gc ∘ s from rfl]
    rw [s.iteratedFDeriv_comp_right hgc x.p (i := 2) (by norm_num)]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      EuclideanSpace.basisFun_apply]
    congr 1
    funext j
    fin_cases j <;> rfl
  simp only [EuclideanSpace.basisFun_apply] at hcomp
  rw [hcomp, iteratedFDeriv_comp_add_left]
  congr 2
  simp only [Phase.mk, comparisonMollifiedLinearTestPInclusionApply, c, s]
  rw [← WithLp.toLp_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem comparisonMollifiedLinearTestLapPContinuous {d : ℕ}
    (f : ℝ × Phase d → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (lapP f) := by
  let pdir (i : Fin d) : ℝ × Phase d :=
    comparisonMollifiedLinearTestPDir i
  have hlap (z : ℝ × Phase d) : lapP f z =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 f z ![pdir i, pdir i] := by
    let phaseLift' : Phase d →L[ℝ] (ℝ × Phase d) :=
      ContinuousLinearMap.inr ℝ ℝ (Phase d)
    let a' : ℝ × Phase d := (z.1, 0)
    let g' : Phase d → ℝ := fun x => f (z.1, x)
    let shifted' : (ℝ × Phase d) → ℝ := fun x => f (a' + x)
    have hg' : ContDiff ℝ 2 g' := by
      exact (hf.comp (by fun_prop)).of_le (by norm_num)
    have hshifted' : ContDiff ℝ 2 shifted' := by
      exact (hf.comp (by fun_prop)).of_le (by norm_num)
    have hslice' : g' = shifted' ∘ phaseLift' := by
      funext x
      simp [g', shifted', a', phaseLift']
    have hphase := comparisonMollifiedLinearTestLapPSum
      g' hg' z.2
    have hbase' : a' + phaseLift' z.2 = z := by
      apply Prod.ext <;> simp [a', phaseLift']
    calc
      lapP f z = lapP (fun x => g' x.2) (0, z.2) := by rfl
      _ = ∑ i : Fin d,
          iteratedFDeriv ℝ 2 g' z.2
            ![Phase.mk 0 (EuclideanSpace.single i 1),
              Phase.mk 0 (EuclideanSpace.single i 1)] := hphase
      _ = ∑ i : Fin d, iteratedFDeriv ℝ 2 f z ![pdir i, pdir i] := by
        apply Finset.sum_congr rfl
        intro i hi
        let eP : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
        have hcomp : iteratedFDeriv ℝ 2 g' z.2 ![eP, eP] =
            iteratedFDeriv ℝ 2 shifted' (phaseLift' z.2)
              ![phaseLift' eP, phaseLift' eP] := by
          rw [hslice']
          rw [phaseLift'.iteratedFDeriv_comp_right hshifted' z.2
            (i := 2) (by norm_num)]
          simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
          congr 1
          funext j
          fin_cases j <;> rfl
        rw [hcomp, iteratedFDeriv_comp_add_left, hbase']
        rfl
  have hterm (i : Fin d) :
      ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
        iteratedFDeriv ℝ 2 f z ![pdir i, pdir i]) := by
    let g : (ℝ × Phase d) → ℝ := fun x =>
      fderiv ℝ f x (pdir i)
    have hfd : ContDiff ℝ ∞
        (fun p : (ℝ × Phase d) × (ℝ × Phase d) =>
          fderiv ℝ f p.1 p.2) :=
      hf.contDiff_fderiv_apply (m := ∞) (by simp)
    have hg : ContDiff ℝ ∞ g := by
      exact hfd.comp (contDiff_id.prodMk contDiff_const)
    have hsecond : ContDiff ℝ ∞
        (fun p : (ℝ × Phase d) × (ℝ × Phase d) =>
          fderiv ℝ g p.1 p.2) :=
      hg.contDiff_fderiv_apply (m := ∞) (by simp)
    have hmap : ContDiff ℝ ∞
        (fun z : ℝ × Phase d => (z, pdir i)) :=
      contDiff_id.prodMk contDiff_const
    have hEq : (fun z : ℝ × Phase d =>
        iteratedFDeriv ℝ 2 f z ![pdir i, pdir i]) =
        fun z => fderiv ℝ g z (pdir i) := by
      funext z
      have hfdiff : DifferentiableAt ℝ (fderiv ℝ f) z :=
        (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z
      rw [iteratedFDeriv_two_apply, fderiv_clm_apply hfdiff
        (differentiableAt_const _)]
      simp
    rw [hEq]
    exact hsecond.comp hmap
  rw [funext hlap]
  exact ContDiff.sum (s := Finset.univ) (fun i hi => hterm i)

private theorem comparisonMollifiedLinearTestMulIntegrable {d : ℕ}
    (w : ℝ × Phase d → ℝ) (hw : Integrable w)
    (f : ℝ × Phase d → ℝ) (hf : Continuous f)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKf : tsupport f ⊆ K) : Integrable (fun y => w y * f y) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have hbound : ∀ᵐ y ∂volume, ‖f y‖ ≤ max C 0 := by
    filter_upwards [] with y
    by_cases hy : y ∈ K
    · exact (hC y hy).trans (le_max_left C 0)
    · have hnot : y ∉ tsupport f := fun hmem => hy (hKf hmem)
      have hzero : f y = 0 := by
        by_contra hne
        exact hnot (subset_tsupport f (Function.mem_support.mpr hne))
      rw [hzero]
      simp
  exact hw.mul_bdd hf.aestronglyMeasurable hbound

private theorem comparisonMollifiedLinearTestTsupportOfZero {d : ℕ}
    (f : ℝ × Phase d → ℝ) (K : Set (ℝ × Phase d))
    (hKclosed : IsClosed K) (hzero : ∀ y, y ∉ K → f y = 0) :
    tsupport f ⊆ K := by
  change closure (Function.support f) ⊆ K
  apply closure_minimal
  · intro y hy
    by_contra hnot
    have hzero' := hzero y hnot
    have hne : f y ≠ 0 := by simpa [Function.mem_support] using hy
    exact hne hzero'
  · exact hKclosed

private theorem comparisonMollifiedLinearTestFDerivReflection
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiff ℝ 1 f) (z y u : E) :
    fderiv ℝ (fun x => f (z-x)) y u = -fderiv ℝ f (z-y) u := by
  have hmap : HasFDerivAt (fun x : E => z-x)
      (-ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_id y).const_sub z
  have hfAt : HasFDerivAt f (fderiv ℝ f (z-y)) (z-y) :=
    (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hcomp := hfAt.comp y hmap
  have hEval := congrArg (fun L : E →L[ℝ] ℝ => L u) hcomp.fderiv
  change fderiv ℝ (fun x => f (z-x)) y u = _ at hEval
  simpa only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearMap.id_apply, map_neg] using hEval

private theorem comparisonMollifiedLinearTestCommPoint {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (θ : ℝ → ℝ)
    (z y : ℝ × Phase d) (ψ : ℝ × Phase d → ℝ)
    (hψ : ContDiff ℝ ∞ ψ)
    (hψeq : ψ = fun x => θ (z.1 - x.1) * phaseMollifier φ δ (z.2 - x.2)) :
    inner ℝ (z.2.p-y.2.p) (gradQ ψ y)
      - γ * inner ℝ (z.2.p-y.2.p) (gradP ψ y)
      + γ * (d : ℝ) * ψ y =
      -θ (z.1 - y.1) * commutatorKernel .forward γ φ δ (z.2 - y.2) := by
  let m : Phase d → ℝ := phaseMollifier φ δ
  let g : Phase d → ℝ := fun x => ψ (y.1,x)
  let g₀ : Phase d → ℝ := fun x => m (z.2-x)
  let e : Phase d := z.2-y.2
  let b : Phase d := linearDrift .forward γ e
  have hm := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hg : ContDiff ℝ 1 g := by
    exact (hψ.comp (by fun_prop)).of_le (by norm_num)
  have hphase := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg y.2 e.p
    (-γ • e.p)
  have he : e.p = z.2.p-y.2.p := by
    simp [e, Phase.p]
  have hb : b = Phase.mk e.p (-γ • e.p) := by
    simp [b, linearDrift]
  have hlinear :
      inner ℝ (z.2.p-y.2.p) (gradQ ψ y)
        - γ * inner ℝ (z.2.p-y.2.p) (gradP ψ y) =
        fderiv ℝ g y.2 b := by
    rw [hb, hphase]
    simp only [g, GKEK.gradQ, GKEK.gradP]
    rw [he, real_inner_smul_left]
    ring
  have hreflect : fderiv ℝ g₀ y.2 b = -fderiv ℝ m (z.2-y.2) b := by
    simpa only [g₀] using
      comparisonMollifiedLinearTestFDerivReflection m
        (hm.1.1.of_le (by norm_num)) z.2 y.2 b
  have hslice : g = fun x => θ (z.1-y.1) * g₀ x := by
    funext x
    change ψ (y.1,x) = θ (z.1-y.1) * m (z.2-x)
    rw [hψeq]
  have hg₀Diff : DifferentiableAt ℝ g₀ y.2 := by
    exact (hm.1.1.differentiable (by norm_num)).differentiableAt.comp y.2
      (differentiableAt_id.const_sub z.2)
  have hderiv : fderiv ℝ g y.2 b =
      -θ (z.1-y.1) * inner ℝ b (gradient m (z.2-y.2)) := by
    rw [hslice, fderiv_const_mul hg₀Diff, smul_apply,
      smul_eq_mul, hreflect]
    have hgrad : fderiv ℝ m (z.2-y.2) b =
        inner ℝ b (gradient m (z.2-y.2)) := by
      calc
        fderiv ℝ m (z.2-y.2) b = inner ℝ (gradient m (z.2-y.2)) b :=
          inner_gradient_left.symm
        _ = inner ℝ b (gradient m (z.2-y.2)) := real_inner_comm _ _
    rw [hgrad]
    ring
  have hψy : ψ y = θ (z.1-y.1) * m (z.2-y.2) := by
    rw [hψeq]
  rw [hlinear, hderiv, hψy]
  simp [commutatorKernel, linearDriftDerivative, b, m]
  ring

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): testing the weak
comparison inequality with a reflected product mollifier gives the pointwise inequality for the
mollified solution, with the linear kinetic commutator explicit. -/
theorem comparisonMollifiedLinearTest {d : ℕ}
    (γ ε : ℝ) (_hγ : 0 < γ) (_hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (θ : ℝ → ℝ)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθ0 : ∀ t, 0 ≤ θ t)
    (w s : ℝ × Phase d → ℝ) (hw : Integrable w) (_hs : Integrable s)
    (hweak : ∀ ψ : ℝ × Phase d → ℝ,
      IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
      (∀ z, 0 ≤ ψ z) →
      OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ
        ≤ ∫ y in D, s y * ψ y) :
    let k := fun y : ℝ × Phase d => θ y.1 * phaseMollifier φ δ y.2
    let v := fun z : ℝ × Phase d => ∫ y, w y * k (z-y)
    let c := fun z : ℝ × Phase d =>
      ∫ y, w y * θ (z.1-y.1) *
        commutatorKernel .forward γ φ δ (z.2-y.2)
    ∀ z, tsupport (fun y => k (z-y)) ⊆ D →
      dT v z - generator (fun _ => 0) γ ε v z
        ≤ (∫ y, s y * k (z-y)) - c z := by
  intro k v c z hz
  let ψ : ℝ × Phase d → ℝ := fun y => k (z-y)
  let K : Set (ℝ × Phase d) := tsupport ψ
  let A : ℝ × Phase d → ℝ := fun y =>
    -dT ψ y - spacetimeLebesgueAdjointFor .forward (fun _ => 0) γ ε ψ y
  let R : ℝ × Phase d → ℝ := fun y =>
    inner ℝ (z.2.p-y.2.p) (gradQ ψ y)
      - γ * inner ℝ (z.2.p-y.2.p) (gradP ψ y)
      + γ * (d : ℝ) * ψ y
  have hk : IsSmoothCompactTimePhaseTest k :=
    comparisonMollifiedLinearTestKernel φ hφ δ θ hθ hθc
  have hψ : IsSmoothCompactTimePhaseTest ψ :=
    comparisonMollifiedLinearTestReflectionTest k hk z
  have hK : IsCompact K := by simpa [K] using hψ.2.isCompact
  have hψnonneg : ∀ y, 0 ≤ ψ y := by
    intro y
    have hm : 0 ≤ phaseMollifier φ δ (z.2-y.2) := by
      unfold phaseMollifier
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _)
        (hφ.2.1 ((δ.1⁻¹) • (z.2-y.2)))
    exact mul_nonneg (hθ0 (z.1-y.1)) hm
  have hψeq : ψ = fun y => θ (z.1-y.1) * phaseMollifier φ δ (z.2-y.2) := by
    funext y
    rfl
  have htime : ContDiff ℝ ∞ (dT ψ) :=
    comparisonMollifiedLinearTestTimeContDiff ψ hψ.1
  have hgradQ : ContDiff ℝ ∞ (gradQ ψ) :=
    comparisonMollifiedLinearTestGradQContDiff ψ hψ.1
  have hgradP : ContDiff ℝ ∞ (gradP ψ) :=
    comparisonMollifiedLinearTestGradPContDiff ψ hψ.1
  have hlap : ContDiff ℝ ∞ (lapP ψ) :=
    comparisonMollifiedLinearTestLapPContinuous ψ hψ.1
  have hmomentum : ContDiff ℝ ∞ (fun y : ℝ × Phase d => y.2.p) := by
    change ContDiff ℝ ∞ (fun y : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp y.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hzeroGrad : gradient (fun _ : Pos d => (0 : ℝ)) = 0 := by
    ext i
    simp [gradient]
  have hS : ContDiff ℝ ∞ (fun y : ℝ × Phase d =>
      -inner ℝ y.2.p (gradQ ψ y)
        + inner ℝ (γ • y.2.p) (gradP ψ y)
        + γ * (d : ℝ) * ψ y + γ * ε * lapP ψ y) := by
    have hq : ContDiff ℝ ∞ (fun y : ℝ × Phase d =>
        inner ℝ y.2.p (gradQ ψ y)) :=
      contDiff_inner.comp (hmomentum.prodMk hgradQ)
    have hpvec : ContDiff ℝ ∞ (fun y : ℝ × Phase d => γ • y.2.p) :=
      (show ContDiff ℝ ∞ (fun _ : ℝ × Phase d => γ) from contDiff_const).smul
        hmomentum
    have hp : ContDiff ℝ ∞ (fun y : ℝ × Phase d =>
        inner ℝ (γ • y.2.p) (gradP ψ y)) :=
      contDiff_inner.comp (hpvec.prodMk hgradP)
    exact hq.neg.add hp |>.add (contDiff_const.mul hψ.1)
      |>.add (contDiff_const.mul hlap)
  have hAcd : ContDiff ℝ ∞ A := by
    dsimp [A]
    simpa [spacetimeLebesgueAdjointFor, hzeroGrad] using htime.neg.sub hS
  have hAcont : Continuous A := hAcd.continuous
  have hRcd : ContDiff ℝ ∞ R := by
    dsimp [R]
    have hdiffMomentum : ContDiff ℝ ∞ (fun y : ℝ × Phase d => z.2.p-y.2.p) :=
      contDiff_const.sub hmomentum
    have hpairQ : ContDiff ℝ ∞
        (fun y : ℝ × Phase d => (z.2.p-y.2.p, gradQ ψ y)) :=
      hdiffMomentum.prodMk hgradQ
    have hpairP : ContDiff ℝ ∞
        (fun y : ℝ × Phase d => (z.2.p-y.2.p, gradP ψ y)) :=
      hdiffMomentum.prodMk hgradP
    have hq : ContDiff ℝ ∞ (fun y : ℝ × Phase d =>
        inner ℝ (z.2.p-y.2.p) (gradQ ψ y)) := contDiff_inner.comp hpairQ
    have hp : ContDiff ℝ ∞ (fun y : ℝ × Phase d =>
        inner ℝ (z.2.p-y.2.p) (gradP ψ y)) := contDiff_inner.comp hpairP
    exact hq.sub (contDiff_const.mul hp) |>.add
      (contDiff_const.mul hψ.1)
  have hRcont : Continuous R := hRcd.continuous
  have hAoff (y : ℝ × Phase d) (hy : y ∉ K) : A y = 0 := by
    have hlocal : ψ =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (by simpa [K] using hy)
    have hdiff := comparisonMollifiedLinearTestDifferentialCongr ψ
      (fun _ => (0 : ℝ)) y hlocal
    have hψy : ψ y = 0 := by simpa using hlocal.self_of_nhds
    dsimp [A]
    simp only [spacetimeLebesgueAdjointFor]
    rw [hdiff.1, hdiff.2.1, hdiff.2.2.1, hdiff.2.2.2]
    simp [hψy, gradQ, gradP, lapP, dT, gradient]
  have hRoff (y : ℝ × Phase d) (hy : y ∉ K) : R y = 0 := by
    have hlocal : ψ =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (by simpa [K] using hy)
    have hdiff := comparisonMollifiedLinearTestDifferentialCongr ψ
      (fun _ => (0 : ℝ)) y hlocal
    have hψy : ψ y = 0 := by simpa using hlocal.self_of_nhds
    dsimp [R]
    rw [hdiff.2.1, hdiff.2.2.1]
    simp [hψy, gradQ, gradP, gradient]
  have hAts := comparisonMollifiedLinearTestTsupportOfZero A K hK.isClosed hAoff
  have hRts := comparisonMollifiedLinearTestTsupportOfZero R K hK.isClosed hRoff
  have hAint : Integrable (fun y => w y * A y) :=
    comparisonMollifiedLinearTestMulIntegrable w hw A hAcont K hK hAts
  have hRint : Integrable (fun y => w y * R y) :=
    comparisonMollifiedLinearTestMulIntegrable w hw R hRcont K hK hRts
  have hconv := comparisonConvolutionDerivatives w k hw hk
  have hvSmooth : ContDiff ℝ ∞ v := by simpa [v, k] using hconv.1
  have hconvZ := hconv.2 z
  have hdtv : dT v z = -(∫ y, w y * dT ψ y) := by
    simpa [v, ψ, k] using hconvZ.1
  have hgradQv : gradQ v z = -(∫ y, w y • gradQ ψ y) := by
    simpa [v, ψ, k] using hconvZ.2.1
  have hgradPv : gradP v z = -(∫ y, w y • gradP ψ y) := by
    simpa [v, ψ, k] using hconvZ.2.2.1
  have hlapv : lapP v z = ∫ y, w y * lapP ψ y := by
    simpa [v, ψ, k] using hconvZ.2.2.2
  have hgradQint : Integrable (fun y => w y • gradQ ψ y) :=
    comparisonMollifiedLinearTestGradQIntegrable w hw ψ hψ
  have hgradPint : Integrable (fun y => w y • gradP ψ y) :=
    comparisonMollifiedLinearTestGradPIntegrable w hw ψ hψ
  have hQscalar :
      ∫ y, w y * inner ℝ z.2.p (gradQ ψ y) =
        inner ℝ z.2.p (∫ y, w y • gradQ ψ y) := by
    calc
      _ = ∫ y, inner ℝ z.2.p (w y • gradQ ψ y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by simp [inner_smul_right]
      _ = _ := integral_inner hgradQint z.2.p
  have hPscalar :
      ∫ y, w y * inner ℝ (γ • z.2.p) (gradP ψ y) =
        inner ℝ (γ • z.2.p) (∫ y, w y • gradP ψ y) := by
    calc
      _ = ∫ y, inner ℝ (γ • z.2.p) (w y • gradP ψ y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by simp [inner_smul_right]
      _ = _ := integral_inner hgradPint (γ • z.2.p)
  have hoperatorAux :
      dT v z - generator (fun _ => 0) γ ε v z =
        -(∫ y, w y * dT ψ y) +
          inner ℝ z.2.p (∫ y, w y • gradQ ψ y) -
          inner ℝ (γ • z.2.p) (∫ y, w y • gradP ψ y) -
          γ * ε * (∫ y, w y * lapP ψ y) := by
    simp only [generator]
    simp only [hzeroGrad, Pi.zero_apply, zero_add]
    rw [hdtv, hgradQv, hgradPv, hlapv]
    simp only [inner_neg_right]
    ring
  have hdtneg :
      -(∫ y, w y * dT ψ y) = ∫ y, w y * (-dT ψ y) := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by ring
  have hoperator :
      dT v z - generator (fun _ => 0) γ ε v z =
        (∫ y, w y * (-dT ψ y)) +
          (∫ y, w y * inner ℝ z.2.p (gradQ ψ y)) -
          (∫ y, w y * inner ℝ (γ • z.2.p) (gradP ψ y)) -
          γ * ε * (∫ y, w y * lapP ψ y) := by
    calc
      _ = -(∫ y, w y * dT ψ y) +
          inner ℝ z.2.p (∫ y, w y • gradQ ψ y) -
          inner ℝ (γ • z.2.p) (∫ y, w y • gradP ψ y) -
          γ * ε * (∫ y, w y * lapP ψ y) := hoperatorAux
      _ = _ := by rw [hdtneg, hQscalar, hPscalar]
  have hBterms :
      (∫ y, w y * (-dT ψ y)) +
          (∫ y, w y * inner ℝ z.2.p (gradQ ψ y)) -
          (∫ y, w y * inner ℝ (γ • z.2.p) (gradP ψ y)) -
          γ * ε * (∫ y, w y * lapP ψ y) =
        ∫ y, w y * (A y + R y) := by
    have hdtInt : Integrable (fun y => w y * (-dT ψ y)) := by
      have hzero (y : ℝ × Phase d) (hy : y ∉ K) : -dT ψ y = 0 := by
        have hlocal : ψ =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (by simpa [K] using hy)
        have hdiff := comparisonMollifiedLinearTestDifferentialCongr ψ
          (fun _ => (0 : ℝ)) y hlocal
        rw [hdiff.1]
        simp [dT]
      have hts := comparisonMollifiedLinearTestTsupportOfZero
        (fun y => -dT ψ y) K hK.isClosed hzero
      exact comparisonMollifiedLinearTestMulIntegrable w hw (fun y => -dT ψ y)
        htime.continuous.neg K hK hts
    have hqScalarCont : Continuous (fun y => inner ℝ z.2.p (gradQ ψ y)) :=
      continuous_inner.comp (continuous_const.prodMk hgradQ.continuous)
    have hqInt : Integrable (fun y => w y * inner ℝ z.2.p (gradQ ψ y)) := by
      have hzero (y : ℝ × Phase d) (hy : y ∉ K) :
          inner ℝ z.2.p (gradQ ψ y) = 0 := by
        have hlocal : ψ =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (by simpa [K] using hy)
        have hdiff := comparisonMollifiedLinearTestDifferentialCongr ψ
          (fun _ => (0 : ℝ)) y hlocal
        have hgradzero : gradQ ψ y = 0 := by
          rw [hdiff.2.1]
          simp [gradQ, gradient]
        simp [hgradzero]
      have hts := comparisonMollifiedLinearTestTsupportOfZero
        (fun y => inner ℝ z.2.p (gradQ ψ y)) K hK.isClosed hzero
      exact comparisonMollifiedLinearTestMulIntegrable w hw _
        hqScalarCont K hK hts
    have hpScalarCont : Continuous (fun y => inner ℝ (γ • z.2.p) (gradP ψ y)) :=
      continuous_inner.comp (continuous_const.prodMk hgradP.continuous)
    have hpInt : Integrable (fun y => w y * inner ℝ (γ • z.2.p) (gradP ψ y)) := by
      have hzero (y : ℝ × Phase d) (hy : y ∉ K) :
          inner ℝ (γ • z.2.p) (gradP ψ y) = 0 := by
        have hlocal : ψ =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (by simpa [K] using hy)
        have hdiff := comparisonMollifiedLinearTestDifferentialCongr ψ
          (fun _ => (0 : ℝ)) y hlocal
        have hgradzero : gradP ψ y = 0 := by
          rw [hdiff.2.2.1]
          simp [gradP, gradient]
        simp [hgradzero]
      have hts := comparisonMollifiedLinearTestTsupportOfZero
        (fun y => inner ℝ (γ • z.2.p) (gradP ψ y)) K hK.isClosed hzero
      exact comparisonMollifiedLinearTestMulIntegrable w hw _
        hpScalarCont K hK hts
    have hlapInt : Integrable (fun y => w y * lapP ψ y) := by
      have hzero (y : ℝ × Phase d) (hy : y ∉ K) : lapP ψ y = 0 := by
        have hlocal : ψ =ᶠ[𝓝 y] 0 :=
          notMem_tsupport_iff_eventuallyEq.mp (by simpa [K] using hy)
        have hdiff := comparisonMollifiedLinearTestDifferentialCongr ψ
          (fun _ => (0 : ℝ)) y hlocal
        rw [hdiff.2.2.2]
        simp [lapP]
      have hts := comparisonMollifiedLinearTestTsupportOfZero
        (lapP ψ) K hK.isClosed hzero
      exact comparisonMollifiedLinearTestMulIntegrable w hw (lapP ψ)
        hlap.continuous K hK hts
    let fdt : ℝ × Phase d → ℝ := fun y => w y * (-dT ψ y)
    let fq : ℝ × Phase d → ℝ := fun y => w y * inner ℝ z.2.p (gradQ ψ y)
    let fp : ℝ × Phase d → ℝ := fun y =>
      w y * inner ℝ (γ • z.2.p) (gradP ψ y)
    let fl : ℝ × Phase d → ℝ := fun y => w y * lapP ψ y
    have hlin :
        (∫ y, fdt y) + (∫ y, fq y) - (∫ y, fp y) -
            γ * ε * (∫ y, fl y) =
          ∫ y, fdt y + fq y - fp y - γ * ε * fl y := by
      have hadd : ∫ y, fdt y + fq y = (∫ y, fdt y) + (∫ y, fq y) :=
        integral_add hdtInt hqInt
      have hsub : ∫ y, (fdt y + fq y) - fp y =
          (∫ y, fdt y + fq y) - (∫ y, fp y) :=
        integral_sub (hdtInt.add hqInt) hpInt
      have hconst : γ * ε * (∫ y, fl y) =
          ∫ y, (γ * ε) * fl y := by
        simpa [mul_assoc] using
          (integral_const_mul (γ * ε) fl).symm
      have hlast : ∫ y, (fdt y + fq y - fp y) - (γ * ε) * fl y =
          (∫ y, fdt y + fq y - fp y) - ∫ y, (γ * ε) * fl y :=
        integral_sub ((hdtInt.add hqInt).sub hpInt) (hlapInt.const_mul (γ * ε))
      calc
        _ = ((∫ y, fdt y + fq y) - ∫ y, fp y) -
              γ * ε * (∫ y, fl y) := by rw [← hadd]
        _ = (∫ y, (fdt y + fq y) - fp y) -
              γ * ε * (∫ y, fl y) := by rw [← hsub]
        _ = (∫ y, (fdt y + fq y) - fp y) -
              ∫ y, (γ * ε) * fl y := by rw [hconst]
        _ = ∫ y, (fdt y + fq y - fp y) - (γ * ε) * fl y := hlast.symm
    calc
      _ = ∫ y, fdt y + fq y - fp y - γ * ε * fl y := by
        simpa [fdt, fq, fp, fl] using hlin
      _ = ∫ y, w y * (A y + R y) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          have hcoeff :
              -dT ψ y - spacetimeLebesgueAdjointFor .forward
                  (fun _ => 0) γ ε ψ y + R y =
                -dT ψ y + inner ℝ z.2.p (gradQ ψ y)
                  - inner ℝ (γ • z.2.p) (gradP ψ y)
                  - γ * ε * lapP ψ y := by
            simp [R, spacetimeLebesgueAdjointFor, hzeroGrad,
              inner_sub_left, inner_smul_left]
            ring
          dsimp [A]
          calc
            _ = w y * (-dT ψ y + inner ℝ z.2.p (gradQ ψ y) -
                inner ℝ (γ • z.2.p) (gradP ψ y) -
                γ * ε * lapP ψ y) := by ring
            _ = w y * (-dT ψ y - spacetimeLebesgueAdjointFor
                .forward (fun _ => 0) γ ε ψ y + R y) := by
                  exact congrArg (fun x : ℝ => w y * x) hcoeff.symm
            _ = w y * (A y + R y) := by rfl
  have hoperatorIntegral :
      dT v z - generator (fun _ => 0) γ ε v z =
        ∫ y, w y * (A y + R y) := hoperator.trans hBterms
  have hsumIntegral :
      (∫ y, w y * (A y + R y)) =
        (∫ y, w y * A y) + (∫ y, w y * R y) := by
    have hpoint (y : ℝ × Phase d) :
        w y * (A y + R y) = w y * A y + w y * R y := by ring
    calc
      ∫ y, w y * (A y + R y) =
          ∫ y, w y * A y + w y * R y := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hpoint
      _ = _ := integral_add hAint hRint
  have hPairSet :
      OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ =
        ∫ y in D, w y * A y := by
    simp [OrdinaryParabolicTestPairing, A, Measure.volume_eq_prod ℝ (Phase d)]
  have hAoffD (y : ℝ × Phase d) (hy : y ∉ D) : w y * A y = 0 := by
    have hnotK : y ∉ K := by
      intro hyK
      exact hy (hz (by simpa [K, ψ] using hyK))
    simp [hAoff y hnotK]
  have hPairFull :
      OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ =
        ∫ y, w y * A y := by
    rw [hPairSet]
    exact comparisonMollifiedLinearTestSetIntegralEqFull D hD.measurableSet
      (fun y => w y * A y) hAoffD
  have hψoffD (y : ℝ × Phase d) (hy : y ∉ D) : ψ y = 0 := by
    by_contra hne
    exact hy (hz (by
      simpa [ψ] using subset_tsupport ψ (Function.mem_support.mpr hne)))
  have hSourceFull :
      (∫ y in D, s y * ψ y) = ∫ y, s y * ψ y :=
    comparisonMollifiedLinearTestSetIntegralEqFull D hD.measurableSet
      (fun y => s y * ψ y) (fun y hy => by simp [hψoffD y hy])
  have hweak' := hweak ψ hψ hz hψnonneg
  rw [hPairFull, hSourceFull] at hweak'
  have hcorrPoint (y : ℝ × Phase d) : R y =
      -θ (z.1-y.1) * commutatorKernel .forward γ φ δ (z.2-y.2) :=
    comparisonMollifiedLinearTestCommPoint γ φ hφ δ θ z y ψ hψ.1 hψeq
  have hcorr : ∫ y, w y * R y = -c z := by
    calc
      ∫ y, w y * R y =
          ∫ y, -(w y * θ (z.1-y.1) *
            commutatorKernel .forward γ φ δ (z.2-y.2)) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          change w y * R y = _
          rw [hcorrPoint y]
          ring
      _ = -(∫ y, w y * θ (z.1-y.1) *
          commutatorKernel .forward γ φ δ (z.2-y.2)) := by rw [integral_neg]
      _ = -c z := by rfl
  have hweak'' : ∫ y, w y * A y ≤ ∫ y, s y * k (z-y) := by
    simpa [ψ] using hweak'
  change dT v z - generator (fun _ => 0) γ ε v z ≤
    (∫ y, s y * k (z-y)) - c z
  rw [hoperatorIntegral, hsumIntegral, hcorr]
  linarith

end GKEK.Internal.Cauchy

end
