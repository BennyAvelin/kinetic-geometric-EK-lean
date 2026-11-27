/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError.ForceEnergyGradientOnCompact
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ConvolutionDerivatives
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.KernelConvergence
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.MollifiedLinearTest
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.MollifiedMomentum
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ProductKernels
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# Smooth local approximants for kinetic comparison
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal

namespace GKEK.Internal.Cauchy

private instance instCauchyComparisonSmoothApproximantsFactTwo :
    Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option linter.style.haveILetI false in
private theorem comparisonSmoothApproximantsPhaseVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  letI instCauchyComparisonSmoothApproximantsPosVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Pos d)) := by
    infer_instance
  letI instCauchyComparisonSmoothApproximantsPosProductHaar :
      Measure.IsAddHaarMeasure ((volume : Measure (Pos d)).prod volume) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure (Pos d))
      (volume : Measure (Pos d))
  letI instCauchyComparisonSmoothApproximantsPhasePairHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Pos d × Pos d)) := by
    simpa only [← Measure.volume_eq_prod] using
      instCauchyComparisonSmoothApproximantsPosProductHaar
  have hmp : MeasurePreserving (WithLp.toLp 2)
      ((volume : Measure (Pos d)).prod volume) (volume : Measure (Phase d)) :=
    WithLp.volume_preserving_toLp (Pos d) (Pos d)
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

set_option linter.style.haveILetI false in
private instance instCauchyComparisonSmoothApproximantsSpacetimeVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × Phase d)) := by
  letI instCauchyComparisonSmoothApproximantsPhaseVolumeHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    comparisonSmoothApproximantsPhaseVolumeHaar
  rw [Measure.volume_eq_prod]
  infer_instance

private instance instCauchyComparisonSmoothApproximantsSpacetimeVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (ℝ × Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (ℝ × Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (ℝ × Phase d))
    (r := (-1 : ℝ)) (by norm_num)
  have hfun : (fun z : ℝ × Phase d => (-1 : ℝ) • z) = Neg.neg := by
    funext z
    simp
  rw [← hfun, hmap]
  simp

private theorem comparisonSmoothApproximantsConvolutionMemLp
    {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℝ × Phase d → ℝ) (hk : Integrable k)
    (f : ℝ × Phase d → F) (hf : MemLp f 2 volume) :
    MemLp (fun z => ∫ y, k (z-y) • f y ∂volume) 2 volume := by
  let c : Lp F 2 volume :=
    TauCeti.convolutionLp (F := F) (p := (2 : ℝ≥0∞)) (by norm_num) k volume
      (hf.toLp f)
  have hcmem : MemLp (fun z => c z) 2 volume := Lp.memLp c
  have hcae := TauCeti.convolutionLp_ae_eq_convolution
    (F := F) (p := (2 : ℝ≥0∞)) (by norm_num) hk hf
  have hrepr : (fun z => c z) =ᵐ[volume]
      (fun z => ∫ y, k (z-y) • f y ∂volume) := by
    filter_upwards [hcae] with z hz
    rw [hz, convolution_lsmul_swap]
  exact MemLp.ae_eq hrepr hcmem

private theorem comparisonSmoothApproximantsMulConvolutionMemLp
    {d : ℕ} (k : ℝ × Phase d → ℝ) (hk : Integrable k)
    (f : ℝ × Phase d → ℝ) (hf : MemLp f 2 volume) :
    MemLp (fun z => ∫ y, f y * k (z-y) ∂volume) 2 volume := by
  have hconv := comparisonSmoothApproximantsConvolutionMemLp k hk f hf
  have hEq : (fun z => ∫ y, k (z-y) • f y ∂volume) =ᵐ[volume]
      (fun z => ∫ y, f y * k (z-y) ∂volume) := by
    filter_upwards with z
    congr 1
    funext y
    simp [smul_eq_mul, mul_comm]
  exact MemLp.ae_eq hEq hconv

private theorem comparisonSmoothApproximantsDTimeZero {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    dT ψ z = 0 := by
  let f : ℝ → ℝ := fun t => ψ (t, z.2)
  have he : Continuous (fun t : ℝ => (t, z.2)) := by fun_prop
  have hs : z.1 ∉ tsupport f := by
    intro ht
    have hpre := tsupport_comp_subset_preimage
      (f := fun t : ℝ => (t, z.2)) ψ he ht
    exact hz (by simpa [f] using hpre)
  have hfd : fderiv ℝ f z.1 = 0 := fderiv_of_notMem_tsupport ℝ hs
  change deriv f z.1 = 0
  rw [← fderiv_apply_one_eq_deriv, hfd]
  simp

private theorem comparisonSmoothApproximantsGradQZero {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    gradQ ψ z = 0 := by
  let f : Pos d → ℝ := fun q => ψ (z.1, Phase.mk q z.2.p)
  have hq : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞ (fun q : Pos d => WithLp.toLp 2 (q, z.2.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have he : Continuous (fun q : Pos d => (z.1, Phase.mk q z.2.p)) :=
    (contDiff_const.prodMk hq).continuous
  have hs : z.2.q ∉ tsupport f := by
    intro hq'
    have hpre := tsupport_comp_subset_preimage
      (f := fun q : Pos d => (z.1, Phase.mk q z.2.p)) ψ he hq'
    have hself : Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hself] using hpre)
  have hfd : fderiv ℝ f z.2.q = 0 := fderiv_of_notMem_tsupport ℝ hs
  change gradient f z.2.q = 0
  simp [gradient, hfd]

private theorem comparisonSmoothApproximantsGradPZero {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) :
    gradP ψ z = 0 := by
  let f : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hp : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have he : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    (contDiff_const.prodMk hp).continuous
  have hs : z.2.p ∉ tsupport f := by
    intro hp'
    have hpre := tsupport_comp_subset_preimage
      (f := fun p : Pos d => (z.1, Phase.mk z.2.q p)) ψ he hp'
    have hself : Phase.mk z.2.q z.2.p = z.2 := by
      apply WithLp.ofLp_injective
      rfl
    exact hz (by simpa [f, hself] using hpre)
  have hfd : fderiv ℝ f z.2.p = 0 := fderiv_of_notMem_tsupport ℝ hs
  change gradient f z.2.p = 0
  simp [gradient, hfd]

private theorem comparisonSmoothApproximantsLapPZero {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (z : ℝ × Phase d) (hz : z ∉ tsupport ψ) : lapP ψ z = 0 := by
  let f : Phase d → ℝ := fun x => ψ (z.1, x)
  let ψ₀ : ℝ × Phase d → ℝ := fun y => f y.2
  have hf : ContDiff ℝ 2 f := (hψ.1.comp (by fun_prop)).of_le (by norm_num)
  have hs : z.2 ∉ tsupport f := by
    intro hx
    have he : Continuous (fun x : Phase d => (z.1, x)) := by fun_prop
    have hpre := tsupport_comp_subset_preimage (f := fun x : Phase d => (z.1, x)) ψ he hx
    exact hz (by simpa [f] using hpre)
  have hfd : iteratedFDeriv ℝ 2 f z.2 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    exact hs ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) 2) hx)
  have hlap : lapP ψ₀ (0,z.2) = 0 := by
    rw [lapP_eq_sum_iteratedFDeriv f hf, hfd]
    simp
  have heq : lapP ψ z = lapP ψ₀ (0,z.2) := rfl
  rw [heq]
  exact hlap

private theorem comparisonSmoothApproximantsAdjointZero {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ)
    (hψ : IsSmoothCompactTimePhaseTest ψ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport ψ) : spacetimeLebesgueAdjointFor .forward U γ ε ψ z = 0 := by
  rw [spacetimeLebesgueAdjointFor]
  rw [comparisonSmoothApproximantsGradQZero ψ z hz,
    comparisonSmoothApproximantsGradPZero ψ z hz,
    comparisonSmoothApproximantsLapPZero ψ hψ z hz]
  have hψz : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (Function.mem_support.mpr hne))
  simp [hψz]

private theorem comparisonSmoothApproximantsMomentumPartialZeroOutside {d : ℕ}
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport ψ) : spacetimeMomentumPartial ψ i z = 0 := by
  let slice : Pos d → ℝ := fun p => ψ (z.1, Phase.mk z.2.q p)
  have hpair : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
    contDiff_const.prodMk contDiff_id
  have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    continuous_const.prodMk hphase.continuous
  have hslice : z.2.p ∉ tsupport slice := by
    intro hp
    have hpull := tsupport_comp_subset_preimage ψ hmap hp
    have hmk : Phase.mk z.2.q z.2.p = z.2 := by
      apply (WithLp.equiv 2 (Pos d × Pos d)).injective
      apply Prod.ext <;> simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply]
    exact hz (by simpa [slice, hmk] using hpull)
  change fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) = 0
  rw [fderiv_of_notMem_tsupport ℝ hslice]
  simp

private theorem comparisonSmoothApproximantsEssentialBound
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : MemLp f ⊤ μ) :
    ∀ᵐ x ∂μ, |f x| ≤ (eLpNorm f ⊤ μ).toReal := by
  have htop : eLpNorm f ⊤ μ = eLpNormEssSup f μ :=
    eLpNorm_exponent_top hf.aestronglyMeasurable
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := μ)] with x hx
  have hx' := ENNReal.toReal_mono (ne_of_lt (by rw [← htop]; exact hf.eLpNorm_lt_top)) hx
  rw [← htop] at hx'
  simpa using hx'

private theorem comparisonSmoothApproximantsPhaseMollifierMass {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, phaseMollifier φ δ x ∂volume = 1 := by
  let a : ℝ := δ.1⁻¹
  have ha : 0 < a := by simp [a, δ.2]
  have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
        (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
      _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
      _ = 2 * d := by simp [Pos, two_mul]
  calc
    ∫ x, phaseMollifier φ δ x ∂volume =
        ∫ x, a ^ (2 * d) * φ (a • x) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      simp [phaseMollifier, a]
    _ = a ^ (2 * d) * ∫ x, φ (a • x) ∂volume := by rw [integral_const_mul]
    _ = a ^ (2 * d) *
        (|(a ^ Module.finrank ℝ (Phase d))⁻¹| * ∫ x, φ x ∂volume) := by
      congr 1
      exact Measure.integral_comp_smul volume (fun x : Phase d => φ x) a
    _ = 1 := by
      rw [hfinrank, abs_of_pos (inv_pos.mpr (pow_pos ha _)), hφ.2.2.2.2]
      field_simp

private theorem comparisonSmoothApproximantsProductSupport {d : ℕ}
    {f : ℝ → ℝ} {g : Phase d → ℝ} {r : ℝ}
    (hf : tsupport f ⊆ Metric.closedBall 0 r)
    (hg : tsupport g ⊆ Metric.closedBall 0 r) :
    tsupport (fun z : ℝ × Phase d => f z.1 * g z.2) ⊆
      Metric.closedBall 0 r := by
  have hs : Function.support (fun z : ℝ × Phase d => f z.1 * g z.2) ⊆
      Metric.closedBall 0 r := by
    intro z hz
    have hfn : f z.1 ≠ 0 := by
      intro hzero
      exact hz (by simp [hzero])
    have hgn : g z.2 ≠ 0 := by
      intro hzero
      exact hz (by simp [hzero])
    have hfz := hf (subset_tsupport f (Function.mem_support.mpr hfn))
    have hgz := hg (subset_tsupport g (Function.mem_support.mpr hgn))
    apply Metric.mem_closedBall.mpr
    rw [dist_eq_norm, Prod.norm_def]
    apply max_le_iff.mpr
    constructor
    · simpa [dist_eq_norm] using Metric.mem_closedBall.mp hfz
    · simpa [dist_eq_norm] using Metric.mem_closedBall.mp hgz
  change closure (Function.support (fun z : ℝ × Phase d => f z.1 * g z.2)) ⊆ _
  exact closure_minimal hs (isCompact_closedBall (0 : ℝ × Phase d) r).isClosed

private theorem comparisonSmoothApproximantsPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    IsPhaseTest (phaseMollifier φ δ) ∧
      tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  have hcontDiff : ContDiff ℝ ∞ (phaseMollifier φ δ) := by
    change ContDiff ℝ ∞ (fun y : Phase d => c * φ (a • y))
    exact contDiff_const.mul (hφ.1.1.comp (by fun_prop))
  have hsupport : tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
    change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
    have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
    have hpre : tsupport (fun y : Phase d => φ (a • y)) ⊆
        (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
      tsupport_comp_subset_preimage φ hcomp
    intro x hx
    have hx' : a • x ∈ tsupport φ := hpre
      (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
    have hnorm : ‖a • x‖ ≤ 1 := by
      have hball := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
      simpa only [dist_zero_right] using hball
    have ha : 0 < a := by simp [a, δ.2]
    have hnorm' : a * ‖x‖ ≤ 1 := by
      simpa [norm_smul, abs_of_pos ha] using hnorm
    have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
      simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
    have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
    have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)
  refine ⟨?_, hsupport⟩
  refine ⟨hcontDiff, ?_⟩
  change IsCompact (tsupport (phaseMollifier φ δ))
  exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
    (isClosed_tsupport _) hsupport

private theorem comparisonSmoothApproximantsCommutatorContinuous {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    Continuous (commutatorKernel .forward γ φ δ) := by
  let ρ := phaseMollifier φ δ
  have hρ := comparisonSmoothApproximantsPhaseTest φ hφ δ
  have hgrad : Continuous (gradient ρ) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘
      fderiv ℝ ρ)
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (hρ.1.1.continuous_fderiv (by simp))
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hdrift : Continuous (linearDriftDerivative (d := d) .forward γ) := by
    change Continuous (fun x : Phase d => Phase.mk x.p (-γ • x.p))
    exact hmk.comp (hp.prodMk ((continuous_const : Continuous fun _ : Phase d => -γ).smul hp))
  change Continuous (fun x =>
    inner ℝ (linearDriftDerivative (d := d) .forward γ x) (gradient ρ x) -
      γ * (d : ℝ) * ρ x)
  exact (hdrift.inner hgrad).sub (continuous_const.mul hρ.1.1.continuous)

set_option linter.style.haveILetI false in
/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): compactly supported
smooth approximants with a common bound, local L² operator residual, and local L² convergence for
the function and residual. -/
theorem comparisonSmoothApproximants {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (w r : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d)
    (hw : EssentiallyBoundedOn volume D w)
    (hr : EssentiallyBoundedOn volume D r)
    (hG : HasWeakMomentumGradientSpacetimeOn D w G)
    (hweak : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) →
      OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ ≤
        ∫ z in D, (r z - inner ℝ (gradient U z.2.q) (G z)) * ψ z)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ (v s : ℕ → ℝ × Phase d → ℝ) (M : ℝ),
      0 ≤ M ∧
        (∀ n, ContDiff ℝ ∞ (v n) ∧ (∀ z ∈ K, |v n z| ≤ M) ∧
          MemLp (s n) 2 (volume.restrict K) ∧
          ∀ᵐ z ∂volume.restrict K,
            dT (v n) z - generator U γ ε (v n) z ≤ s n z) ∧
        Tendsto (fun n => eLpNorm (fun z => v n z - w z) 2 (volume.restrict K))
          atTop (𝓝 0) ∧
        Tendsto (fun n => eLpNorm (fun z => s n z - r z) 2 (volume.restrict K))
          atTop (𝓝 0) := by
  rcases hG with ⟨hD, hGmeas, hWloc, hGloc, hGweak⟩
  obtain ⟨ρD, hρD, hρDsub⟩ := hK.exists_cthickening_subset_open hD hKD
  let L : Set (ℝ × Phase d) := Metric.cthickening ρD K
  have hLcompact : IsCompact L := hK.cthickening
  have hLD : L ⊆ D := by simpa [L] using hρDsub
  have hKinterior : K ⊆ interior L := by
    intro z hz
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨z, hz, by simpa using hρD⟩
  obtain ⟨a, ha, haL⟩ := hK.exists_cthickening_subset_open isOpen_interior hKinterior
  let D₀ : Set (ℝ × Phase d) := interior L
  have hD₀ : IsOpen D₀ := isOpen_interior
  have hD₀L : D₀ ⊆ L := interior_subset
  have hD₀D : D₀ ⊆ D := hD₀L.trans hLD
  obtain ⟨φ, θ, δ, hφ, hδsmall, hδlim, hθ⟩ :=
    comparisonProductKernels (d := d) a ha
  let k : ℕ → ℝ × Phase d → ℝ := fun n z =>
    θ n z.1 * phaseMollifier φ (δ n) z.2
  let ell : ℕ → ℝ × Phase d → ℝ := fun n z =>
    θ n z.1 * commutatorKernel .forward γ φ (δ n) z.2
  have hphase (n : ℕ) :
      IsPhaseTest (phaseMollifier φ (δ n)) ∧
        tsupport (phaseMollifier φ (δ n)) ⊆ Metric.closedBall 0 (δ n).1 :=
    comparisonSmoothApproximantsPhaseTest φ hφ (δ n)
  have hkSupport (n : ℕ) : tsupport (k n) ⊆ Metric.closedBall 0 (δ n).1 := by
    exact comparisonSmoothApproximantsProductSupport
      (hθ n).2.2.2.1 (hphase n).2
  have hkTest (n : ℕ) : IsSmoothCompactTimePhaseTest (k n) := by
    refine ⟨?_, ?_⟩
    · have ht : ContDiff ℝ ∞ (fun z : ℝ × Phase d => θ n z.1) :=
        (hθ n).1.comp (contDiff_fst)
      have hx : ContDiff ℝ ∞
          (fun z : ℝ × Phase d => phaseMollifier φ (δ n) z.2) :=
        (hphase n).1.1.comp contDiff_snd
      exact ht.mul hx
    · change IsCompact (tsupport (k n))
      apply (isCompact_closedBall (0 : ℝ × Phase d) (δ n).1).of_isClosed_subset
        (isClosed_tsupport _)
      exact hkSupport n
  have hkernelNonneg (n : ℕ) (z : ℝ × Phase d) : 0 ≤ k n z := by
    dsimp [k]
    exact mul_nonneg ((hθ n).2.2.1 z.1) (by
      unfold phaseMollifier
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (δ n).2.le) _)
        (hφ.2.1 _))
  have hkernelMass (n : ℕ) : ∫ z, k n z ∂volume = 1 := by
    rw [Measure.volume_eq_prod]
    calc
      ∫ z : ℝ × Phase d, θ n z.1 * phaseMollifier φ (δ n) z.2
          ∂(volume.prod volume) =
        (∫ t, θ n t ∂volume) * ∫ x, phaseMollifier φ (δ n) x ∂volume :=
          integral_prod_mul _ _
      _ = 1 := by
        rw [(hθ n).2.2.2.2,
          comparisonSmoothApproximantsPhaseMollifierMass φ hφ (δ n)]
        norm_num
  have hkInt (n : ℕ) : Integrable (k n) volume :=
    (hkTest n).1.continuous.integrable_of_hasCompactSupport (hkTest n).2
  have hellCont (n : ℕ) : Continuous (ell n) := by
    have ht : Continuous (fun z : ℝ × Phase d => θ n z.1) :=
      (hθ n).1.continuous.comp continuous_fst
    have hx : Continuous (fun z : ℝ × Phase d =>
        commutatorKernel .forward γ φ (δ n) z.2) :=
      (comparisonSmoothApproximantsCommutatorContinuous γ φ hφ (δ n)).comp continuous_snd
    change Continuous (fun z : ℝ × Phase d => θ n z.1 *
      commutatorKernel .forward γ φ (δ n) z.2)
    exact ht.mul hx
  have hellTest (n : ℕ) : HasCompactSupport (ell n) := by
    change IsCompact (tsupport (ell n))
    apply (isCompact_closedBall (0 : ℝ × Phase d) (δ n).1).of_isClosed_subset
      (isClosed_tsupport _)
    exact comparisonSmoothApproximantsProductSupport (hθ n).2.2.2.1
      (commutatorKernel_support .forward γ φ hφ (δ n))
  have hellInt (n : ℕ) : Integrable (ell n) volume :=
    (hellCont n).integrable_of_hasCompactSupport (hellTest n)
  let w₀ : ℝ × Phase d → ℝ := L.indicator w
  let G₀ : ℝ × Phase d → Pos d := L.indicator G
  let f : ℝ × Phase d → ℝ := fun z => r z - inner ℝ (gradient U z.2.q) (G z)
  let f₀ : ℝ × Phase d → ℝ := L.indicator f
  haveI instCauchyComparisonSmoothApproximantsFiniteL :
      IsFiniteMeasure (volume.restrict L) :=
    ⟨by simpa using hLcompact.measure_lt_top⟩
  have hwL2 : MemLp w 2 (volume.restrict L) := hWloc L hLcompact hLD
  have hGL2 : MemLp G 2 (volume.restrict L) := hGloc L hLcompact hLD
  have hw₀L2 : MemLp w₀ 2 volume := by
    simpa [w₀] using
      (memLp_indicator_iff_restrict hLcompact.measurableSet.nullMeasurableSet).2 hwL2
  have hG₀L2 : MemLp G₀ 2 volume := by
    simpa [G₀] using
      (memLp_indicator_iff_restrict hLcompact.measurableSet.nullMeasurableSet).2 hGL2
  have hw₀Top : MemLp w₀ ⊤ volume := by
    have hwLTop : MemLp w ⊤ (volume.restrict L) :=
      hw.mono_measure (Measure.restrict_mono_set volume hLD)
    simpa [w₀] using
      (memLp_indicator_iff_restrict hLcompact.measurableSet.nullMeasurableSet).2 hwLTop
  have hw₀Int : Integrable w₀ volume := by
    rw [integrable_indicator_iff hLcompact.measurableSet]
    exact hwL2.integrable (by norm_num)
  have hG₀Int : Integrable G₀ volume := by
    rw [integrable_indicator_iff hLcompact.measurableSet]
    exact hGL2.integrable (by norm_num)
  let M : ℝ := (eLpNorm w₀ ⊤ volume).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hw₀Bound : ∀ᵐ z ∂volume, |w₀ z| ≤ M :=
    comparisonSmoothApproximantsEssentialBound w₀ hw₀Top
  have hqcont : Continuous (fun z : ℝ × Phase d => z.2.q) := by
    change Continuous (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).1)
    exact (WithLp.fstL 2 ℝ (Pos d) (Pos d)).continuous.comp continuous_snd
  let Kq : Set (Pos d) := (fun z : ℝ × Phase d => z.2.q) '' L
  have hKq : IsCompact Kq := hLcompact.image hqcont
  obtain ⟨hgradMeas, Cgrad, hCgrad, hgradBound⟩ :=
    forceEnergyGradientOnCompact U Set.univ isOpen_univ
      ((locallyLipschitzOn_univ).2 hLip) Kq hKq (subset_univ Kq)
  let F : ℝ × Phase d → Pos d := L.indicator (fun z => gradient U z.2.q)
  have hFmeas : Measurable F := by
    exact hgradMeas.comp hqcont.measurable |>.indicator hLcompact.measurableSet
  have hFbound (z : ℝ × Phase d) : ‖F z‖ ≤ Cgrad := by
    by_cases hz : z ∈ L
    · simp only [F, Set.indicator_of_mem hz]
      apply hgradBound (z.2.q)
      exact Set.mem_image_of_mem _ hz
    · simp [F, hz, hCgrad]
  have hFTop : MemLp F ⊤ volume :=
    memLp_top_of_bound hFmeas.aestronglyMeasurable Cgrad
      (ae_of_all _ hFbound)
  have hFOnL : AEStronglyMeasurable F (volume.restrict L) :=
    hFTop.aestronglyMeasurable.restrict
  have hinnerSM : AEStronglyMeasurable (fun z => inner ℝ (F z) (G z))
      (volume.restrict L) :=
    AEStronglyMeasurable.inner hFOnL hGL2.aestronglyMeasurable
  have hinnerBound : ∀ᵐ z ∂(volume.restrict L),
      ‖inner ℝ (F z) (G z)‖ ≤ Cgrad * ‖G z‖ := by
    filter_upwards [ae_restrict_of_forall_mem hLcompact.measurableSet
      (fun z _ => hFbound z)] with z hz
    calc
      ‖inner ℝ (F z) (G z)‖ ≤ ‖F z‖ * ‖G z‖ := norm_inner_le_norm _ _
      _ ≤ Cgrad * ‖G z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hinnerL2 : MemLp (fun z => inner ℝ (F z) (G z)) 2 (volume.restrict L) :=
    hGL2.of_le_mul hinnerSM hinnerBound
  have hinnerEq : (fun z => inner ℝ (F z) (G z)) =ᵐ[volume.restrict L]
      (fun z => inner ℝ (gradient U z.2.q) (G z)) := by
    filter_upwards [ae_restrict_mem hLcompact.measurableSet] with z hz
    simp [F, hz]
  have hinnerRawL2 : MemLp (fun z => inner ℝ (gradient U z.2.q) (G z))
      2 (volume.restrict L) := hinnerL2.ae_eq hinnerEq
  have hrLTop : MemLp r ⊤ (volume.restrict L) :=
    hr.mono_measure (Measure.restrict_mono_set volume hLD)
  let Mr : ℝ := (eLpNorm r ⊤ (volume.restrict L)).toReal
  have hrBound : ∀ᵐ z ∂(volume.restrict L), |r z| ≤ Mr :=
    comparisonSmoothApproximantsEssentialBound r hrLTop
  have hrL2 : MemLp r 2 (volume.restrict L) := by
    apply MemLp.of_bound hrLTop.aestronglyMeasurable Mr
    filter_upwards [hrBound] with z hz
    simpa [Real.norm_eq_abs, Mr] using hz
  have hfL2 : MemLp f 2 (volume.restrict L) := by
    dsimp [f]
    exact hrL2.sub hinnerRawL2
  have hf₀L2 : MemLp f₀ 2 volume := by
    simpa [f₀] using
      (memLp_indicator_iff_restrict hLcompact.measurableSet.nullMeasurableSet).2 hfL2
  have hf₀Int : Integrable f₀ volume := by
    rw [integrable_indicator_iff hLcompact.measurableSet]
    exact hfL2.integrable (by norm_num)
  have hweak₀ : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D₀ → (∀ z, 0 ≤ ψ z) →
      OrdinaryParabolicTestPairing .forward D₀ (fun _ => 0) γ ε w₀ ψ ≤
        ∫ z in D₀, f₀ z * ψ z := by
    intro ψ hψ hψD hψ0
    have hψD' : tsupport ψ ⊆ D := hψD.trans hD₀D
    have hbase := hweak ψ hψ hψD' hψ0
    have hpair : OrdinaryParabolicTestPairing .forward D₀ (fun _ => 0) γ ε w₀ ψ =
        OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ := by
      unfold OrdinaryParabolicTestPairing
      rw [setIntegral_congr_fun hD₀.measurableSet]
      · rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hD₀D]
        · intro z hz
          have hzsupport : z ∉ tsupport ψ := fun hs => hz.2 (hψD hs)
          simp [comparisonSmoothApproximantsDTimeZero ψ z hzsupport,
            comparisonSmoothApproximantsAdjointZero (fun _ : Pos d => 0) γ ε ψ hψ z hzsupport]
      · intro z hz
        simp [w₀, hD₀L hz]
    have hright : (∫ z in D, f z * ψ z) = ∫ z in D₀, f₀ z * ψ z := by
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hD₀D]
      · apply setIntegral_congr_fun hD₀.measurableSet
        intro z hz
        simp [f₀, hD₀L hz]
      · intro z hz
        have hzψ : ψ z = 0 := by
          by_contra hne
          exact hz.2 (hψD (subset_tsupport ψ (Function.mem_support.mpr hne)))
        simp [hzψ]
    calc
      OrdinaryParabolicTestPairing .forward D₀ (fun _ => 0) γ ε w₀ ψ =
          OrdinaryParabolicTestPairing .forward D (fun _ => 0) γ ε w ψ := hpair
      _ ≤ ∫ z in D, f z * ψ z := hbase
      _ = ∫ z in D₀, f₀ z * ψ z := hright
  let v : ℕ → ℝ × Phase d → ℝ := fun n z => ∫ y, w₀ y * k n (z-y) ∂volume
  let convF : ℕ → ℝ × Phase d → ℝ := fun n z => ∫ y, f₀ y * k n (z-y) ∂volume
  let convG : ℕ → ℝ × Phase d → Pos d := fun n z => ∫ y, k n (z-y) • G₀ y ∂volume
  let comm : ℕ → ℝ × Phase d → ℝ := fun n z => ∫ y, w₀ y * ell n (z-y) ∂volume
  let s : ℕ → ℝ × Phase d → ℝ := fun n z =>
    convF n z - comm n z + inner ℝ (gradient U z.2.q) (convG n z)
  have hshiftSupport (n : ℕ) (z : ℝ × Phase d) (hz : z ∈ K) :
      tsupport (fun y => k n (z-y)) ⊆ D₀ := by
    intro y hy
    have hmap : Continuous (fun y : ℝ × Phase d => z-y) := by fun_prop
    have harg : z-y ∈ tsupport (k n) :=
      tsupport_comp_subset_preimage (f := fun y : ℝ × Phase d => z-y) (k n) hmap hy
    have hball := Metric.mem_closedBall.mp (hkSupport n harg)
    have hnorm : ‖y-z‖ ≤ (δ n).1 := by
      have hzNorm : ‖z-y‖ ≤ (δ n).1 := by
        simpa [dist_eq_norm] using hball
      simpa [norm_sub_rev] using hzNorm
    have hdist : dist y z < a := by
      rw [dist_eq_norm]
      exact lt_of_le_of_lt hnorm (hδsmall n)
    have hyThick : y ∈ Metric.cthickening a K := by
      rw [Metric.mem_cthickening_iff]
      exact le_trans (Metric.infEDist_le_edist_of_mem hz)
        (by rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hdist.le)
    exact haL hyThick
  have hw₀Test : Integrable w₀ := hw₀Int
  have hvSmooth (n : ℕ) : ContDiff ℝ ∞ (v n) := by
    have hconv := comparisonConvolutionDerivatives w₀ (k n) hw₀Test (hkTest n)
    simpa [v] using hconv.1
  have hkernelMassShift (n : ℕ) (z : ℝ × Phase d) :
      ∫ y, k n (z-y) ∂volume = 1 := by
    calc
      ∫ y, k n (z-y) ∂volume = ∫ y, k n y ∂volume := by
        exact integral_sub_left_eq_self (k n) volume z
      _ = 1 := hkernelMass n
  have hGweak₀ : HasWeakMomentumGradientSpacetimeOn D₀ w G := by
    refine ⟨hD₀, ?_, ?_, ?_, ?_⟩
    · exact hGmeas.mono_measure (Measure.restrict_mono_set volume hD₀D)
    · intro C hC hCD₀
      exact hWloc C hC (hCD₀.trans hD₀D)
    · intro C hC hCD₀
      exact hGloc C hC (hCD₀.trans hD₀D)
    · intro ψ hψ hψD i
      have hψD' : tsupport ψ ⊆ D := hψD.trans hD₀D
      have hleftEq :
          ∫ z in D₀, w z * spacetimeMomentumPartial ψ i z ∂volume =
            ∫ z in D, w z * spacetimeMomentumPartial ψ i z ∂volume := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hD₀D]
        intro z hz
        have hzψ : z ∉ tsupport ψ := fun hs => hz.2 (hψD hs)
        simp [comparisonSmoothApproximantsMomentumPartialZeroOutside ψ z i hzψ]
      have hrightEq :
          ∫ z in D₀, G z i * ψ z ∂volume = ∫ z in D, G z i * ψ z ∂volume := by
        rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hD₀D]
        intro z hz
        have hzψ : z ∉ tsupport ψ := fun hs => hz.2 (hψD hs)
        have hz0 : ψ z = 0 := by
          by_contra hn
          exact hzψ (subset_tsupport ψ (Function.mem_support.mpr hn))
        simp [hz0]
      rw [hleftEq, hrightEq]
      exact hGweak ψ hψ hψD' i
  have hvPointwiseBound (n : ℕ) (z : ℝ × Phase d) : |v n z| ≤ M := by
    let kz : ℝ × Phase d → ℝ := fun y => k n (z-y)
    have hkzCont : Continuous kz := by
      change Continuous (fun y => k n (z-y))
      exact (hkTest n).1.continuous.comp (continuous_const.sub continuous_id)
    have hkzSupport : HasCompactSupport kz := by
      change HasCompactSupport (fun y => k n (z-y))
      exact (hkTest n).2.comp_homeomorph (Homeomorph.subLeft z)
    have hkzInt : Integrable kz volume :=
      hkzCont.integrable_of_hasCompactSupport hkzSupport
    obtain ⟨Ck, hCk⟩ := hkzCont.bounded_above_of_compact_support hkzSupport
    have hprodInt : Integrable (fun y => w₀ y * kz y) volume :=
      hw₀Int.mul_bdd hkzCont.aestronglyMeasurable
        (ae_of_all _ fun y => hCk y)
    have hnormInt : Integrable (fun y => ‖w₀ y * kz y‖) volume :=
      hprodInt.norm
    have hupperInt : Integrable (fun y => M * kz y) volume := hkzInt.const_mul M
    have hpoint : ∀ᵐ y ∂volume, ‖w₀ y * kz y‖ ≤ M * kz y := by
      filter_upwards [hw₀Bound] with y hy
      have hkyn : 0 ≤ kz y := by
        exact hkernelNonneg n (z-y)
      calc
        ‖w₀ y * kz y‖ = |w₀ y| * kz y := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hkyn]
        _ ≤ M * kz y := mul_le_mul_of_nonneg_right hy hkyn
    have hmajor : ∫ y, ‖w₀ y * kz y‖ ∂volume ≤ ∫ y, M * kz y ∂volume :=
      integral_mono_ae hnormInt hupperInt hpoint
    calc
      |v n z| = ‖∫ y, w₀ y * kz y ∂volume‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ y, ‖w₀ y * kz y‖ ∂volume := norm_integral_le_integral_norm _
      _ ≤ ∫ y, M * kz y ∂volume := hmajor
      _ = M := by rw [integral_const_mul, hkernelMassShift n z]; simp
  have hconvF2 (n : ℕ) : MemLp (convF n) 2 volume :=
    comparisonSmoothApproximantsMulConvolutionMemLp (k n) (hkInt n) f₀ hf₀L2
  have hconvG2 (n : ℕ) : MemLp (convG n) 2 volume := by
    exact comparisonSmoothApproximantsConvolutionMemLp (F := Pos d) (k n)
      (hkInt n) G₀ hG₀L2
  have hcomm2 (n : ℕ) : MemLp (comm n) 2 volume :=
    comparisonSmoothApproximantsMulConvolutionMemLp (ell n) (hellInt n) w₀ hw₀L2
  have hconvF2K (n : ℕ) : MemLp (convF n) 2 (volume.restrict K) :=
    hconvF2 n |>.mono_measure Measure.restrict_le_self
  have hconvG2K (n : ℕ) : MemLp (convG n) 2 (volume.restrict K) :=
    hconvG2 n |>.mono_measure Measure.restrict_le_self
  have hcomm2K (n : ℕ) : MemLp (comm n) 2 (volume.restrict K) :=
    hcomm2 n |>.mono_measure Measure.restrict_le_self
  have hinnerConvSM (n : ℕ) : AEStronglyMeasurable
      (fun z => inner ℝ (gradient U z.2.q) (convG n z)) (volume.restrict K) := by
    exact (hgradMeas.comp hqcont.measurable).aestronglyMeasurable.restrict.inner
      (hconvG2K n).aestronglyMeasurable
  have hinnerConvBound (n : ℕ) : ∀ᵐ z ∂(volume.restrict K),
      ‖inner ℝ (gradient U z.2.q) (convG n z)‖ ≤ Cgrad * ‖convG n z‖ := by
    have hgradBoundK (z : ℝ × Phase d) (hz : z ∈ K) :
        ‖gradient U z.2.q‖ ≤ Cgrad := by
      apply hgradBound
      exact Set.mem_image_of_mem _ (interior_subset (hKinterior hz))
    filter_upwards [ae_restrict_of_forall_mem hK.measurableSet hgradBoundK] with z hz
    calc
      ‖inner ℝ (gradient U z.2.q) (convG n z)‖ ≤
          ‖gradient U z.2.q‖ * ‖convG n z‖ := norm_inner_le_norm _ _
      _ ≤ Cgrad * ‖convG n z‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hinnerConv2K (n : ℕ) : MemLp
      (fun z => inner ℝ (gradient U z.2.q) (convG n z)) 2 (volume.restrict K) :=
    (hconvG2K n).of_le_mul (hinnerConvSM n) (hinnerConvBound n)
  have hs2K (n : ℕ) : MemLp (s n) 2 (volume.restrict K) := by
    have hsum := (hconvF2K n).sub (hcomm2K n)
    have hadd := hsum.add (hinnerConv2K n)
    change MemLp (fun z => convF n z - comm n z +
      inner ℝ (gradient U z.2.q) (convG n z)) 2 (volume.restrict K)
    exact hadd
  have hgradConv (n : ℕ) (z : ℝ × Phase d) (hz : z ∈ K) :
      gradP (v n) z = convG n z := by
    have h := comparisonMollifiedMomentum D₀ w G hGweak₀ w₀ (k n) G₀
      hw₀Int hG₀Int
      (fun z hz => by simp [w₀, hD₀L hz])
      (fun z hz => by simp [G₀, hD₀L hz])
      (hkTest n) z (hshiftSupport n z hz)
    simpa [v, convG] using h
  have hlinear (n : ℕ) (z : ℝ × Phase d) (hz : z ∈ K) :
      dT (v n) z - generator (fun _ : Pos d => 0) γ ε (v n) z ≤
        convF n z - comm n z := by
    have h := comparisonMollifiedLinearTest γ ε hγ hε D₀ hD₀ φ hφ
      (δ n) (θ n) (hθ n).1 (hθ n).2.1 (hθ n).2.2.1
      w₀ f₀ hw₀Int hf₀Int hweak₀ z (hshiftSupport n z hz)
    have h' : dT (v n) z ≤ convF n z - comm n z +
        generator (fun _ : Pos d => 0) γ ε (v n) z := by
      simpa [v, k, convF, comm, ell, mul_assoc] using h
    linarith
  have hoperatorIneq (n : ℕ) (z : ℝ × Phase d) (hz : z ∈ K) :
      dT (v n) z - generator U γ ε (v n) z ≤ s n z := by
    have hgen : dT (v n) z - generator U γ ε (v n) z =
        (dT (v n) z - generator (fun _ : Pos d => 0) γ ε (v n) z) +
          inner ℝ (gradient U z.2.q) (gradP (v n) z) := by
      simp [generator, inner_add_left]
      ring
    rw [hgen, hgradConv n z hz]
    unfold s
    linarith [hlinear n z hz]
  have hkernelConv := comparisonKernelConvergence γ hγ φ hφ θ δ hδlim hθ
  have hconvWRaw := hkernelConv.1 (f := w₀) hw₀L2
  have hconvFRaw := hkernelConv.1 (f := f₀) hf₀L2
  have hconvGRaw := hkernelConv.1 (f := G₀) hG₀L2
  have hcommRaw := hkernelConv.2 w₀ hw₀L2
  have hWconvEq (n : ℕ) (z : ℝ × Phase d) :
      (∫ y, k n (z-y) • w₀ y ∂volume) = v n z := by
    apply integral_congr_ae
    filter_upwards with y
    simp [smul_eq_mul, mul_comm]
  have hFconvEq (n : ℕ) (z : ℝ × Phase d) :
      (∫ y, k n (z-y) • f₀ y ∂volume) = convF n z := by
    apply integral_congr_ae
    filter_upwards with y
    simp [smul_eq_mul, mul_comm]
  have hconvW : Tendsto
      (fun n => eLpNorm (fun z => v n z - w₀ z) 2 volume) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' ?_ hconvWRaw
    filter_upwards with n
    exact eLpNorm_congr_ae (ae_of_all _ fun z => by
      change (∫ y, k n (z-y) • w₀ y ∂volume) - w₀ z = v n z - w₀ z
      rw [hWconvEq n z])
  have hconvF : Tendsto
      (fun n => eLpNorm (fun z => convF n z - f₀ z) 2 volume) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' ?_ hconvFRaw
    filter_upwards with n
    exact eLpNorm_congr_ae (ae_of_all _ fun z => by
      change (∫ y, k n (z-y) • f₀ y ∂volume) - f₀ z = convF n z - f₀ z
      rw [hFconvEq n z])
  have hconvG : Tendsto
      (fun n => eLpNorm (fun z => convG n z - G₀ z) 2 volume) atTop (𝓝 0) := by
    simpa [convG, k] using hconvGRaw
  have hcomm : Tendsto (fun n => eLpNorm (comm n) 2 volume) atTop (𝓝 0) := by
    simpa [comm, ell] using hcommRaw
  have hrestrictConvR (g : ℕ → ℝ × Phase d → ℝ)
      (h : Tendsto (fun n => eLpNorm (g n) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (g n) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h ?_ ?_
    · filter_upwards with n
      exact bot_le
    · filter_upwards with n
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hrestrictConvPos (g : ℕ → ℝ × Phase d → Pos d)
      (h : Tendsto (fun n => eLpNorm (g n) 2 volume) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (g n) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h ?_ ?_
    · filter_upwards with n
      exact bot_le
    · filter_upwards with n
      exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have hvconvK : Tendsto
      (fun n => eLpNorm (fun z => v n z - w₀ z) 2 (volume.restrict K)) atTop (𝓝 0) :=
    hrestrictConvR (fun n z => v n z - w₀ z) hconvW
  have hFconvK : Tendsto
      (fun n => eLpNorm (fun z => convF n z - f₀ z) 2 (volume.restrict K)) atTop (𝓝 0) :=
    hrestrictConvR (fun n z => convF n z - f₀ z) hconvF
  have hGconvK : Tendsto
      (fun n => eLpNorm (fun z => convG n z - G₀ z) 2 (volume.restrict K)) atTop (𝓝 0) :=
    hrestrictConvPos (fun n z => convG n z - G₀ z) hconvG
  have hcommK : Tendsto (fun n => eLpNorm (comm n) 2 (volume.restrict K)) atTop (𝓝 0) :=
    hrestrictConvR comm hcomm
  have hKsubsetL : K ⊆ L := hKinterior.trans interior_subset
  have hvwEq (n : ℕ) : (fun z => v n z - w₀ z) =ᵐ[volume.restrict K]
      (fun z => v n z - w z) := by
    filter_upwards [ae_restrict_of_forall_mem hK.measurableSet
      (fun z hz => hKsubsetL hz)] with z hz
    simp [w₀, hz]
  have hvconvTarget : Tendsto
      (fun n => eLpNorm (fun z => v n z - w z) 2 (volume.restrict K)) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' ?_ hvconvK
    filter_upwards with n
    exact eLpNorm_congr_ae (hvwEq n)
  have hG₀2K : MemLp G₀ 2 (volume.restrict K) :=
    hG₀L2.mono_measure Measure.restrict_le_self
  have hgradErrSM (n : ℕ) : AEStronglyMeasurable
      (fun z => inner ℝ (gradient U z.2.q) (convG n z - G₀ z))
      (volume.restrict K) := by
    exact (hgradMeas.comp hqcont.measurable).aestronglyMeasurable.restrict.inner
      ((hconvG2K n).sub hG₀2K).aestronglyMeasurable
  have hgradErrBound (n : ℕ) : ∀ᵐ z ∂(volume.restrict K),
      ‖inner ℝ (gradient U z.2.q) (convG n z - G₀ z)‖ ≤
        Cgrad * ‖convG n z - G₀ z‖ := by
    have hgradBoundK (z : ℝ × Phase d) (hz : z ∈ K) :
        ‖gradient U z.2.q‖ ≤ Cgrad := by
      apply hgradBound
      exact Set.mem_image_of_mem _ (interior_subset (hKinterior hz))
    filter_upwards [ae_restrict_of_forall_mem hK.measurableSet hgradBoundK] with z hz
    calc
      ‖inner ℝ (gradient U z.2.q) (convG n z - G₀ z)‖ ≤
          ‖gradient U z.2.q‖ * ‖convG n z - G₀ z‖ := norm_inner_le_norm _ _
      _ ≤ Cgrad * ‖convG n z - G₀ z‖ :=
        mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  have hgradErrNormLe (n : ℕ) :
      eLpNorm (fun z => inner ℝ (gradient U z.2.q) (convG n z - G₀ z))
          2 (volume.restrict K) ≤
        ENNReal.ofReal Cgrad *
          eLpNorm (fun z => convG n z - G₀ z) 2 (volume.restrict K) :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hgradErrSM n) (hgradErrBound n) 2
  have hgradErrMajor : Tendsto
      (fun n => ENNReal.ofReal Cgrad *
        eLpNorm (fun z => convG n z - G₀ z) 2 (volume.restrict K)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hGconvK (Or.inr ENNReal.ofReal_ne_top)
  have hgradErrLimit : Tendsto
      (fun n => eLpNorm
        (fun z => inner ℝ (gradient U z.2.q) (convG n z - G₀ z))
        2 (volume.restrict K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hgradErrMajor ?_ ?_
    · filter_upwards with n
      exact bot_le
    · filter_upwards with n
      exact hgradErrNormLe n
  have hresPoint (n : ℕ) (z : ℝ × Phase d) (hz : z ∈ K) :
      s n z - r z =
        (convF n z - f₀ z) - comm n z +
          inner ℝ (gradient U z.2.q) (convG n z - G₀ z) := by
    have hzL : z ∈ L := hKsubsetL hz
    have hf₀z : f₀ z = r z - inner ℝ (gradient U z.2.q) (G z) := by
      simp [f₀, f, hzL]
    have hG₀z : G₀ z = G z := by simp [G₀, hzL]
    rw [hf₀z, hG₀z]
    simp [s, inner_sub_right]
    ring
  have hresEq (n : ℕ) : (fun z => s n z - r z) =ᵐ[volume.restrict K]
      (fun z => (convF n z - f₀ z) - comm n z +
        inner ℝ (gradient U z.2.q) (convG n z - G₀ z)) := by
    filter_upwards [ae_restrict_of_forall_mem hK.measurableSet (fun z hz => hz)] with z hz
    exact hresPoint n z hz
  have hresNormLe (n : ℕ) :
      eLpNorm (fun z => s n z - r z) 2 (volume.restrict K) ≤
        (eLpNorm (fun z => convF n z - f₀ z) 2 (volume.restrict K) +
          eLpNorm (comm n) 2 (volume.restrict K)) +
          eLpNorm (fun z => inner ℝ (gradient U z.2.q) (convG n z - G₀ z))
            2 (volume.restrict K) := by
    rw [eLpNorm_congr_ae (hresEq n)]
    calc
      eLpNorm (fun z => (convF n z - f₀ z) - comm n z +
          inner ℝ (gradient U z.2.q) (convG n z - G₀ z)) 2 (volume.restrict K)
          ≤ eLpNorm (fun z => (convF n z - f₀ z) - comm n z) 2
              (volume.restrict K) +
            eLpNorm (fun z => inner ℝ (gradient U z.2.q) (convG n z - G₀ z))
              2 (volume.restrict K) := by
            let A : ℝ × Phase d → ℝ := fun z => (convF n z - f₀ z) - comm n z
            let B : ℝ × Phase d → ℝ := fun z =>
              inner ℝ (gradient U z.2.q) (convG n z - G₀ z)
            have hsumEq : (fun z => A z + B z) =ᵐ[volume.restrict K] A + B := by
              filter_upwards with z
              rfl
            rw [eLpNorm_congr_ae hsumEq]
            exact eLpNorm_add_le (μ := volume.restrict K) (f := A) (g := B)
              (by norm_num : 1 ≤ (2 : ℝ≥0∞))
      _ ≤ (eLpNorm (fun z => convF n z - f₀ z) 2 (volume.restrict K) +
            eLpNorm (comm n) 2 (volume.restrict K)) +
          eLpNorm (fun z => inner ℝ (gradient U z.2.q) (convG n z - G₀ z))
            2 (volume.restrict K) := by
          gcongr
          exact eLpNorm_sub_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hresMajor : Tendsto
      (fun n => (eLpNorm (fun z => convF n z - f₀ z) 2 (volume.restrict K) +
          eLpNorm (comm n) 2 (volume.restrict K)) +
          eLpNorm (fun z => inner ℝ (gradient U z.2.q) (convG n z - G₀ z))
            2 (volume.restrict K)) atTop (𝓝 0) := by
    simpa using (hFconvK.add hcommK).add hgradErrLimit
  have hsconvTarget : Tendsto
      (fun n => eLpNorm (fun z => s n z - r z) 2 (volume.restrict K)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hresMajor ?_ ?_
    · filter_upwards with n
      exact bot_le
    · filter_upwards with n
      exact hresNormLe n
  refine ⟨v, s, M, hM, ?_, hvconvTarget, hsconvTarget⟩
  intro n
  refine ⟨hvSmooth n, ?_, hs2K n, ?_⟩
  · intro z hz
    exact hvPointwiseBound n z
  · filter_upwards [ae_restrict_of_forall_mem hK.measurableSet
      (fun z hz => hoperatorIneq n z hz)] with z hz
    exact hz

end GKEK.Internal.Cauchy

end
