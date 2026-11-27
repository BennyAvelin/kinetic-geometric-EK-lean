/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseKernelL1
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra

/-!
# Local integrability of the linear commutator
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal Pointwise

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem linearCommutatorL1_phaseVolumeNegInvariant {d : ℕ} :
    (volume : Measure (Phase d)).IsNegInvariant := by
  letI instLinearCommutatorL1PhasePseudoMetrizable :
      TopologicalSpace.PseudoMetrizableSpace (Phase d) := inferInstance
  letI instLinearCommutatorL1PhaseInnerRegular :
      (volume : Measure (Phase d)).InnerRegular :=
    Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
      volume
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume

private theorem linearCommutatorL1_phaseMollifierContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem linearCommutatorL1_continuousGradient {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) := by
  change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ f)
  exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
    (hf.continuous_fderiv (by simp))

private theorem linearCommutatorL1_linearDriftContinuous {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) :
    Continuous (linearDrift direction γ : Phase d → Phase d) := by
  have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hpγ : Continuous (fun x : Phase d => (-γ) • x.p) := hp.const_smul (-γ)
  cases direction with
  | forward =>
      change Continuous (fun x : Phase d => Phase.mk x.p ((-γ) • x.p))
      exact hmk.comp (hp.prodMk hpγ)
  | adjoint =>
      change Continuous (fun x : Phase d => Phase.mk (-x.p) ((-γ) • x.p))
      exact hmk.comp (hp.neg.prodMk hpγ)

private theorem linearCommutatorL1_kernelContinuous {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    Continuous (commutatorKernel direction γ φ δ) := by
  have hφδ := linearCommutatorL1_phaseMollifierContDiff φ hφ δ
  have hgrad := linearCommutatorL1_continuousGradient _ hφδ
  have hdrift := linearCommutatorL1_linearDriftContinuous (d := d) direction γ
  unfold commutatorKernel linearDriftDerivative
  fun_prop

set_option linter.style.haveILetI false in
private theorem linearCommutatorL1_eq_kernelConvolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (D : Set (Phase d))
    (hD : IsOpen D) (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn (fun y : Phase d => w (0, y)) D volume)
    (x : Phase d) (hx : x ∈ phaseδInterior D δ.1) :
    (∫ y, (w (0, y) - w (0, x)) * commutatorKernel direction γ φ δ (x-y) ∂volume) =
      ∫ y, commutatorKernel direction γ φ δ (x-y) * w (0, y) ∂volume := by
  classical
  letI instLinearCommutatorL1PhaseVolumeNegInvariant :
      (volume : Measure (Phase d)).IsNegInvariant :=
    linearCommutatorL1_phaseVolumeNegInvariant
  let K : Phase d → ℝ := commutatorKernel direction γ φ δ
  let Kx : Phase d → ℝ := fun y => K (x-y)
  have hKcont : Continuous K := by
    exact linearCommutatorL1_kernelContinuous direction γ φ hφ δ
  have hKs : tsupport K ⊆ Metric.closedBall 0 δ.1 := by
    exact commutatorKernel_support direction γ φ hφ δ
  have hshift : Continuous (fun y : Phase d => x-y) := continuous_const.sub continuous_id
  have hKxcont : Continuous Kx := hKcont.comp hshift
  have hKxSupport : tsupport Kx ⊆ Metric.closedBall x δ.1 := by
    have hcomp := tsupport_comp_subset_preimage K hshift
    intro y hy
    have hyK : x-y ∈ tsupport K := hcomp hy
    have hy0 := Metric.mem_closedBall.mp (hKs hyK)
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [dist_eq_norm, norm_sub_rev] using hy0
  have hKxCompactSupport : HasCompactSupport Kx := by
    apply (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport _)
    exact hKxSupport
  have hKxInt : Integrable Kx volume := hKxcont.integrable_of_hasCompactSupport hKxCompactSupport
  have hball : Metric.closedBall x δ.1 ⊆ D := by
    change Metric.closedBall x δ.1 ⊆ D at hx
    exact hx
  have hballCompact : IsCompact (Metric.closedBall x δ.1) := isCompact_closedBall x δ.1
  have hwball : IntegrableOn (fun y => w (0, y)) (Metric.closedBall x δ.1) volume :=
    (locallyIntegrableOn_iff hD.isLocallyClosed).mp hw
      (Metric.closedBall x δ.1) hball hballCompact
  have hproductOn : IntegrableOn (fun y => Kx y * w (0, y))
      (Metric.closedBall x δ.1) volume :=
    hwball.continuousOn_mul hKxcont.continuousOn hballCompact
  have hproductSupport :
      Function.support (fun y => Kx y * w (0, y)) ⊆ Metric.closedBall x δ.1 := by
    intro y hy
    by_contra hyBall
    have hzero : Kx y = 0 := by
      by_contra hne
      have hyTs : y ∈ tsupport Kx :=
        subset_tsupport Kx (by simpa [Function.mem_support] using hne)
      exact hyBall (hKxSupport hyTs)
    exact (Function.mem_support.mp hy) (by simp [hzero])
  have hproduct : Integrable (fun y => Kx y * w (0, y)) volume :=
    (integrableOn_iff_integrable_of_support_subset hproductSupport).mp hproductOn
  have hmean : (∫ y, Kx y ∂volume) = 0 := by
    change (∫ y, K (x-y) ∂volume) = 0
    rw [integral_sub_left_eq_self K volume x]
    exact commutatorKernel_meanZero direction γ φ hφ δ
  have hconstant : Integrable (fun y => w (0, x) * Kx y) volume :=
    hKxInt.const_mul (w (0, x))
  have hdiffEq : (fun y => (w (0, y) - w (0, x)) * Kx y) =
      (fun y => Kx y * w (0, y) - w (0, x) * Kx y) := by
    funext y
    ring
  have hdifference : Integrable
      (fun y => (w (0, y) - w (0, x)) * Kx y) volume := by
    rw [hdiffEq]
    exact hproduct.sub hconstant
  calc
    (∫ y, (w (0, y) - w (0, x)) * K (x-y) ∂volume) =
        ∫ y, (Kx y * w (0, y) - w (0, x) * Kx y) ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      dsimp [K, Kx]
      ring
    _ = ∫ y, Kx y * w (0, y) ∂volume - ∫ y, w (0, x) * Kx y ∂volume :=
      integral_sub hproduct hconstant
    _ = ∫ y, K (x-y) * w (0, y) ∂volume := by
      rw [integral_const_mul, hmean]
      simp [Kx]

/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation). The linear drift commutator
is locally integrable on the smaller spacetime cylinder. -/
theorem locallyIntegrableOn_spacetimeCommutator {d : ℕ} (γ : ℝ) (hγ : 0 < γ)
    (direction : GKEK.KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (I : Set ℝ) (hI : IsOpen I)
    (D : Set (Phase d)) (hD : IsOpen D) (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ D) (volume.prod volume)) :
    LocallyIntegrableOn (fun z => commutator w direction γ φ δ z.1 z.2)
      (I ×ˢ phaseδInterior D δ.1) (volume.prod volume) := by
  classical
  let _hγ := hγ
  let J : Set (Phase d) := phaseδInterior D δ.1
  let K : Phase d → ℝ := commutatorKernel direction γ φ δ
  have hKcont : Continuous K := linearCommutatorL1_kernelContinuous direction γ φ hφ δ
  have hKs : tsupport K ⊆ Metric.closedBall 0 δ.1 :=
    commutatorKernel_support direction γ φ hφ δ
  have hconv : LocallyIntegrableOn
      (fun z : ℝ × Phase d => ∫ y, K (z.2-y) * w (z.1,y) ∂volume)
      (I ×ˢ J) (volume.prod volume) := by
    simpa [J, K, smul_eq_mul] using
      (locallyIntegrableOn_spacetimePhaseKernel I hI D hD δ K hKcont hKs w hw)
  have hslice := aeLocallyIntegrableOnTimeSlice I D hI hD w hw
  have hgood : ∀ᵐ t ∂(volume.restrict I),
      ∀ x, x ∈ J →
        commutator w direction γ φ δ t x = ∫ y, K (x-y) * w (t,y) ∂volume := by
    filter_upwards [hslice] with t ht x hx
    have heq := linearCommutatorL1_eq_kernelConvolution direction γ φ hφ δ D hD
      (fun z => w (t, z.2)) (by simpa using ht) x (by simpa [J] using hx)
    simpa [commutator, K] using heq
  have hJopen : IsOpen J := by
    simpa [J] using (phaseδInterior_geometry D hD δ).1
  have hJmeas : MeasurableSet J := hJopen.measurableSet
  have hEq :
      (fun z : ℝ × Phase d => commutator w direction γ φ δ z.1 z.2) =ᵐ[
        (volume.prod volume).restrict (I ×ˢ J)]
      (fun z => ∫ y, K (z.2-y) * w (z.1,y) ∂volume) := by
    rw [← Measure.prod_restrict]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hgood,
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem hJmeas)] with z htime hx
    exact htime z.2 hx
  exact (locallyIntegrableOn_congr hEq).2 hconv

end GKEK.Internal.Cauchy

end
