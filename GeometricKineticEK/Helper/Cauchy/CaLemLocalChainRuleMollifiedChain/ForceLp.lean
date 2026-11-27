/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CompactSlices
import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CompactLp
import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.ForceMomentum
import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseInterior
import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjoint.PotentialExtension
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! # Local `L²` control of the mollified force commutator -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal Pointwise

namespace GKEK.Internal.Cauchy

private theorem localChainForceLpPotentialGradientBound {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (K : Set (Phase d)) (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  obtain ⟨V, hVlip, hVU⟩ :=
    exists_locallyLipschitz_eventuallyEq_on_phaseCompact U D K hD hK hKD hUloc
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  let Q : Set (Pos d) := Phase.q '' K
  have hQcompact : IsCompact Q := hK.image hqcont
  have hQsub : Q ⊆ Set.univ := subset_univ _
  obtain ⟨η, hη, _hηQ⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ hQsub
  let Qext : Set (Pos d) := Metric.cthickening η Q
  have hQextcompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C₀, hVbound⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextcompact (hVlip.locallyLipschitzOn (s := Qext))
  let C : ℝ := C₀
  have hC : 0 ≤ C := by exact_mod_cast C₀.2
  refine ⟨C, hC, ?_⟩
  intro x hx
  have hxQ : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hxInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x.q, hxQ, by simp [hη]⟩
  have hVlipNhd : Qext ∈ 𝓝 x.q := mem_interior_iff_mem_nhds.mp hxInterior
  have hVderiv : ‖fderiv ℝ V x.q‖ ≤ C := by
    exact norm_fderiv_le_of_lipschitzOn ℝ hVlipNhd hVbound
  have hUderiv : fderiv ℝ U x.q = fderiv ℝ V x.q := (hVU x hx).fderiv_eq
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ = ‖fderiv ℝ V x.q‖ := by rw [hUderiv]
    _ ≤ C := hVderiv

set_option linter.style.haveILetI false in
private theorem localChainForceLpPhaseMollifyFDeriv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) (x v : Phase d) :
    fderiv ℝ (phaseMollify φ δ f) x v =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
  haveI instCauchyForceLpPhaseBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyForceLpPhaseContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkCD : ContDiff ℝ 1 (phaseMollifier φ δ) := hk.1.1.of_le (by norm_num)
  have hderiv := hk.1.2.hasFDerivAt_convolution_right L hf.locallyIntegrable hkCD x
  have hconv : (fun z => phaseMollify φ δ f z) =
      f ⋆[L, volume] phaseMollifier φ δ := by
    funext z
    rfl
  have hderiv' : HasFDerivAt (fun z => phaseMollify φ δ f z)
      ((f ⋆[L.precompR (Phase d), volume] fderiv ℝ (phaseMollifier φ δ)) x) x :=
    hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (congrFun hconv z).symm)
  have hfd : fderiv ℝ (fun z => phaseMollify φ δ f z) x =
      (f ⋆[L.precompR (Phase d), volume] fderiv ℝ (phaseMollifier φ δ)) x := hderiv'.fderiv
  rw [hfd]
  rw [convolution_precompR_apply L hf.locallyIntegrable (hk.1.2.fderiv ℝ)
    (hk.1.1.continuous_fderiv (by norm_num)) x v]
  rfl

set_option linter.style.haveILetI false in
private theorem localChainForceLpPhaseMollifySmooth {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  haveI instCauchyForceLpSmoothBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyForceLpSmoothContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hconv : phaseMollify φ δ f =
      f ⋆[L, volume] phaseMollifier φ δ := by
    funext x
    rfl
  rw [hconv]
  exact hk.1.2.contDiff_convolution_right L hf.locallyIntegrable hk.1.1

private theorem localChainForceLpPhaseMollifyGradientBound {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Phase d → ℝ), Integrable f volume →
      ∀ x, ‖fderiv ℝ (phaseMollify φ δ f) x‖ ≤ C * ∫ y, ‖f y‖ ∂volume := by
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernel : ContDiff ℝ ∞ (phaseMollifier φ δ) := hk.1.1
  have hkernelCompact : HasCompactSupport (phaseMollifier φ δ) := hk.1.2
  have hderivContinuous : Continuous (fun x : Phase d => fderiv ℝ
      (phaseMollifier φ δ) x) := hkernel.continuous_fderiv (by norm_num)
  have hderivCompact : HasCompactSupport (fun x : Phase d => fderiv ℝ
      (phaseMollifier φ δ) x) := hkernelCompact.fderiv ℝ
  obtain ⟨C, hC⟩ := hderivContinuous.bounded_above_of_compact_support hderivCompact
  have hCnonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  refine ⟨C, hCnonneg, ?_⟩
  intro f hf x
  have hnormf : Integrable (fun y => ‖f y‖) volume := hf.norm
  have hbound (v : Phase d) (y : Phase d) :
      ‖f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v‖ ≤
        ‖f y‖ * (C * ‖v‖) := by
    rw [norm_mul]
    calc
      ‖f y‖ * ‖fderiv ℝ (phaseMollifier φ δ) (x-y) v‖ ≤
          ‖f y‖ * (‖fderiv ℝ (phaseMollifier φ δ) (x-y)‖ * ‖v‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖f y‖ * (C * ‖v‖) := by
            gcongr
            exact hC (x-y)
  have hboundIntegral (v : Phase d) :
      ‖∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume‖ ≤
        (C * ‖v‖) * ∫ y, ‖f y‖ ∂volume := by
    calc
      _ ≤ ∫ y, ‖f y‖ * (C * ‖v‖) ∂volume :=
        norm_integral_le_of_norm_le (hnormf.mul_const (C * ‖v‖)) (ae_of_all _ (hbound v))
      _ = (C * ‖v‖) * ∫ y, ‖f y‖ ∂volume := by
        rw [← integral_const_mul]
        congr 1
        funext y
        ring
  apply ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hCnonneg (integral_nonneg fun y => norm_nonneg _))
  intro v
  rw [localChainForceLpPhaseMollifyFDeriv φ hφ δ f hf x v]
  calc
    ‖∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume‖ ≤
        (C * ‖v‖) * ∫ y, ‖f y‖ ∂volume := hboundIntegral v
    _ = (C * ∫ y, ‖f y‖ ∂volume) * ‖v‖ := by ring

private theorem localChainForceLpPhasePartialEqFDeriv {d : ℕ}
    (g : Phase d → ℝ) (x : Phase d) (hg : DifferentiableAt ℝ g x) (i : Fin d) :
    phaseMomentumPartial g i x =
      fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iP : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hiP (y : Pos d) : iP y = Phase.mk 0 y := by
    simp [iP, e, Phase.mk]
  let P : Pos d → Phase d := fun y => Phase.mk x.q y
  have hPeq : P = fun y => iP y + Phase.mk x.q 0 := by
    funext y
    rw [hiP]
    apply WithLp.ofLp_injective
    change (x.q, y) = (0, y) + (x.q, 0)
    simp
  have hP : HasFDerivAt P iP x.p := by
    rw [hPeq]
    exact iP.hasFDerivAt.add_const (Phase.mk x.q 0)
  have hx : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hcompG := hg.hasFDerivAt.comp x.p hP
  have hsliceG := congrArg (fun L : Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hcompG.fderiv
  change fderiv ℝ (fun y : Pos d => g (Phase.mk x.q y)) x.p (EuclideanSpace.single i 1) = _
  simpa [P, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply,
    phaseMomentumPartial] using hsliceG

private theorem localChainForceLpPhasePartialIntegral {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) (x : Phase d) (i : Fin d) :
    phaseMomentumPartial (phaseMollify φ δ f) i x =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y)
        (Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
  have hdiff : DifferentiableAt ℝ (phaseMollify φ δ f) x :=
    (localChainForceLpPhaseMollifySmooth φ hφ δ f hf).differentiable (by norm_num) x
  rw [localChainForceLpPhasePartialEqFDeriv (phaseMollify φ δ f) x hdiff i]
  exact localChainForceLpPhaseMollifyFDeriv φ hφ δ f hf x
    (Phase.mk 0 (EuclideanSpace.single i 1))

private def localChainForceLpKernelPartial {d : ℕ} (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (i : Fin d) (x : Phase d) : ℝ :=
  fderiv ℝ (phaseMollifier φ δ) x (Phase.mk 0 (EuclideanSpace.single i 1))

private def localChainForceLpDivergenceApprox {d : ℕ}
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (f : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  ∑ i : Fin d,
    (gradient U z.2.q i *
      (∫ y, f (z.1, y) * localChainForceLpKernelPartial φ δ i (z.2-y) ∂volume) -
    ∫ y, f (z.1, y) * gradient U y.q i *
      localChainForceLpKernelPartial φ δ i (z.2-y) ∂volume)

private theorem localChainForceLpGradientCoordinate {d : ℕ}
    (f : Pos d → ℝ) (x : Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i 1)).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem localChainForceLpForceAndDivergenceMeasurable {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : ℝ × Phase d → ℝ) (hf : Measurable f)
    (hfi : ∀ t, Integrable (fun y => f (t, y)) volume)
    (hfigrad : ∀ t i, Integrable
      (fun y => f (t, y) * gradient U y.q i) volume) :
    let F := fun z : ℝ × Phase d => forceCommutator U φ δ f z.1 z.2
    Measurable F ∧ Measurable (localChainForceLpDivergenceApprox U φ δ f) ∧
      ∀ t x, x ∈ phaseδInterior D δ.1 →
        momentumDivergence F (t,x) = localChainForceLpDivergenceApprox U φ δ f (t,x) := by
  dsimp only
  let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ f z.1 z.2
  have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U (Phase.q y)))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))).measurable)
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkmeas : Measurable (phaseMollifier φ δ) := hk.1.1.continuous.measurable
  have hscalarIntegrand : StronglyMeasurable
      (fun zy : (ℝ × Phase d) × Phase d =>
        f (zy.1.1, zy.2) * phaseMollifier φ δ (zy.1.2-zy.2)) := by
    exact (hf.stronglyMeasurable.comp_measurable (by fun_prop)).mul
      (hk.1.1.continuous.stronglyMeasurable.comp_measurable (by fun_prop))
  have hvectorIntegrand : StronglyMeasurable
      (fun zy : (ℝ × Phase d) × Phase d =>
        (f (zy.1.1, zy.2) * phaseMollifier φ δ (zy.1.2-zy.2)) •
          gradient U zy.2.q) := by
    exact hscalarIntegrand.smul
      (hgradMeas.stronglyMeasurable.comp_measurable (by fun_prop))
  have hscalarConvMeas : Measurable (fun z : ℝ × Phase d =>
      ∫ y, f (z.1,y) * phaseMollifier φ δ (z.2-y) ∂volume) :=
    hscalarIntegrand.integral_prod_right'.measurable
  have hvectorConvMeas : Measurable (fun z : ℝ × Phase d =>
      ∫ y, (f (z.1,y) * phaseMollifier φ δ (z.2-y)) •
        gradient U y.q ∂volume) := hvectorIntegrand.integral_prod_right'.measurable
  have hFmeas : Measurable F := by
    change Measurable (fun z : ℝ × Phase d =>
      (∫ y, f (z.1,y) * phaseMollifier φ δ (z.2-y) ∂volume) • gradient U z.2.q -
        ∫ y, (f (z.1,y) * phaseMollifier φ δ (z.2-y)) • gradient U y.q ∂volume)
    exact (hscalarConvMeas.smul
      (hgradMeas.comp (by fun_prop))).sub hvectorConvMeas
  have hkderivContinuous (i : Fin d) : Continuous
      (localChainForceLpKernelPartial φ δ i) := by
    exact (hk.1.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hkderivMeas (i : Fin d) :
      Measurable (localChainForceLpKernelPartial φ δ i) :=
    (hkderivContinuous i).measurable
  have hfirstIntegrand (i : Fin d) : StronglyMeasurable
      (fun zy : (ℝ × Phase d) × Phase d =>
        f (zy.1.1, zy.2) * localChainForceLpKernelPartial φ δ i (zy.1.2-zy.2)) := by
    exact (hf.stronglyMeasurable.comp_measurable (by fun_prop)).mul
      ((hkderivContinuous i).stronglyMeasurable.comp_measurable (by fun_prop))
  have hsecondIntegrand (i : Fin d) : StronglyMeasurable
      (fun zy : (ℝ × Phase d) × Phase d =>
        f (zy.1.1, zy.2) * gradient U zy.2.q i *
          localChainForceLpKernelPartial φ δ i (zy.1.2-zy.2)) := by
    have hgradJoint : Measurable
        (fun zy : (ℝ × Phase d) × Phase d => gradient U zy.2.q) :=
      hgradMeas.comp measurable_snd
    let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hgradCoordJoint : Measurable
        (fun zy : (ℝ × Phase d) × Phase d => evi (gradient U zy.2.q)) :=
      evi.measurable_comp hgradJoint
    exact ((hf.stronglyMeasurable.comp_measurable (by fun_prop)).mul
      hgradCoordJoint.stronglyMeasurable).mul
      ((hkderivContinuous i).stronglyMeasurable.comp_measurable (by fun_prop))
  have hfirstMeas (i : Fin d) : Measurable (fun z : ℝ × Phase d =>
      ∫ y, f (z.1,y) * localChainForceLpKernelPartial φ δ i (z.2-y) ∂volume) :=
    (hfirstIntegrand i).integral_prod_right'.measurable
  have hsecondMeas (i : Fin d) : Measurable (fun z : ℝ × Phase d =>
      ∫ y, f (z.1,y) * gradient U y.q i *
        localChainForceLpKernelPartial φ δ i (z.2-y) ∂volume) :=
    (hsecondIntegrand i).integral_prod_right'.measurable
  have hQmeas : Measurable (localChainForceLpDivergenceApprox U φ δ f) := by
    change Measurable (fun z : ℝ × Phase d =>
      ∑ i : Fin d,
        (gradient U z.2.q i *
          (∫ y, f (z.1,y) * localChainForceLpKernelPartial φ δ i (z.2-y) ∂volume) -
        ∫ y, f (z.1,y) * gradient U y.q i *
          localChainForceLpKernelPartial φ δ i (z.2-y) ∂volume))
    apply Finset.measurable_sum (Finset.univ : Finset (Fin d))
    intro i hi
    have hgradZ : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
      hgradMeas.comp (by fun_prop)
    have hgradZi : Measurable (fun z : ℝ × Phase d => gradient U z.2.q i) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous).measurable.comp hgradZ
    exact (hgradZi.mul (hfirstMeas i)).sub (hsecondMeas i)
  refine ⟨hFmeas, hQmeas, ?_⟩
  intro t x hxO
  let w : Phase d → ℝ := fun y => f (t,y)
  let a : Phase d → ℝ := phaseMollify φ δ w
  have hw : LocallyIntegrableOn w D volume :=
    (hfi t).locallyIntegrable.locallyIntegrableOn D
  have hformula := (localChainForceMomentumOnInterior U D hD hUloc φ hφ δ w hw).2 x hxO
  have hsum : inner ℝ (gradient U x.q) (gradP (fun z => a z.2) (0,x)) =
      ∑ i : Fin d, gradient U x.q i * phaseMomentumPartial a i x := by
    have hbasis := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner
      (gradient U x.q) (gradP (fun z => a z.2) (0,x))
    have hcoord (i : Fin d) :
        inner ℝ (gradient U x.q) (EuclideanSpace.basisFun (Fin d) ℝ i) *
          inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)
            (gradP (fun z => a z.2) (0,x)) =
          gradient U x.q i * phaseMomentumPartial a i x := by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      have hleft : inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (gradP (fun z => a z.2) (0,x)) =
          (gradP (fun z => a z.2) (0,x)) i := by
        rw [EuclideanSpace.inner_single_left]
        simp
      have hgrad : (gradP (fun z => a z.2) (0,x)) i = phaseMomentumPartial a i x := by
        change gradient (fun p : Pos d => a (Phase.mk x.q p)) x.p i = _
        exact (localChainForceLpGradientCoordinate
          (fun p : Pos d => a (Phase.mk x.q p)) x.p i).symm
      rw [hleft, hgrad]
      simp
    simpa only [hcoord] using hbasis.symm
  have hfirstPartial (i : Fin d) : phaseMomentumPartial a i x =
      ∫ y, w y * localChainForceLpKernelPartial φ δ i (x-y) ∂volume := by
    simpa [localChainForceLpKernelPartial] using
      localChainForceLpPhasePartialIntegral φ hφ δ w (hfi t) x i
  have hsecondPartial (i : Fin d) :
      phaseMomentumPartial
        (phaseMollify φ δ (fun y => w y * gradient U y.q i)) i x =
      ∫ y, w y * gradient U y.q i *
        localChainForceLpKernelPartial φ δ i (x-y) ∂volume := by
    simpa [localChainForceLpKernelPartial] using
      localChainForceLpPhasePartialIntegral φ hφ δ
        (fun y => w y * gradient U y.q i) (hfigrad t i) x i
  have hdivrewrite : momentumDivergence F (t,x) =
      ∑ i : Fin d, gradient U x.q i * phaseMomentumPartial a i x -
        ∑ i : Fin d, phaseMomentumPartial
          (phaseMollify φ δ (fun y => w y * gradient U y.q i)) i x := by
    have hforceSlice : (fun y : Phase d => F (t,y)) =
        (fun y => forceCommutator U φ δ (fun z => w z.2) 0 y) := by
      funext y
      rfl
    have hsame : momentumDivergence F (t,x) =
        momentumDivergence
          (fun z : ℝ × Phase d =>
            forceCommutator U φ δ (fun y => w y.2) 0 z.2) (0,x) := by
      change (∑ i : Fin d, phaseMomentumPartial (fun y => F (t,y) i) i x) =
        (∑ i : Fin d, phaseMomentumPartial
          (fun y => forceCommutator U φ δ (fun z => w z.2) 0 y i) i x)
      have hforceSliceCoord (i : Fin d) :
          (fun y => (F (t,y)).ofLp i) =
            (fun y => (forceCommutator U φ δ (fun z => w z.2) 0 y).ofLp i) := by
        funext y
        rw [congrFun hforceSlice y]
      simp_rw [hforceSliceCoord]
    calc
      momentumDivergence F (t,x) =
          momentumDivergence
            (fun z : ℝ × Phase d =>
              forceCommutator U φ δ (fun y => w y.2) 0 z.2) (0,x) := hsame
      _ = inner ℝ (gradient U x.q) (gradP (fun z => a z.2) (0,x)) -
          ∑ i : Fin d, phaseMomentumPartial
            (phaseMollify φ δ (fun y => w y * gradient U y.q i)) i x := hformula
      _ = _ := by rw [hsum]
  rw [hdivrewrite]
  simp_rw [hfirstPartial, hsecondPartial]
  unfold localChainForceLpDivergenceApprox
  rw [← Finset.sum_sub_distrib]

private theorem localChainForceLpKernelBounds {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
      (∀ x, ‖phaseMollifier φ δ x‖ ≤ C₀) ∧
      (∀ x, ‖fderiv ℝ (phaseMollifier φ δ) x‖ ≤ C₁) := by
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelBounded := hk.1.1.continuous.bounded_above_of_compact_support hk.1.2
  have hkernelNonneg : 0 ≤ hkernelBounded.choose :=
    le_trans (norm_nonneg _) (hkernelBounded.choose_spec 0)
  have hderivContinuous := hk.1.1.continuous_fderiv (by norm_num)
  have hderivCompact := hk.1.2.fderiv ℝ
  obtain ⟨C₁, hC₁⟩ := hderivContinuous.bounded_above_of_compact_support hderivCompact
  have hC₁nonneg : 0 ≤ C₁ := le_trans (norm_nonneg _) (hC₁ 0)
  exact ⟨hkernelBounded.choose, C₁, hkernelNonneg, hC₁nonneg,
    hkernelBounded.choose_spec, hC₁⟩

private theorem localChainForceLpPhasePartialAbsBound {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (C : ℝ)
    (hkernel : ∀ x, ‖fderiv ℝ (phaseMollifier φ δ) x‖ ≤ C)
    (f : Phase d → ℝ) (hf : Integrable f volume) :
    ∀ x i, |phaseMomentumPartial (phaseMollify φ δ f) i x| ≤
      C * ∫ y, ‖f y‖ ∂volume := by
  intro x i
  rw [localChainForceLpPhasePartialIntegral φ hφ δ f hf x i]
  have hv : ‖Phase.mk 0 (EuclideanSpace.single i (1 : ℝ))‖ = 1 := by
    change ‖WithLp.toLp 2 (0, EuclideanSpace.single i (1 : ℝ))‖ = 1
    rw [WithLp.norm_toLp_snd]
    simp
  have hbound (y : Phase d) :
      ‖f y * fderiv ℝ (phaseMollifier φ δ) (x-y)
          (Phase.mk 0 (EuclideanSpace.single i 1))‖ ≤ C * ‖f y‖ := by
    rw [norm_mul]
    calc
      ‖f y‖ * ‖fderiv ℝ (phaseMollifier φ δ) (x-y)
          (Phase.mk 0 (EuclideanSpace.single i 1))‖ ≤
        ‖f y‖ * (‖fderiv ℝ (phaseMollifier φ δ) (x-y)‖ *
          ‖Phase.mk 0 (EuclideanSpace.single i 1)‖) := by
            gcongr
            exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖f y‖ := by rw [hv]; nlinarith [hkernel (x-y), norm_nonneg (f y)]
  have hnorm := norm_integral_le_of_norm_le (hf.norm.const_mul C)
    (ae_of_all _ hbound)
  have hnorm' : |∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y)
      (Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume| ≤
      C * ∫ y, ‖f y‖ ∂volume := by
    calc
      _ = ‖∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y)
          (Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume‖ := by rw [Real.norm_eq_abs]
      _ ≤ ∫ y, C * ‖f y‖ ∂volume := hnorm
      _ = C * ∫ y, ‖f y‖ ∂volume := by
        rw [integral_const_mul]
  exact hnorm'

private theorem localChainForceLpGradientInputIntegrable {d : ℕ}
    (U : Pos d → ℝ) (f : ℝ × Phase d → ℝ) (hf : Measurable f)
    (hfi : ∀ t, Integrable (fun y => f (t, y)) volume) (P : Set (Phase d))
    (hSupport : Function.support f ⊆ Set.univ ×ˢ P)
    (C : ℝ)
    (hGrad : ∀ (y : Phase d), y ∈ P → ‖gradient U y.q‖ ≤ C) :
    ∀ t i, Integrable (fun y => f (t,y) * gradient U y.q i) volume := by
  have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U (Phase.q y)))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))).measurable)
  intro t i
  let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcoordMeas : Measurable (fun y : Phase d => gradient U y.q i) := by
    change Measurable (fun y : Phase d => evi (gradient U y.q))
    exact evi.measurable_comp (hgradMeas.comp (by fun_prop))
  have hgiMeas : Measurable (fun y : Phase d => f (t,y) * gradient U y.q i) :=
    (hf.comp (by fun_prop)).mul hcoordMeas
  have hmajor : Integrable (fun y : Phase d => C * ‖f (t,y)‖) volume :=
    (hfi t).norm.const_mul C
  have hbound (y : Phase d) :
      ‖f (t,y) * gradient U y.q i‖ ≤ C * ‖f (t,y)‖ := by
    by_cases hy : y ∈ P
    · rw [norm_mul]
      have hcoord : ‖gradient U y.q i‖ ≤ C := by
        calc
          ‖gradient U y.q i‖ ≤ ‖gradient U y.q‖ := by
            simpa using (PiLp.norm_apply_le (gradient U y.q) i)
          _ ≤ C := hGrad y hy
      calc
        ‖f (t,y)‖ * ‖gradient U y.q i‖ =
            ‖gradient U y.q i‖ * ‖f (t,y)‖ := by ring
        _ ≤ C * ‖f (t,y)‖ := mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
    · have hzero : f (t,y) = 0 := by
        by_contra hne
        exact hy (hSupport (Function.mem_support.mpr hne) |>.2)
      simp [hzero]
  exact hmajor.mono' hgiMeas.aestronglyMeasurable (ae_of_all _ hbound)

private theorem localChainForceLpKernelVanishOutside {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (X : Set (Phase d)) (P : Set (Phase d)) (hXP : X + Metric.closedBall 0 δ.1 ⊆ P)
    {x y : Phase d} (hx : x ∈ X) (hy : y ∉ P) :
    phaseMollifier φ δ (x-y) = 0 := by
  by_contra hne
  have hts : x-y ∈ tsupport (phaseMollifier φ δ) :=
    subset_tsupport (phaseMollifier φ δ) (Function.mem_support.mpr hne)
  have hball := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 hts
  have hyball : y-x ∈ Metric.closedBall (0 : Phase d) δ.1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖y-x‖ = ‖x-y‖ := by rw [← norm_neg]; congr 1; abel
      _ ≤ δ.1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hball
  have hyP : y ∈ P := by
    apply hXP
    rw [Set.mem_add]
    exact ⟨x, hx, y-x, hyball, by abel⟩
  exact hy hyP

private theorem localChainForceLpGradientInputL1Bound {d : ℕ}
    (U : Pos d → ℝ) (f : ℝ × Phase d → ℝ)
    (hfi : ∀ t, Integrable (fun y => f (t, y)) volume) (P : Set (Phase d))
    (hSupport : Function.support f ⊆ Set.univ ×ˢ P) (C : ℝ)
    (hGrad : ∀ (y : Phase d), y ∈ P → ‖gradient U y.q‖ ≤ C)
    (hfiGrad : ∀ t i, Integrable (fun y => f (t, y) * gradient U y.q i))
    (t : ℝ) (i : Fin d) :
    ∫ y, ‖f (t,y) * gradient U y.q i‖ ∂volume ≤
      C * ∫ y, ‖f (t,y)‖ ∂volume := by
  have hmajor : Integrable (fun y : Phase d => C * ‖f (t,y)‖) volume :=
    (hfi t).norm.const_mul C
  have hpoint (y : Phase d) :
      ‖f (t,y) * gradient U y.q i‖ ≤ C * ‖f (t,y)‖ := by
    by_cases hy : y ∈ P
    · rw [norm_mul]
      have hcoord : ‖gradient U y.q i‖ ≤ C := by
        calc
          ‖gradient U y.q i‖ ≤ ‖gradient U y.q‖ := by
            simpa using (PiLp.norm_apply_le (gradient U y.q) i)
          _ ≤ C := hGrad y hy
      calc
        ‖f (t,y)‖ * ‖gradient U y.q i‖ =
            ‖gradient U y.q i‖ * ‖f (t,y)‖ := by ring
        _ ≤ C * ‖f (t,y)‖ := mul_le_mul_of_nonneg_right hcoord (norm_nonneg _)
    · have hzero : f (t,y) = 0 := by
        by_contra hne
        exact hy (hSupport (Function.mem_support.mpr hne) |>.2)
      simp [hzero]
  calc
    ∫ y, ‖f (t,y) * gradient U y.q i‖ ∂volume ≤
        ∫ y, C * ‖f (t,y)‖ ∂volume :=
      integral_mono_ae (hfiGrad t i).norm hmajor (ae_of_all _ hpoint)
    _ = C * ∫ y, ‖f (t,y)‖ ∂volume := by rw [integral_const_mul]

private theorem localChainForceLpScalarConvolutionBound {d : ℕ}
    (f k : Phase d → ℝ) (C : ℝ) (hk : Continuous k)
    (hkb : ∀ x, ‖k x‖ ≤ C) (hf : Integrable f volume) (x : Phase d) :
    ‖∫ y, f y * k (x-y) ∂volume‖ ≤ C * ∫ y, ‖f y‖ ∂volume := by
  have hshift : Continuous (fun y : Phase d => k (x-y)) :=
    hk.comp (continuous_const.sub continuous_id)
  have hint : Integrable (fun y : Phase d => f y * k (x-y)) volume := by
    apply hf.mul_bdd
    · exact hshift.aestronglyMeasurable
    · filter_upwards with y
      simpa using hkb (x-y)
  have habs : ∫ y, |f y * k (x-y)| ∂volume ≤
      ∫ y, C * ‖f y‖ ∂volume :=
    integral_mono_ae hint.abs (hf.norm.const_mul C) <| ae_of_all _ fun y => by
      calc
        |f y * k (x-y)| = |f y| * |k (x-y)| := abs_mul _ _
        _ ≤ ‖f y‖ * C := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using hkb (x-y)
        _ = C * ‖f y‖ := by ring
  calc
    ‖∫ y, f y * k (x-y) ∂volume‖ = |∫ y, f y * k (x-y) ∂volume| := by
      rw [Real.norm_eq_abs]
    _ ≤ ∫ y, |f y * k (x-y)| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ y, C * ‖f y‖ ∂volume := habs
    _ = C * ∫ y, ‖f y‖ ∂volume := by rw [integral_const_mul]


/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule); the mollified force
and its momentum divergence are locally square integrable. -/
theorem localChainMollifiedForceMemLp {d : ℕ}
    (U : Pos d → ℝ) (I : Set ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u : ℝ × Phase d → ℝ)
    (hu : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) u)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKI : K ⊆ I ×ˢ phaseδInterior D δ.1) :
    MemLp (fun z => forceCommutator U φ δ u z.1 z.2) 2 (volume.restrict K) ∧
    MemLp (momentumDivergence (fun z => forceCommutator U φ δ u z.1 z.2))
      2 (volume.restrict K) := by
  classical
  let T : Set ℝ := Prod.fst '' K
  let X₀ : Set (Phase d) := Prod.snd '' K
  have hT : IsCompact T := hK.image continuous_fst
  have hX₀ : IsCompact X₀ := hK.image continuous_snd
  have hX₀O : X₀ ⊆ phaseδInterior D δ.1 := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKI hz).2
  have hO : IsOpen (phaseδInterior D δ.1) := (phaseδInterior_geometry D hD δ).1
  obtain ⟨η, hη, hηO⟩ := hX₀.exists_cthickening_subset_open hO hX₀O
  let X : Set (Phase d) := Metric.cthickening η X₀
  have hX : IsCompact X := hX₀.cthickening
  have hXO : X ⊆ phaseδInterior D δ.1 := by simpa [X] using hηO
  have hX₀Interior : X₀ ⊆ interior X := by
    intro x hx
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x, hx, by simp [hη]⟩
  have hXPD : X + Metric.closedBall (0 : Phase d) δ.1 ⊆ D := by
    exact ((phaseδInterior_geometry D hD δ).2.2 X hX hXO).2
  let P : Set (Phase d) := X + Metric.closedBall (0 : Phase d) δ.1
  have hP : IsCompact P := by
    dsimp [P]
    exact hX.add (isCompact_closedBall (0 : Phase d) δ.1)
  have hPsubD : P ⊆ D := by simpa [P] using hXPD
  have hXP : X + Metric.closedBall (0 : Phase d) δ.1 ⊆ P := by simp [P]
  have hTsubI : T ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hKI hz).1
  have hTPsub : T ×ˢ P ⊆ I ×ˢ D := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨hTsubI ht, hPsubD hx⟩
  have hTPcompact : IsCompact (T ×ˢ P) := hT.prod hP
  have huTP : MemLp u 2 ((volume.prod volume).restrict (T ×ˢ P)) :=
    hu (T ×ˢ P) hTPcompact hTPsub
  have hzeroTP : MemLp (0 : ℝ × Phase d → ℝ) 2
      ((volume.prod volume).restrict (T ×ˢ P)) := by simp
  obtain ⟨f, g, hfmeas, _hgmeas, hfsupport, _hgsupport, hfgSlices, hfgInt, hMdata⟩ :=
    localChainCompactInputSlices T P hT hP u 0 huTP hzeroTP
  obtain ⟨M, _hMmeas, _hMnonneg, _hMint, hMLp, hMbound⟩ := hMdata
  have hfi : ∀ t, Integrable (fun y => f (t,y)) volume := fun t => (hfgInt t).1
  have hfsupportP : Function.support f ⊆ Set.univ ×ˢ P := by
    intro z hz
    exact ⟨Set.mem_univ z.1, (hfsupport hz).2⟩
  obtain ⟨CU, hCUnonneg, hCU⟩ :=
    localChainForceLpPotentialGradientBound U D hD hUloc P hP hPsubD
  have hfigrad : ∀ t i, Integrable
      (fun y => f (t,y) * gradient U y.q i) volume :=
    localChainForceLpGradientInputIntegrable U f hfmeas hfi P hfsupportP CU hCU
  have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U (Phase.q y)))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp
        (continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))).measurable)
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  obtain ⟨Ck, Cder, hCkNonneg, hCderNonneg, hCk, hCder⟩ :=
    localChainForceLpKernelBounds φ hφ δ
  let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ f z.1 z.2
  let Q : ℝ × Phase d → ℝ := localChainForceLpDivergenceApprox U φ δ f
  have hFQ := localChainForceLpForceAndDivergenceMeasurable U D hD hUloc φ hφ δ
    f hfmeas hfi hfigrad
  have hFmeas : Measurable F := by simpa [F] using hFQ.1
  have hQmeas : Measurable Q := by simpa [Q] using hFQ.2.1
  have hFEMK : AEStronglyMeasurable F (volume.restrict K) :=
    hFmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hQEMK : AEStronglyMeasurable Q (volume.restrict K) :=
    hQmeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hXsubsetP : X ⊆ P := by
    intro x hx
    change x ∈ X + Metric.closedBall (0 : Phase d) δ.1
    exact ⟨x, hx, 0, by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp [δ.2.le], by simp⟩
  have hL1leM (t : ℝ) :
      ∫ y, ‖f (t,y)‖ ∂volume ≤ M t := by
    have hIg : 0 ≤ ∫ y, ‖g (t,y)‖ ∂volume :=
      integral_nonneg fun y => norm_nonneg _
    linarith [hMbound t]
  have hL1nonneg (t : ℝ) : 0 ≤ ∫ y, ‖f (t,y)‖ ∂volume :=
    integral_nonneg fun y => norm_nonneg _
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hkcont : Continuous k := hkernel.1.1.continuous
  have hforceBound (t : ℝ) (x : Phase d) (hx : x ∈ X) :
      ‖F (t,x)‖ ≤ (2 * (Ck * CU)) * ∫ y, ‖f (t,y)‖ ∂volume := by
    have hgradx : ‖gradient U x.q‖ ≤ CU := hCU x (hXsubsetP hx)
    have hscalar := localChainForceLpScalarConvolutionBound
      (fun y => f (t,y)) k Ck hkcont hCk (hfi t) x
    have hsecondMeas : Measurable (fun y : Phase d =>
        (f (t,y) * k (x-y)) • gradient U y.q) := by
      exact ((hfmeas.comp (by fun_prop)).mul
        (hkcont.measurable.comp (by fun_prop))).smul hgradMeas
    have hsecondPoint (y : Phase d) :
        ‖(f (t,y) * k (x-y)) • gradient U y.q‖ ≤
          (Ck * CU) * ‖f (t,y)‖ := by
      by_cases hy : y ∈ P
      · calc
          ‖(f (t,y) * k (x-y)) • gradient U y.q‖ =
              ‖f (t,y)‖ * ‖k (x-y)‖ * ‖gradient U y.q‖ := by
                rw [norm_smul, norm_mul]
          _ ≤ ‖f (t,y)‖ * Ck * CU := by
                gcongr
                · exact hCk (x-y)
                · exact hCU y hy
          _ = (Ck * CU) * ‖f (t,y)‖ := by ring
      · have hzero : f (t,y) = 0 := by
          by_contra hne
          exact hy (hfsupport (Function.mem_support.mpr hne) |>.2)
        simp [hzero]
    have hsecondMajor : Integrable (fun y : Phase d =>
        (Ck * CU) * ‖f (t,y)‖) volume := (hfi t).norm.const_mul (Ck * CU)
    have hsecondInt : Integrable (fun y : Phase d =>
        (f (t,y) * k (x-y)) • gradient U y.q) volume :=
      hsecondMajor.mono' hsecondMeas.aestronglyMeasurable (ae_of_all _ hsecondPoint)
    have hsecond : ‖∫ y, (f (t,y) * k (x-y)) • gradient U y.q ∂volume‖ ≤
        (Ck * CU) * ∫ y, ‖f (t,y)‖ ∂volume := by
      calc
        _ ≤ ∫ y, ‖(f (t,y) * k (x-y)) • gradient U y.q‖ ∂volume :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ y, (Ck * CU) * ‖f (t,y)‖ ∂volume :=
          integral_mono_ae hsecondInt.norm hsecondMajor (ae_of_all _ hsecondPoint)
        _ = (Ck * CU) * ∫ y, ‖f (t,y)‖ ∂volume := by rw [integral_const_mul]
    change ‖(∫ y, f (t,y) * k (x-y) ∂volume) • gradient U x.q -
      ∫ y, (f (t,y) * k (x-y)) • gradient U y.q ∂volume‖ ≤ _
    calc
      _ ≤ ‖(∫ y, f (t,y) * k (x-y) ∂volume) • gradient U x.q‖ +
          ‖∫ y, (f (t,y) * k (x-y)) • gradient U y.q ∂volume‖ := norm_sub_le _ _
      _ = ‖∫ y, f (t,y) * k (x-y) ∂volume‖ * ‖gradient U x.q‖ +
          ‖∫ y, (f (t,y) * k (x-y)) • gradient U y.q ∂volume‖ := by rw [norm_smul]
      _ ≤ (Ck * ∫ y, ‖f (t,y)‖ ∂volume) * CU +
          (Ck * CU) * ∫ y, ‖f (t,y)‖ ∂volume := by
        exact add_le_add (mul_le_mul hscalar hgradx (norm_nonneg _) (le_trans
          (norm_nonneg _) hscalar)) hsecond
      _ = (2 * (Ck * CU)) * ∫ y, ‖f (t,y)‖ ∂volume := by ring
  let CF : ℝ := 2 * (Ck * CU)
  have hCFnonneg : 0 ≤ CF := by
    dsimp [CF]
    positivity
  let Cdiv : ℝ := (Fintype.card (Fin d) : ℝ) * (2 * (CU * Cder))
  have hCdivnonneg : 0 ≤ Cdiv := by
    dsimp [Cdiv]
    positivity
  have hdivBound (t : ℝ) (x : Phase d) (hx : x ∈ X) :
      ‖Q (t,x)‖ ≤ Cdiv * ∫ y, ‖f (t,y)‖ ∂volume := by
    have hgradx : ‖gradient U x.q‖ ≤ CU := hCU x (hXsubsetP hx)
    have hterm (i : Fin d) :
        ‖gradient U x.q i *
            (∫ y, f (t,y) * localChainForceLpKernelPartial φ δ i (x-y) ∂volume) -
          ∫ y, f (t,y) * gradient U y.q i *
            localChainForceLpKernelPartial φ δ i (x-y) ∂volume‖ ≤
          (2 * (CU * Cder)) * ∫ y, ‖f (t,y)‖ ∂volume := by
      have hcoord : ‖gradient U x.q i‖ ≤ CU := by
        calc
          ‖gradient U x.q i‖ ≤ ‖gradient U x.q‖ := by
            simpa using (PiLp.norm_apply_le (gradient U x.q) i)
          _ ≤ CU := hgradx
      have hcoordAbs : |gradient U x.q i| ≤ CU := by
        simpa [Real.norm_eq_abs] using hcoord
      have hfirst := localChainForceLpPhasePartialAbsBound φ hφ δ Cder hCder
        (fun y => f (t,y)) (hfi t) x i
      have hfirst' := hfirst
      rw [localChainForceLpPhasePartialIntegral φ hφ δ
        (fun y => f (t,y)) (hfi t) x i] at hfirst'
      have hfirstEq : |∫ y, f (t,y) *
          localChainForceLpKernelPartial φ δ i (x-y) ∂volume| ≤
          Cder * ∫ y, ‖f (t,y)‖ ∂volume := by
        simpa [localChainForceLpKernelPartial] using hfirst'
      have hsecond := localChainForceLpPhasePartialAbsBound φ hφ δ Cder hCder
        (fun y => f (t,y) * gradient U y.q i) (hfigrad t i) x i
      have hsecond' := hsecond
      rw [localChainForceLpPhasePartialIntegral φ hφ δ
        (fun y => f (t,y) * gradient U y.q i) (hfigrad t i) x i] at hsecond'
      have hsecondEq : |∫ y, f (t,y) * gradient U y.q i *
          localChainForceLpKernelPartial φ δ i (x-y) ∂volume| ≤
          Cder * ∫ y, ‖f (t,y) * gradient U y.q i‖ ∂volume := by
        simpa [localChainForceLpKernelPartial, mul_assoc] using hsecond'
      have hgradL1 := localChainForceLpGradientInputL1Bound U f hfi P
        hfsupportP CU hCU hfigrad t i
      have hsecondTerm : |∫ y, f (t,y) * gradient U y.q i *
          localChainForceLpKernelPartial φ δ i (x-y) ∂volume| ≤
          Cder * (CU * ∫ y, ‖f (t,y)‖ ∂volume) :=
        hsecondEq.trans (mul_le_mul_of_nonneg_left hgradL1 hCderNonneg)
      have hfirstTerm : |gradient U x.q i *
          (∫ y, f (t,y) * localChainForceLpKernelPartial φ δ i (x-y) ∂volume)| ≤
          CU * (Cder * ∫ y, ‖f (t,y)‖ ∂volume) := by
        rw [abs_mul]
        exact mul_le_mul hcoordAbs hfirstEq (abs_nonneg _) (le_trans
          (abs_nonneg (gradient U x.q i)) hcoordAbs)
      calc
        _ ≤ |gradient U x.q i *
              (∫ y, f (t,y) * localChainForceLpKernelPartial φ δ i (x-y) ∂volume)| +
            |∫ y, f (t,y) * gradient U y.q i *
              localChainForceLpKernelPartial φ δ i (x-y) ∂volume| := by
          calc
            _ ≤ ‖gradient U x.q i *
                (∫ y, f (t,y) * localChainForceLpKernelPartial φ δ i (x-y) ∂volume)‖ +
                ‖∫ y, f (t,y) * gradient U y.q i *
                  localChainForceLpKernelPartial φ δ i (x-y) ∂volume‖ := norm_sub_le _ _
            _ = _ := by simp [Real.norm_eq_abs, abs_mul]
        _ ≤ CU * (Cder * ∫ y, ‖f (t,y)‖ ∂volume) +
            Cder * (CU * ∫ y, ‖f (t,y)‖ ∂volume) :=
          add_le_add hfirstTerm hsecondTerm
        _ = (2 * (CU * Cder)) * ∫ y, ‖f (t,y)‖ ∂volume := by ring
    change ‖∑ i : Fin d,
        (gradient U x.q i *
          (∫ y, f (t,y) * localChainForceLpKernelPartial φ δ i (x-y) ∂volume) -
        ∫ y, f (t,y) * gradient U y.q i *
          localChainForceLpKernelPartial φ δ i (x-y) ∂volume)‖ ≤ _
    calc
      _ ≤ ∑ i : Fin d,
          ‖gradient U x.q i *
            (∫ y, f (t,y) * localChainForceLpKernelPartial φ δ i (x-y) ∂volume) -
          ∫ y, f (t,y) * gradient U y.q i *
            localChainForceLpKernelPartial φ δ i (x-y) ∂volume‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin d, (2 * (CU * Cder)) * ∫ y, ‖f (t,y)‖ ∂volume :=
        Finset.sum_le_sum fun i hi => hterm i
      _ = Cdiv * ∫ y, ‖f (t,y)‖ ∂volume := by
        simp [Cdiv, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  let MF : ℝ → ℝ := fun t => CF * M t
  have hMF : MemLp MF 2 volume := by simpa [MF] using hMLp.const_mul CF
  have hFboundK : ∀ᵐ t ∂volume, ∀ x ∈ X₀, ‖F (t,x)‖ ≤ MF t := by
    apply Filter.Eventually.of_forall
    intro t x hx
    have hxX : x ∈ X := interior_subset (hX₀Interior hx)
    calc
      ‖F (t,x)‖ ≤ CF * ∫ y, ‖f (t,y)‖ ∂volume := by
        simpa [CF] using hforceBound t x hxX
      _ ≤ CF * M t := mul_le_mul_of_nonneg_left (hL1leM t) hCFnonneg
  have hFmem : MemLp F 2 (volume.restrict K) :=
    localChainMollifiedMemLpOnCompact K hK F hFEMK ⟨MF, hMF, hFboundK⟩
  let MQ : ℝ → ℝ := fun t => Cdiv * M t
  have hMQ : MemLp MQ 2 volume := by simpa [MQ] using hMLp.const_mul Cdiv
  have hQboundK : ∀ᵐ t ∂volume, ∀ x ∈ X₀, ‖Q (t,x)‖ ≤ MQ t := by
    apply Filter.Eventually.of_forall
    intro t x hx
    have hxX : x ∈ X := interior_subset (hX₀Interior hx)
    calc
      ‖Q (t,x)‖ ≤ Cdiv * ∫ y, ‖f (t,y)‖ ∂volume := hdivBound t x hxX
      _ ≤ Cdiv * M t := mul_le_mul_of_nonneg_left (hL1leM t) hCdivnonneg
  have hQmem : MemLp Q 2 (volume.restrict K) :=
    localChainMollifiedMemLpOnCompact K hK Q hQEMK ⟨MQ, hMQ, hQboundK⟩
  let Good : ℝ → Prop := fun t => ∀ᵐ y ∂(volume.restrict P), f (t,y) = u (t,y)
  have hgoodT : ∀ᵐ t ∂(volume.restrict T), Good t := by
    filter_upwards [hfgSlices] with t ht
    exact ht.mono fun y hy => hy.1
  have hgoodProd : ∀ᵐ z ∂((volume.restrict T).prod (volume.restrict P)), Good z.1 :=
    Measure.quasiMeasurePreserving_fst.ae hgoodT
  have hKTP : K ⊆ T ×ˢ P := by
    intro z hz
    refine ⟨?_, ?_⟩
    · exact ⟨z, hz, rfl⟩
    · have hx : z.2 ∈ X₀ := ⟨z, hz, rfl⟩
      have hxX : z.2 ∈ X := interior_subset (hX₀Interior hx)
      exact hXsubsetP hxX
  have hprodRestrict : (volume.restrict T).prod (volume.restrict P) =
      (volume.prod volume).restrict (T ×ˢ P) := by rw [Measure.prod_restrict]
  have hKmeasure : (volume.prod volume).restrict K ≤
      (volume.restrict T).prod (volume.restrict P) := by
    rw [hprodRestrict]
    exact Measure.restrict_mono_set _ hKTP
  have hgoodK : ∀ᵐ z ∂(volume.restrict K), Good z.1 := ae_mono hKmeasure hgoodProd
  have hforceLocal (t : ℝ) (ht : Good t) (x : Phase d) (hx : x ∈ X) :
      forceCommutator U φ δ u t x = F (t,x) := by
    have hfu : ∀ᵐ y ∂volume, y ∈ P → f (t,y) = u (t,y) :=
      (ae_restrict_iff' hP.measurableSet).mp ht
    have hscalarEq : (fun y : Phase d => f (t,y) * k (x-y)) =ᵐ[volume]
        (fun y => u (t,y) * k (x-y)) := by
      filter_upwards [hfu] with y hy
      by_cases hyP : y ∈ P
      · rw [hy hyP]
      · have hzero : k (x-y) = 0 := by
          simpa [k] using localChainForceLpKernelVanishOutside φ hφ δ X P hXP hx hyP
        simp [hzero]
    have hvectorEq : (fun y : Phase d =>
        (f (t,y) * k (x-y)) • gradient U y.q) =ᵐ[volume]
        (fun y => (u (t,y) * k (x-y)) • gradient U y.q) := by
      filter_upwards [hfu] with y hy
      by_cases hyP : y ∈ P
      · rw [hy hyP]
      · have hzero : k (x-y) = 0 := by
          simpa [k] using localChainForceLpKernelVanishOutside φ hφ δ X P hXP hx hyP
        simp [hzero]
    change (∫ y, u (t,y) * k (x-y) ∂volume) • gradient U x.q -
        ∫ y, (u (t,y) * k (x-y)) • gradient U y.q ∂volume =
      (∫ y, f (t,y) * k (x-y) ∂volume) • gradient U x.q -
        ∫ y, (f (t,y) * k (x-y)) • gradient U y.q ∂volume
    rw [integral_congr_ae hscalarEq, integral_congr_ae hvectorEq]
  let Fa : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ u z.1 z.2
  have hFaEq : Fa =ᵐ[volume.restrict K] F := by
    filter_upwards [hgoodK, ae_restrict_mem hK.measurableSet] with z hzGood hzK
    have hx₀ : z.2 ∈ X₀ := ⟨z, hzK, rfl⟩
    simpa [Fa] using hforceLocal z.1 hzGood z.2
      (interior_subset (hX₀Interior hx₀))
  have hFamem : MemLp Fa 2 (volume.restrict K) := (memLp_congr_ae hFaEq).2 hFmem
  have hdivLocal (t : ℝ) (ht : Good t) (x : Phase d)
      (hx : x ∈ X₀) : momentumDivergence Fa (t,x) = momentumDivergence F (t,x) := by
    have hxInterior : x ∈ interior X := hX₀Interior hx
    have hphaseContinuous : Continuous (fun p : Pos d => Phase.mk x.q p) := by
      change Continuous (fun p : Pos d => WithLp.toLp 2 (x.q, p))
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_const.prodMk continuous_id)
    have hnear (i : Fin d) :
        (fun p : Pos d => Fa (t, Phase.mk x.q p) i) =ᶠ[𝓝 x.p]
        (fun p => F (t, Phase.mk x.q p) i) := by
      have hnhds : interior X ∈ 𝓝 x := isOpen_interior.mem_nhds hxInterior
      have hpull : ∀ᶠ p in 𝓝 x.p, Phase.mk x.q p ∈ interior X :=
        hphaseContinuous.continuousAt.preimage_mem_nhds hnhds
      filter_upwards [hpull] with p hp
      have heq := hforceLocal t ht (Phase.mk x.q p) (interior_subset hp)
      simpa [Fa] using congrArg (fun V : Pos d => V i) heq
    have hpartial (i : Fin d) :
        phaseMomentumPartial (fun y => Fa (t,y) i) i x =
          phaseMomentumPartial (fun y => F (t,y) i) i x := by
      change fderiv ℝ (fun p : Pos d => Fa (t, Phase.mk x.q p) i) x.p
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fun p : Pos d => F (t, Phase.mk x.q p) i) x.p
          (EuclideanSpace.single i 1)
      exact congrArg (fun L : Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1))
        (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) (hnear i))
    change (∑ i : Fin d, phaseMomentumPartial (fun y => Fa (t,y) i) i x) =
      ∑ i : Fin d, phaseMomentumPartial (fun y => F (t,y) i) i x
    exact Finset.sum_congr rfl fun i hi => hpartial i
  have hdivEq : momentumDivergence Fa =ᵐ[volume.restrict K] Q := by
    filter_upwards [hgoodK, ae_restrict_mem hK.measurableSet] with z hzGood hzK
    have hx₀ : z.2 ∈ X₀ := ⟨z, hzK, rfl⟩
    have hxO : z.2 ∈ phaseδInterior D δ.1 := (hKI hzK).2
    calc
      momentumDivergence Fa (z.1,z.2) = momentumDivergence F (z.1,z.2) :=
        hdivLocal z.1 hzGood z.2 hx₀
      _ = Q (z.1,z.2) := by
        simpa [F, Q] using hFQ.2.2 z.1 z.2 hxO
  have hdivMem : MemLp (momentumDivergence Fa) 2 (volume.restrict K) :=
    (memLp_congr_ae hdivEq).2 hQmem
  exact ⟨hFamem, by simpa [Fa] using hdivMem⟩

end GKEK.Internal.Cauchy

end
