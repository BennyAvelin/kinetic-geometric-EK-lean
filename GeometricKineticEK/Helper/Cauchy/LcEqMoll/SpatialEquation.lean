/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.AdjointSlicePairing
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.ForceComponentConvolution
public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.ForceSliceIbp
public import TauCeti.Analysis.Calculus.Gradient

/-!
# The spatial mollified equation on almost every time slice
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution ENNReal Laplacian NNReal Pointwise

namespace GKEK.Internal.Cauchy

private theorem lionsSpatialEquationPhaseMollifyContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  have hρ : ContDiff ℝ ∞ (phaseMollifier φ δ) :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρc : HasCompactSupport (phaseMollifier φ δ) :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hconv : phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext x
    rfl
  rw [hconv]
  exact hρc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hρ

set_option linter.style.haveILetI false in
private theorem lionsSpatialEquationFDerivConvolution {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (x v : Phase d) :
    fderiv ℝ (fun x => ∫ y, f y * k (x-y) ∂volume) x v =
      ∫ y, f y * fderiv ℝ k (x-y) v ∂volume := by
  haveI instCauchySpatialEquationBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchySpatialEquationContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hderiv := hkc.hasFDerivAt_convolution_right L hf (hk.of_le (by norm_num)) x
  have hfun : (fun x => ∫ y, f y * k (x-y) ∂volume) = f ⋆[L, volume] k := by
    funext x
    rfl
  have hderiv' : HasFDerivAt (fun x => ∫ y, f y * k (x-y) ∂volume)
      ((f ⋆[L.precompR (Phase d), volume] fderiv ℝ k) x) x :=
    hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (congrFun hfun z).symm)
  rw [hderiv'.fderiv]
  rw [convolution_precompR_apply L hf (hkc.fderiv ℝ)
    (hk.continuous_fderiv (by norm_num)) x v]
  rfl

private theorem lionsSpatialEquationMollifyFDeriv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (x v : Phase d) :
    fderiv ℝ (phaseMollify φ δ f) x v =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
  have hρ : ContDiff ℝ ∞ (phaseMollifier φ δ) :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρc : HasCompactSupport (phaseMollifier φ δ) :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  rw [show phaseMollify φ δ f =
      fun x => ∫ y, f y * phaseMollifier φ δ (x-y) ∂volume from rfl]
  exact lionsSpatialEquationFDerivConvolution (phaseMollifier φ δ) hρ hρc f hf x v

private theorem lionsSpatialEquationIteratedFDerivTwo {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x v : Phase d) :
    iteratedFDeriv ℝ 2 g x ![v, v] =
      fderiv ℝ (fun z => fderiv ℝ g z v) x v := by
  rw [iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) x
  have happ := fderiv_clm_apply (c := fun z : Phase d => fderiv ℝ g z)
    (u := fun _ : Phase d => v) hfd (differentiableAt_const v)
  have heval := congrArg (fun L : Phase d →L[ℝ] ℝ => L v) happ
  have hsecond : fderiv ℝ (fun z => fderiv ℝ g z v) x v =
      fderiv ℝ (fderiv ℝ g) x v v := by simpa using heval
  change fderiv ℝ (fderiv ℝ g) x v v = _
  rw [← hsecond]

set_option linter.style.haveILetI false in
private theorem lionsSpatialEquationSecondFDerivConvolution {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (x v w : Phase d) :
    fderiv ℝ (fun z => fderiv ℝ (fun z => ∫ y, f y * k (z-y) ∂volume) z v) x w =
      ∫ y, f y * fderiv ℝ (fun z => fderiv ℝ k z v) (x-y) w ∂volume := by
  haveI instCauchySpatialEquationSecondBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchySpatialEquationSecondContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let k₁ : Phase d → ℝ := fun z => fderiv ℝ k z v
  have hk₁ : ContDiff ℝ ∞ k₁ :=
    (hk.fderiv_right (by simp)).clm_apply contDiff_const
  have hkc₁ : HasCompactSupport k₁ := by
    change IsCompact (tsupport k₁)
    exact hkc.isCompact.of_isClosed_subset (isClosed_tsupport k₁)
      (tsupport_fderiv_apply_subset ℝ v)
  have hfirst (z : Phase d) :
      fderiv ℝ (fun x => ∫ y, f y * k (x-y) ∂volume) z v =
        ∫ y, f y * k₁ (z-y) ∂volume := by
    exact lionsSpatialEquationFDerivConvolution k hk hkc f hf z v
  have hfun : (fun z => fderiv ℝ
      (fun x => ∫ y, f y * k (x-y) ∂volume) z v) =
      fun z => ∫ y, f y * k₁ (z-y) ∂volume := by
    funext z
    exact hfirst z
  rw [hfun]
  exact lionsSpatialEquationFDerivConvolution k₁ hk₁ hkc₁ f hf x w

private theorem lionsSpatialEquationIntegralLinearFDerivCompact
    {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) (A : E →L[ℝ] E) (f : E → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (A x) ∂volume =
      -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
  classical
  have hdecomp (x : E) : A x = ∑ i, inner ℝ (b i) x • A (b i) := by
    calc
      A x = A (∑ i, (b.repr x).ofLp i • b i) := congrArg A (b.sum_repr x).symm
      _ = ∑ i, (b.repr x).ofLp i • A (b i) := by simp
      _ = ∑ i, inner ℝ (b i) x • A (b i) := by simp [b.repr_apply_apply]
  have hpoint (x : E) : fderiv ℝ f x (A x) =
      ∑ i, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) := by
    rw [hdecomp, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hfint : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfc
  have hterm (i : ι) : Integrable
      (fun x => inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume := by
    let g : E → ℝ := fun x => fderiv ℝ f x (A (b i))
    have hgcont : Continuous g := by
      dsimp [g]
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hgc : HasCompactSupport g := by
      change IsCompact (tsupport g)
      exact hfc.isCompact.of_isClosed_subset (isClosed_tsupport g)
        (tsupport_fderiv_apply_subset ℝ (A (b i)))
    have hcoord : LocallyIntegrable (fun x => inner ℝ (b i) x) volume := by
      exact (by fun_prop : Continuous (fun x => inner ℝ (b i) x)).locallyIntegrable
    simpa [g, smul_eq_mul] using
      hcoord.integrable_smul_right_of_hasCompactSupport hgcont hgc
  have hsumint : Integrable
      (fun x => ∑ i : ι, inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume :=
    integrable_finsetSum Finset.univ (fun i hi => hterm i)
  have hparts (i : ι) :
      ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume =
        -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume := by
    let c : E → ℝ := fun x => inner ℝ (b i) x
    have hc_eq : c = innerSL ℝ (b i) := by
      funext x
      simp [c, innerSL_apply_apply]
    have hcderiv (x : E) : fderiv ℝ c x (A (b i)) = inner ℝ (b i) (A (b i)) := by
      have hcfd : fderiv ℝ c x = innerSL ℝ (b i) := by
        rw [hc_eq, ContinuousLinearMap.fderiv]
      rw [hcfd, innerSL_apply_apply]
    have hccont : Continuous c := by fun_prop
    have hcLoc : LocallyIntegrable c volume := hccont.locallyIntegrable
    have hcf : Integrable (fun x => c x * f x) volume := by
      simpa [c, smul_eq_mul] using
        hcLoc.integrable_smul_right_of_hasCompactSupport hf.continuous hfc
    have hcderivf : Integrable
        (fun x => fderiv ℝ c x (A (b i)) * f x) volume := by
      have hconst : Integrable
          (fun x => inner ℝ (b i) (A (b i)) * f x) volume := hfint.const_mul _
      apply hconst.congr
      filter_upwards with x
      simp only [hcderiv x]
    have hfderivcont : Continuous (fun x => fderiv ℝ f x (A (b i))) := by
      exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const
    have hfderivcompact : HasCompactSupport
        (fun x => fderiv ℝ f x (A (b i))) := by
      change IsCompact (tsupport (fun x => fderiv ℝ f x (A (b i))))
      exact hfc.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (tsupport_fderiv_apply_subset ℝ (A (b i)))
    have hcfderiv : Integrable
        (fun x => c x * fderiv ℝ f x (A (b i))) volume := by
      simpa [c, smul_eq_mul] using
        hcLoc.integrable_smul_right_of_hasCompactSupport hfderivcont hfderivcompact
    have hbyParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      hcderivf hcfderiv hcf
      (fun x hx => by rw [hc_eq]; fun_prop)
      (fun x hx => (hf.differentiable (by simp)).differentiableAt)
    calc
      ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume =
          ∫ x, c x * fderiv ℝ f x (A (b i)) ∂volume := by rfl
      _ = -∫ x, fderiv ℝ c x (A (b i)) * f x ∂volume := hbyParts
      _ = -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume := by
        simp_rw [hcderiv]
        rw [integral_const_mul]
        ring
  calc
    ∫ x, fderiv ℝ f x (A x) ∂volume =
        ∫ x, ∑ i : ι, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => hpoint x
    _ = ∑ i : ι, ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume := by
          rw [integral_finsetSum Finset.univ (fun i hi => hterm i)]
    _ = -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
          simp_rw [hparts]
          calc
            (∑ i : ι, -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) =
                ∑ i, -(inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
                  apply Finset.sum_congr rfl
                  intro i hi
                  ring
            _ = -(∑ i : ι,
                inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
                  rw [Finset.sum_neg_distrib]
            _ = -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
                  rw [← Finset.sum_mul]
                  ring

private def lionsSpatialEquationLinearDriftCLM {d : ℕ} (γ : ℝ) :
    Phase d →L[ℝ] Phase d :=
  let e : Phase d ≃L[ℝ] Pos d × Pos d :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let s : (Pos d × Pos d) →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prod s ((-γ) • s)).comp e.toContinuousLinearMap)

private theorem lionsSpatialEquationLinearDriftCLMApply {d : ℕ}
    (γ : ℝ) (x : Phase d) :
    lionsSpatialEquationLinearDriftCLM γ x = linearDrift .forward γ x := by
  simp [lionsSpatialEquationLinearDriftCLM, linearDrift, Phase.p, Phase.mk]

private theorem lionsSpatialEquationLinearDriftTrace {d : ℕ} (γ : ℝ) :
    ∑ i : Fin d ⊕ Fin d,
      inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
        (EuclideanSpace.basisFun (Fin d) ℝ) i)
        (linearDrift .forward γ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
          (EuclideanSpace.basisFun (Fin d) ℝ) i)) = -(γ * (d : ℝ)) := by
  simp [linearDrift, OrthonormalBasis.prod, Phase.p, Phase.mk, inner_smul_right]
  ring

private theorem lionsSpatialEquationLinearDriftIntegral {d : ℕ} (γ : ℝ)
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (linearDrift .forward γ x) ∂volume =
      γ * (d : ℝ) * ∫ x, f x ∂volume := by
  let b : OrthonormalBasis (Fin d ⊕ Fin d) ℝ (Phase d) :=
    OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ)
  have hmain := lionsSpatialEquationIntegralLinearFDerivCompact b
    (lionsSpatialEquationLinearDriftCLM γ) f hf hfc
  have htrace : ∑ i : Fin d ⊕ Fin d,
      inner ℝ (b i) (lionsSpatialEquationLinearDriftCLM γ (b i)) = -(γ * (d : ℝ)) := by
    simp_rw [lionsSpatialEquationLinearDriftCLMApply]
    exact lionsSpatialEquationLinearDriftTrace γ
  have hfun : (fun x : Phase d => fderiv ℝ f x (linearDrift .forward γ x)) =
      fun x => fderiv ℝ f x (lionsSpatialEquationLinearDriftCLM γ x) := by
    funext x
    rw [lionsSpatialEquationLinearDriftCLMApply]
  rw [hfun, hmain, htrace]
  ring

private theorem lionsSpatialEquationKernelMeanZero {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, commutatorKernel .forward γ φ δ x ∂volume = 0 := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρc : HasCompactSupport ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hρint : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport hρc
  have hderivCont : Continuous
      (fun x => fderiv ℝ ρ x (linearDrift .forward γ x)) := by
    exact (hρ.continuous_fderiv (by simp)).clm_apply
      ((lionsSpatialEquationLinearDriftCLM γ).continuous.comp continuous_id)
  have hderivCompact : HasCompactSupport
      (fun x => fderiv ℝ ρ x (linearDrift .forward γ x)) := by
    change IsCompact (tsupport (fun x => fderiv ℝ ρ x (linearDrift .forward γ x)))
    apply hρc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    change closure (Function.support (fun x => fderiv ℝ ρ x
      (linearDrift .forward γ x))) ⊆ tsupport ρ
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro x hx
    by_contra hnot
    have hfd : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    exact (Function.mem_support.mp hx) (by simp [hfd])
  have hderivInt : Integrable
      (fun x => fderiv ℝ ρ x (linearDrift .forward γ x)) volume :=
    hderivCont.integrable_of_hasCompactSupport hderivCompact
  have hpoint (x : Phase d) : commutatorKernel .forward γ φ δ x =
      fderiv ℝ ρ x (linearDrift .forward γ x) - γ * (d : ℝ) * ρ x := by
    simp [commutatorKernel, linearDriftDerivative, ρ]
  calc
    ∫ x, commutatorKernel .forward γ φ δ x ∂volume =
        ∫ x, (fderiv ℝ ρ x (linearDrift .forward γ x) -
          γ * (d : ℝ) * ρ x) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hpoint
    _ = ∫ x, fderiv ℝ ρ x (linearDrift .forward γ x) ∂volume -
          ∫ x, γ * (d : ℝ) * ρ x ∂volume := integral_sub hderivInt (hρint.const_mul _)
    _ = γ * (d : ℝ) * ∫ x, ρ x ∂volume - γ * (d : ℝ) * ∫ x, ρ x ∂volume := by
          rw [lionsSpatialEquationLinearDriftIntegral γ ρ hρ hρc, integral_const_mul]
    _ = 0 := sub_self _

private theorem lionsSpatialEquationLapPPhaseMollify {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (x : Phase d) :
    GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0,x) =
      ∫ y, f y * GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x-y) ∂volume := by
  classical
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let m : Phase d → ℝ := phaseMollify φ δ f
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hρ : ContDiff ℝ ∞ ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρc : HasCompactSupport ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hm : ContDiff ℝ ∞ m := lionsSpatialEquationPhaseMollifyContDiff φ hφ δ f hf
  have hm2 : ContDiff ℝ 2 m := hm.of_le (by norm_num)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hiter (i : Fin d) :
      iteratedFDeriv ℝ 2 m x ![eP i, eP i] =
        ∫ y, f y * fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (x-y) (eP i) ∂volume := by
    calc
      _ = fderiv ℝ (fun z => fderiv ℝ m z (eP i)) x (eP i) :=
        lionsSpatialEquationIteratedFDerivTwo m hm x (eP i)
      _ = ∫ y, f y * fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (x-y) (eP i) ∂volume := by
        exact lionsSpatialEquationSecondFDerivConvolution ρ hρ hρc f hf x (eP i) (eP i)
  have hkernelLap (y : Phase d) :
      GKEK.lapP (fun z => ρ z.2) (0,x-y) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i] := by
    simpa [eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv ρ hρ2 (x-y)
  have hiterKernel (i : Fin d) (y : Phase d) :
      fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (x-y) (eP i) =
        iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i] := by
    exact (lionsSpatialEquationIteratedFDerivTwo ρ hρ (x-y) (eP i)).symm
  have htermInt (i : Fin d) :
      Integrable (fun y => f y * iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i]) volume := by
    let k₁ : Phase d → ℝ := fun z => fderiv ℝ ρ z (eP i)
    let k : Phase d → ℝ := fun z => fderiv ℝ k₁ z (eP i)
    have hk₁ : ContDiff ℝ ∞ k₁ :=
      (hρ.fderiv_right (by simp)).clm_apply contDiff_const
    have hk : Continuous k := by
      exact (hk₁.continuous_fderiv (by simp)).clm_apply continuous_const
    have hkc : HasCompactSupport k := by
      change IsCompact (tsupport k)
      apply hρc.isCompact.of_isClosed_subset (isClosed_tsupport k)
      change tsupport (fun z => fderiv ℝ k₁ z (eP i)) ⊆ tsupport ρ
      exact (tsupport_fderiv_apply_subset ℝ (eP i)).trans
        (tsupport_fderiv_apply_subset ℝ (eP i))
    have hkShift : Continuous (fun y : Phase d => k (x-y)) :=
      hk.comp (continuous_const.sub continuous_id)
    have hkShiftC : HasCompactSupport (fun y : Phase d => k (x-y)) := by
      let S := (fun z : Phase d => x-z) '' tsupport k
      have hS : IsCompact S := hkc.isCompact.image (continuous_const.sub continuous_id)
      have hsupp : tsupport (fun y : Phase d => k (x-y)) ⊆ S := by
        change closure (Function.support (fun y : Phase d => k (x-y))) ⊆ S
        apply closure_minimal _ hS.isClosed
        intro y hy
        exact ⟨x-y, subset_tsupport k (Function.mem_support.mp hy), by abel⟩
      exact hS.of_isClosed_subset (isClosed_tsupport _) hsupp
    have hmul := hf.integrable_smul_left_of_hasCompactSupport hkShift hkShiftC
    have hEq (y : Phase d) :
        k (x-y) = iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i] := by
      dsimp [k, k₁]
      exact (lionsSpatialEquationIteratedFDerivTwo ρ hρ (x-y) (eP i)).symm
    apply hmul.congr
    exact Filter.Eventually.of_forall fun y => by
      change k (x-y) * f y = f y * iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i]
      rw [hEq y]
      ring
  have hsumInt : Integrable
      (fun y => f y * ∑ i : Fin d, iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i]) volume := by
    simp_rw [Finset.mul_sum]
    exact integrable_finsetSum Finset.univ (fun i hi => htermInt i)
  calc
    GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0,x) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 m x ![eP i, eP i] := by
          simpa [m, eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv m hm2 x
    _ = ∑ i : Fin d, ∫ y, f y * iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i] ∂volume := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [hiter i]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by simp_rw [hiterKernel i y]
    _ = ∫ y, f y * ∑ i : Fin d,
        iteratedFDeriv ℝ 2 ρ (x-y) ![eP i, eP i] ∂volume := by
          rw [← integral_finsetSum Finset.univ (fun i hi => htermInt i)]
          congr 1
          funext y
          rw [Finset.mul_sum]
    _ = ∫ y, f y * GKEK.lapP (fun z => ρ z.2) (0,x-y) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by simp_rw [hkernelLap y]

set_option linter.style.haveILetI false in
private theorem lionsSpatialEquationTranslateFDeriv {d : ℕ}
    (ρ : Phase d → ℝ) (hρ : ContDiff ℝ 1 ρ) (x y v : Phase d) :
    fderiv ℝ (fun z => ρ (x-z)) y v = -fderiv ℝ ρ (x-y) v := by
  haveI instCauchySpatialEquationTranslateBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchySpatialEquationTranslateContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hshift (z : Phase d) : HasFDerivAt (fun z' : Phase d => x-z')
      (-ContinuousLinearMap.id ℝ (Phase d)) z := by
    simpa using (hasFDerivAt_id z).const_sub x
  have hcomp := (hρ.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    (x := x-y) |>.comp y (hshift y)
  have hderiv := congrArg (fun L : Phase d →L[ℝ] ℝ => L v) hcomp.fderiv
  simpa [Function.comp_def, hshift y] using hderiv

private theorem lionsSpatialEquationInnerComponents {d : ℕ}
    (u v : Pos d) : inner ℝ u v = ∑ i : Fin d, u i * v i := by
  have hsum := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner u v
  calc
    inner ℝ u v = ∑ i : Fin d,
        inner ℝ u (EuclideanSpace.basisFun (Fin d) ℝ i) *
          inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i) v := hsum.symm
    _ = ∑ i : Fin d, u i * v i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_left]
      simp

private theorem lionsSpatialEquationAdjointKernelExpansion {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x y : Phase d) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z => phaseMollifier φ δ (x-z)) y =
      (∑ i : Fin d, y.p i * fderiv ℝ (phaseMollifier φ δ) (x-y)
        (Phase.mk (EuclideanSpace.single i 1) 0)) -
      (∑ i : Fin d, gradient U y.q i * fderiv ℝ (phaseMollifier φ δ) (x-y)
        (Phase.mk 0 (EuclideanSpace.single i 1))) -
      γ * (∑ i : Fin d, y.p i * fderiv ℝ (phaseMollifier φ δ) (x-y)
        (Phase.mk 0 (EuclideanSpace.single i 1))) +
      γ * (d : ℝ) * phaseMollifier φ δ (x-y) +
      γ * ε * GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0,x-y) := by
  classical
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let qdir (i : Fin d) : Phase d := Phase.mk (EuclideanSpace.single i 1) 0
  let pdir (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  let e : Phase d ≃L[ℝ] Pos d × Pos d :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hcoord (v : Pos d) : v =
      ∑ i : Fin d, v i • EuclideanSpace.single i 1 := by
    ext i
    simp [WithLp.ofLp_sum, WithLp.ofLp_smul, EuclideanSpace.single,
      PiLp.ofLp_single, Pi.single_apply, Finset.sum_apply]
  have hQ : inner ℝ y.p
      (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
      -∑ i : Fin d, y.p i * fderiv ℝ ρ (x-y) (qdir i) := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) ((hρ.comp (by fun_prop)).of_le (by norm_num))
      y y.p 0
    have hdir : Phase.mk y.p 0 = ∑ i : Fin d, y.p i • qdir i := by
      apply e.injective
      rw [map_sum]
      change (y.p, 0) =
        ∑ i : Fin d, y.p i • (EuclideanSpace.single i 1, (0 : Pos d))
      apply Prod.ext
      · simp only [Prod.fst_sum]
        change y.p = ∑ i : Fin d, y.p i • EuclideanSpace.single i 1
        exact hcoord y.p
      · simp only [Prod.snd_sum]
        simp
    have hlinear : fderiv ℝ (fun z : Phase d => ρ (x-z)) y (Phase.mk y.p 0) =
        ∑ i : Fin d, y.p i *
          fderiv ℝ (fun z : Phase d => ρ (x-z)) y (qdir i) := by
      rw [hdir, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y (Phase.mk y.p 0) =
        inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa using hs
    rw [← hsplit, hlinear, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hderiv := lionsSpatialEquationTranslateFDeriv ρ
      ((hρ.comp (by fun_prop)).of_le (by norm_num)) x y (qdir i)
    rw [hderiv]
    ring
  have hP : inner ℝ (gradient U y.q + γ • y.p)
      (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
      -∑ i : Fin d, (gradient U y.q i + γ * y.p i) *
        fderiv ℝ ρ (x-y) (pdir i) := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) ((hρ.comp (by fun_prop)).of_le (by norm_num))
      y 0 (gradient U y.q + γ • y.p)
    have hv : gradient U y.q + γ • y.p =
        ∑ i : Fin d, (gradient U y.q i + γ * y.p i) • EuclideanSpace.single i 1 := by
      simpa [smul_eq_mul] using hcoord (gradient U y.q + γ • y.p)
    have hdir : Phase.mk 0 (gradient U y.q + γ • y.p) =
        ∑ i : Fin d, (gradient U y.q i + γ * y.p i) • pdir i := by
      apply e.injective
      rw [map_sum]
      change (0, gradient U y.q + γ • y.p) =
        ∑ i : Fin d, (gradient U y.q i + γ * y.p i) •
          ((0 : Pos d), EuclideanSpace.single i 1)
      apply Prod.ext
      · simp only [Prod.fst_sum]
        simp
      · simp only [Prod.snd_sum]
        change gradient U y.q + γ • y.p = ∑ i : Fin d,
          (gradient U y.q i + γ * y.p i) • EuclideanSpace.single i 1
        exact hv
    have hlinear : fderiv ℝ (fun z : Phase d => ρ (x-z)) y
        (Phase.mk 0 (gradient U y.q + γ • y.p)) =
        ∑ i : Fin d, (gradient U y.q i + γ * y.p i) *
          fderiv ℝ (fun z : Phase d => ρ (x-z)) y (pdir i) := by
      rw [hdir, map_sum]
      simp only [map_smul, smul_eq_mul]
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y
        (Phase.mk 0 (gradient U y.q + γ • y.p)) =
        inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa using hs
    rw [← hsplit, hlinear, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have h := lionsSpatialEquationTranslateFDeriv ρ
      ((hρ.comp (by fun_prop)).of_le (by norm_num)) x y (pdir i)
    rw [h]
    ring
  have hLap : GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
      GKEK.lapP (fun z : ℝ × Phase d => ρ z.2) (0,x-y) := by
    have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
    rw [show GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 (fun z : Phase d => ρ (x-z)) y
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] by
          simpa using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv
            (fun z : Phase d => ρ (x-z)) ((hρ.comp (by fun_prop)).of_le (by norm_num)) y]
    rw [show GKEK.lapP (fun z : ℝ × Phase d => ρ z.2) (0,x-y) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 ρ (x-y)
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] by
          simpa using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv ρ hρ2 (x-y)]
    apply Finset.sum_congr rfl
    intro i hi
    let eP : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
    let k : Phase d → ℝ := fun z => fderiv ℝ ρ z eP
    have hk : ContDiff ℝ ∞ k := (hρ.fderiv_right (by simp)).clm_apply contDiff_const
    have hfirst (z : Phase d) :
        fderiv ℝ (fun w : Phase d => ρ (x-w)) z eP = -k (x-z) := by
      simpa [k] using lionsSpatialEquationTranslateFDeriv ρ
        ((hρ.comp (by fun_prop)).of_le (by norm_num)) x z eP
    have hsecond (z : Phase d) :
        fderiv ℝ (fun w : Phase d => fderiv ℝ (fun v : Phase d => ρ (x-v)) w eP)
          z eP = fderiv ℝ k (x-z) eP := by
      have hfun : (fun w : Phase d =>
          fderiv ℝ (fun v : Phase d => ρ (x-v)) w eP) = fun w => -k (x-w) := by
        funext w
        exact hfirst w
      rw [hfun]
      have htr := lionsSpatialEquationTranslateFDeriv k (hk.of_le (by norm_num)) x z eP
      have htr' : fderiv ℝ (fun w : Phase d => k (x-w)) z eP =
          -fderiv ℝ k (x-z) eP := by
        simpa using htr
      rw [show (fun w : Phase d => -k (x-w)) =
          -(fun w : Phase d => k (x-w)) by rfl, fderiv_neg]
      simp only [neg_apply]
      rw [htr']
      ring
    have hiter : iteratedFDeriv ℝ 2 (fun z : Phase d => ρ (x-z)) y ![eP,eP] =
        fderiv ℝ (fun z => fderiv ℝ (fun z => ρ (x-z)) z eP) y eP :=
      lionsSpatialEquationIteratedFDerivTwo (fun z => ρ (x-z))
        ((hρ.comp (by fun_prop)).of_le (by norm_num)) y eP
    have hiterρ : iteratedFDeriv ℝ 2 ρ (x-y) ![eP,eP] =
        fderiv ℝ k (x-y) eP := lionsSpatialEquationIteratedFDerivTwo ρ hρ (x-y) eP
    rw [hiter, hsecond, hiterρ]
  have hExpand :
      (∑ i : Fin d, (gradient U y.q i + γ * y.p i) *
        fderiv ℝ ρ (x-y) (pdir i)) =
        (∑ i : Fin d, gradient U y.q i * fderiv ℝ ρ (x-y) (pdir i)) +
          γ * (∑ i : Fin d, y.p i * fderiv ℝ ρ (x-y) (pdir i)) := by
    calc
      _ = ∑ i : Fin d, (gradient U y.q i * fderiv ℝ ρ (x-y) (pdir i) +
          γ * (y.p i * fderiv ℝ ρ (x-y) (pdir i))) := by
            apply Finset.sum_congr rfl
            intro i hi
            ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hQ, hP, hLap]
  simp only [qdir, pdir, ρ]
  rw [hExpand]
  ring

private theorem lionsSpatialEquationConvolutionContDiff {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (fun x => ∫ y, f y * k (x-y) ∂volume) := by
  have hfun : (fun x => ∫ y, f y * k (x-y) ∂volume) =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k := by
    funext x
    rfl
  rw [hfun]
  exact hkc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf hk

private theorem lionsSpatialEquationConvolutionIntegrable {d : ℕ}
    (k : Phase d → ℝ) (hk : Continuous k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (x : Phase d) :
    Integrable (fun y => f y * k (x-y)) volume := by
  let kx : Phase d → ℝ := fun y => k (x-y)
  have hkx : Continuous kx := hk.comp (continuous_const.sub continuous_id)
  have hkxc : HasCompactSupport kx := by
    let S := (fun z : Phase d => x-z) '' tsupport k
    have hS : IsCompact S := hkc.isCompact.image (continuous_const.sub continuous_id)
    have hsupp : tsupport kx ⊆ S := by
      change closure (Function.support kx) ⊆ S
      apply closure_minimal _ hS.isClosed
      intro y hy
      exact ⟨x-y, subset_tsupport k (Function.mem_support.mp hy), by abel⟩
    exact hS.of_isClosed_subset (isClosed_tsupport kx) hsupp
  have hmul := hf.integrable_smul_left_of_hasCompactSupport hkx hkxc
  apply hmul.congr
  exact Filter.Eventually.of_forall fun y => by
    change kx y * f y = f y * k (x-y)
    simp [kx, mul_comm]

private theorem lionsSpatialEquationPhaseCoordinateLocallyIntegrable {d : ℕ}
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (i : Fin d) :
    LocallyIntegrable (fun y => f y * y.p i) volume := by
  rw [← locallyIntegrableOn_univ]
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKuniv hK
  have hfK : IntegrableOn f K volume := hf.integrableOn_isCompact hK
  have hp : Continuous (fun y : Phase d => y.p) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ENNReal) (Pos d) (Pos d))
  have hc : Continuous (fun y : Phase d => y.p.ofLp i) := by
    have hPosEval : Continuous (fun p : Pos d => p.ofLp i) :=
      PiLp.continuous_apply (p := (2 : ENNReal)) (β := fun _ : Fin d => ℝ) i
    exact hPosEval.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  simpa [smul_eq_mul] using hfK.smul_continuousOn hc.continuousOn hK

private theorem lionsSpatialEquationPhaseMomentumPartialContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (i : Fin d) :
    ContDiff ℝ ∞ (GKEK.phaseMomentumPartial a i) := by
  let f : Phase d → Pos d → ℝ := fun x p => a (Phase.mk x.q p)
  have hq : ContDiff ℝ ∞ (fun z : Phase d × Pos d => z.1.q) := by
    change ContDiff ℝ ∞
      (fun z : WithLp 2 (Pos d × Pos d) × Pos d => (WithLp.ofLp z.1).1)
    exact WithLp.contDiff_ofLp.fst.comp (by fun_prop)
  have hphase : ContDiff ℝ ∞ (fun z : Phase d × Pos d => Phase.mk z.1.q z.2) := by
    have hpair : ContDiff ℝ ∞ (fun z : Phase d × Pos d => (z.1.q, z.2)) :=
      hq.prodMk contDiff_snd
    change ContDiff ℝ ∞
      (fun z : Phase d × Pos d => WithLp.toLp 2 ((WithLp.ofLp z.1).1, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := ha.comp hphase
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞
      (fun z : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z).2)
    exact WithLp.contDiff_ofLp.snd
  have hk : ContDiff ℝ ∞ (fun _ : Phase d => EuclideanSpace.single i (1 : ℝ)) :=
    contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  change ContDiff ℝ ∞ (fun x : Phase d =>
    fderiv ℝ (fun p : Pos d => a (Phase.mk x.q p)) x.p
      (EuclideanSpace.single i 1))
  simpa only [f] using hpartial

private theorem lionsSpatialEquationLapKernelContDiffCompact {d : ℕ}
    (ρ : Phase d → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hρc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (fun x => GKEK.lapP (fun z => ρ z.2) (0,x)) ∧
      HasCompactSupport (fun x => GKEK.lapP (fun z => ρ z.2) (0,x)) := by
  classical
  let D₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 ρ
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hρ2 : ContDiff ℝ 2 ρ := hρ.of_le (by norm_num)
  have hD₂ : ContDiff ℝ ∞ D₂ := by
    simpa [D₂] using hρ.iteratedFDeriv_right (i := 2) (by norm_num)
  have hD₂c : HasCompactSupport D₂ := by
    simpa [D₂] using hρc.iteratedFDeriv 2
  have hkernel (x : Phase d) : GKEK.lapP (fun z => ρ z.2) (0,x) =
      ∑ i : Fin d, D₂ x ![eP i,eP i] := by
    simpa [D₂, eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv ρ hρ2 x
  have hEval (i : Fin d) : ContDiff ℝ ∞ (fun x => D₂ x ![eP i,eP i]) := by
    let ev : (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ) →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ ![eP i,eP i]
    have hc := ev.contDiff.comp hD₂
    simpa [D₂, ev, Function.comp_def, ContinuousMultilinearMap.apply_apply] using hc
  have hcont : ContDiff ℝ ∞ (fun x => GKEK.lapP (fun z => ρ z.2) (0,x)) := by
    rw [funext hkernel]
    exact ContDiff.sum (s := Finset.univ) fun i hi => hEval i
  have hsupp : tsupport (fun x => GKEK.lapP (fun z => ρ z.2) (0,x)) ⊆ tsupport D₂ := by
    apply closure_minimal _ (isClosed_tsupport D₂)
    intro x hx
    by_contra hDx
    have hzero : D₂ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hDx).eq_of_nhds
    have hlap : GKEK.lapP (fun z => ρ z.2) (0,x) = 0 := by
      rw [hkernel x]
      simp [hzero]
    exact (Function.mem_support.mp hx) hlap
  have hcompact : HasCompactSupport (fun x => GKEK.lapP (fun z => ρ z.2) (0,x)) := by
    exact hD₂c.isCompact.of_isClosed_subset (isClosed_tsupport _) hsupp
  exact ⟨hcont,hcompact⟩

private theorem lionsSpatialEquationAdjointIntegralFormula {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (x : Phase d) :
    (∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y ∂volume) =
      (∑ i : Fin d, fderiv ℝ
        (phaseMollify φ δ (fun y => f y * y.p i)) x
        (Phase.mk (EuclideanSpace.single i 1) 0)) -
      (∑ i : Fin d, fderiv ℝ
        (phaseMollify φ δ (fun y => f y * gradient U y.q i)) x
        (Phase.mk 0 (EuclideanSpace.single i 1))) -
      γ * (∑ i : Fin d, fderiv ℝ
        (phaseMollify φ δ (fun y => f y * y.p i)) x
        (Phase.mk 0 (EuclideanSpace.single i 1))) +
      γ * (d : ℝ) * phaseMollify φ δ f x +
      γ * ε * GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0,x) := by
  classical
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let b : Fin d → Phase d → ℝ := fun i y => f y * y.p i
  let c : Fin d → Phase d → ℝ := fun i y => f y * gradient U y.q i
  let kq : Fin d → Phase d → ℝ := fun i z => fderiv ℝ ρ z
    (Phase.mk (EuclideanSpace.single i 1) 0)
  let kp : Fin d → Phase d → ℝ := fun i z => fderiv ℝ ρ z
    (Phase.mk 0 (EuclideanSpace.single i 1))
  let kl : Phase d → ℝ := fun z => GKEK.lapP (fun w => ρ w.2) (0,z)
  let Q : Phase d → ℝ := fun y => ∑ i : Fin d, b i y * kq i (x-y)
  let P : Phase d → ℝ := fun y => ∑ i : Fin d, c i y * kp i (x-y)
  let V : Phase d → ℝ := fun y => ∑ i : Fin d, b i y * kp i (x-y)
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρc : HasCompactSupport ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hb (i : Fin d) : LocallyIntegrable (b i) volume := by
    dsimp [b]
    exact lionsSpatialEquationPhaseCoordinateLocallyIntegrable f hf i
  have hc (i : Fin d) : LocallyIntegrable (c i) volume := by
    have h := (lionsForceCommutator_componentConvolution U hLip φ hφ δ f hf i).1
    simpa [c] using h
  have hkq (i : Fin d) : ContDiff ℝ ∞ (kq i) := by
    dsimp [kq]
    exact (hρ.fderiv_right (by simp)).clm_apply contDiff_const
  have hkp (i : Fin d) : ContDiff ℝ ∞ (kp i) := by
    dsimp [kp]
    exact (hρ.fderiv_right (by simp)).clm_apply contDiff_const
  have hkqc (i : Fin d) : HasCompactSupport (kq i) := by
    change IsCompact (tsupport (kq i))
    exact hρc.isCompact.of_isClosed_subset (isClosed_tsupport (kq i))
      (by
        change tsupport (fun z => fderiv ℝ ρ z
          (Phase.mk (EuclideanSpace.single i 1) 0)) ⊆ tsupport ρ
        exact tsupport_fderiv_apply_subset ℝ (Phase.mk (EuclideanSpace.single i 1) 0))
  have hkpc (i : Fin d) : HasCompactSupport (kp i) := by
    change IsCompact (tsupport (kp i))
    exact hρc.isCompact.of_isClosed_subset (isClosed_tsupport (kp i))
      (by
        change tsupport (fun z => fderiv ℝ ρ z
          (Phase.mk 0 (EuclideanSpace.single i 1))) ⊆ tsupport ρ
        exact tsupport_fderiv_apply_subset ℝ (Phase.mk 0 (EuclideanSpace.single i 1)))
  have hkl : ContDiff ℝ ∞ kl ∧ HasCompactSupport kl := by
    dsimp [kl, ρ]
    exact lionsSpatialEquationLapKernelContDiffCompact
      (phaseMollifier φ δ) hρ hρc
  have hqterm (i : Fin d) : Integrable (fun y => b i y * kq i (x-y)) volume :=
    lionsSpatialEquationConvolutionIntegrable (kq i) (hkq i).continuous (hkqc i)
      (b i) (hb i) x
  have hpterm (i : Fin d) : Integrable (fun y => c i y * kp i (x-y)) volume :=
    lionsSpatialEquationConvolutionIntegrable (kp i) (hkp i).continuous (hkpc i)
      (c i) (hc i) x
  have hvterm (i : Fin d) : Integrable (fun y => b i y * kp i (x-y)) volume :=
    lionsSpatialEquationConvolutionIntegrable (kp i) (hkp i).continuous (hkpc i)
      (b i) (hb i) x
  have hrho : Integrable (fun y => f y * ρ (x-y)) volume :=
    lionsSpatialEquationConvolutionIntegrable ρ hρ.continuous hρc f hf x
  have hlap : Integrable (fun y => f y * kl (x-y)) volume :=
    lionsSpatialEquationConvolutionIntegrable kl hkl.1.continuous hkl.2 f hf x
  have hQint : Integrable Q volume := by
    simp only [Q]
    exact integrable_finsetSum Finset.univ fun i hi => hqterm i
  have hPint : Integrable P volume := by
    simp only [P]
    exact integrable_finsetSum Finset.univ fun i hi => hpterm i
  have hVint : Integrable V volume := by
    simp only [V]
    exact integrable_finsetSum Finset.univ fun i hi => hvterm i
  have hQderiv (i : Fin d) :
      ∫ y, b i y * kq i (x-y) ∂volume =
        fderiv ℝ (phaseMollify φ δ (b i)) x
          (Phase.mk (EuclideanSpace.single i 1) 0) := by
    symm
    exact lionsSpatialEquationMollifyFDeriv φ hφ δ (b i) (hb i) x
      (Phase.mk (EuclideanSpace.single i 1) 0)
  have hPderiv (i : Fin d) :
      ∫ y, c i y * kp i (x-y) ∂volume =
        fderiv ℝ (phaseMollify φ δ (c i)) x
          (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    symm
    exact lionsSpatialEquationMollifyFDeriv φ hφ δ (c i) (hc i) x
      (Phase.mk 0 (EuclideanSpace.single i 1))
  have hVderiv (i : Fin d) :
      ∫ y, b i y * kp i (x-y) ∂volume =
        fderiv ℝ (phaseMollify φ δ (b i)) x
          (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    symm
    exact lionsSpatialEquationMollifyFDeriv φ hφ δ (b i) (hb i) x
      (Phase.mk 0 (EuclideanSpace.single i 1))
  have hKernel (y : Phase d) :
      GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun z => ρ (x-z)) y =
        (∑ i : Fin d, y.p i * kq i (x-y)) -
        (∑ i : Fin d, gradient U y.q i * kp i (x-y)) -
          γ * (∑ i : Fin d, y.p i * kp i (x-y)) +
          γ * (d : ℝ) * ρ (x-y) + γ * ε * kl (x-y) := by
    simpa [ρ, kq, kp, kl, Finset.sum_mul, Finset.mul_sum] using
      lionsSpatialEquationAdjointKernelExpansion U γ ε φ hφ δ x y
  have hpoint (y : Phase d) : f y *
      GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => ρ (x-z)) y =
      Q y - P y - γ * V y + γ * (d : ℝ) * (f y * ρ (x-y)) +
        γ * ε * (f y * kl (x-y)) := by
    have hq : f y * (∑ i : Fin d, y.p i * kq i (x-y)) =
        ∑ i : Fin d, (f y * y.p i) * kq i (x-y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hp : f y * (∑ i : Fin d, gradient U y.q i * kp i (x-y)) =
        ∑ i : Fin d, (f y * gradient U y.q i) * kp i (x-y) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    have hv : f y * (γ * (∑ i : Fin d, y.p i * kp i (x-y))) =
        γ * (∑ i : Fin d, (f y * y.p i) * kp i (x-y)) := by
      calc
        _ = γ * (f y * (∑ i : Fin d, y.p i * kp i (x-y))) := by ring
        _ = γ * (∑ i : Fin d, (f y * y.p i) * kp i (x-y)) := by
              congr 1
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro i hi
              ring
    calc
      _ = f y * (∑ i : Fin d, y.p i * kq i (x-y)) -
            f y * (∑ i : Fin d, gradient U y.q i * kp i (x-y)) -
            f y * (γ * (∑ i : Fin d, y.p i * kp i (x-y))) +
            f y * (γ * (d : ℝ) * ρ (x-y)) +
            f y * (γ * ε * kl (x-y)) := by rw [hKernel y]; ring
      _ = (∑ i : Fin d, (f y * y.p i) * kq i (x-y)) -
            (∑ i : Fin d, (f y * gradient U y.q i) * kp i (x-y)) -
            γ * (∑ i : Fin d, (f y * y.p i) * kp i (x-y)) +
            γ * (d : ℝ) * (f y * ρ (x-y)) +
            γ * ε * (f y * kl (x-y)) := by rw [hq, hp, hv]; ring
      _ = Q y - P y - γ * V y + γ * (d : ℝ) * (f y * ρ (x-y)) +
            γ * ε * (f y * kl (x-y)) := by simp [Q, P, V, b, c]
  have hRhsInt : Integrable
      (fun y => Q y - P y - γ * V y + γ * (d : ℝ) * (f y * ρ (x-y)) +
        γ * ε * (f y * kl (x-y))) volume := by
    exact (((hQint.sub hPint).sub (hVint.const_mul γ)).add
      (hrho.const_mul (γ * (d : ℝ)))).add (hlap.const_mul (γ * ε))
  let A : Phase d → ℝ := fun y => Q y - P y - γ * V y
  let B : Phase d → ℝ := fun y => γ * (d : ℝ) * (f y * ρ (x-y))
  let C : Phase d → ℝ := fun y => γ * ε * (f y * kl (x-y))
  have hAint : Integrable A volume := (hQint.sub hPint).sub (hVint.const_mul γ)
  have hBint : Integrable B volume := hrho.const_mul (γ * (d : ℝ))
  have hCint : Integrable C volume := hlap.const_mul (γ * ε)
  have hsplit :
      (∫ y, Q y - P y - γ * V y + γ * (d : ℝ) * (f y * ρ (x-y)) +
        γ * ε * (f y * kl (x-y)) ∂volume) =
      (∫ y, Q y ∂volume) - (∫ y, P y ∂volume) -
        γ * (∫ y, V y ∂volume) +
        γ * (d : ℝ) * (∫ y, f y * ρ (x-y) ∂volume) +
        γ * ε * (∫ y, f y * kl (x-y) ∂volume) := by
    calc
      _ = (∫ y, A y ∂volume) + (∫ y, B y ∂volume) +
          (∫ y, C y ∂volume) := by
            change (∫ y, (A y + B y) + C y ∂volume) = _
            calc
              _ = (∫ y, A y + B y ∂volume) + (∫ y, C y ∂volume) :=
                integral_add (hAint.add hBint) hCint
              _ = _ := by rw [integral_add hAint hBint]
      _ = _ := by
        rw [show (∫ y, A y ∂volume) =
            (∫ y, Q y ∂volume) - (∫ y, P y ∂volume) -
              γ * (∫ y, V y ∂volume) by
              dsimp [A]
              calc
                _ = (∫ y, Q y - P y ∂volume) -
                    (∫ y, γ * V y ∂volume) :=
                      integral_sub (hQint.sub hPint) (hVint.const_mul γ)
                _ = _ := by
                      rw [integral_sub hQint hPint, integral_const_mul],
          show (∫ y, B y ∂volume) =
            γ * (d : ℝ) * (∫ y, f y * ρ (x-y) ∂volume) by
              dsimp [B]
              rw [integral_const_mul],
          show (∫ y, C y ∂volume) =
            γ * ε * (∫ y, f y * kl (x-y) ∂volume) by
              dsimp [C]
              rw [integral_const_mul]]
  have hQsum : ∫ y, Q y ∂volume =
      ∑ i : Fin d, ∫ y, b i y * kq i (x-y) ∂volume := by
    simp only [Q]
    exact integral_finsetSum Finset.univ fun i hi => hqterm i
  have hPsum : ∫ y, P y ∂volume =
      ∑ i : Fin d, ∫ y, c i y * kp i (x-y) ∂volume := by
    simp only [P]
    exact integral_finsetSum Finset.univ fun i hi => hpterm i
  have hVsum : ∫ y, V y ∂volume =
      ∑ i : Fin d, ∫ y, b i y * kp i (x-y) ∂volume := by
    simp only [V]
    exact integral_finsetSum Finset.univ fun i hi => hvterm i
  have hLapIntegral :
      (∫ y, f y * kl (x-y) ∂volume) =
        GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0,x) := by
    dsimp [kl, ρ]
    exact (lionsSpatialEquationLapPPhaseMollify φ hφ δ f hf x).symm
  calc
    _ = ∫ y, Q y - P y - γ * V y + γ * (d : ℝ) * (f y * ρ (x-y)) +
          γ * ε * (f y * kl (x-y)) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall hpoint
    _ = _ := by
      rw [hsplit, hQsum, hPsum, hVsum]
      simp_rw [hQderiv, hPderiv, hVderiv]
      rw [show (∫ y, f y * ρ (x-y) ∂volume) = phaseMollify φ δ f x by rfl,
        hLapIntegral]

private theorem lionsSpatialEquationGradientCoordinate {d : ℕ}
    (g : Pos d → ℝ) (x : Pos d) (i : Fin d) :
    fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) = gradient g x i := by
  calc
    fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ)) =
        inner ℝ (gradient g x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := g) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient g x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem lionsSpatialEquationPositionPartialContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (i : Fin d) :
    ContDiff ℝ ∞ (fun x : Phase d =>
      fderiv ℝ (fun q : Pos d => a (Phase.mk q x.p)) x.q
        (EuclideanSpace.single i 1)) := by
  let F : Phase d → Pos d → ℝ := fun x q => a (Phase.mk q x.p)
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞ (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact WithLp.contDiff_ofLp.snd
  have hq : ContDiff ℝ ∞ (fun x : Phase d => x.q) := by
    change ContDiff ℝ ∞ (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    exact WithLp.contDiff_ofLp.fst
  have hphase : ContDiff ℝ ∞ (fun z : Phase d × Pos d => Phase.mk z.2 z.1.p) := by
    change ContDiff ℝ ∞ (fun z : Phase d × Pos d =>
      WithLp.toLp 2 (z.2, (WithLp.ofLp z.1).2))
    exact WithLp.contDiff_toLp.comp ((contDiff_snd).prodMk (hp.comp contDiff_fst))
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := ha.comp hphase
  have hk : ContDiff ℝ ∞ (fun _ : Phase d =>
      EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  exact hjoint.fderiv_apply hq hk (by simp)

private theorem lionsSpatialEquationGradQContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x : Phase d => GKEK.gradQ (fun z => a z.2) (0,x)) := by
  apply (contDiff_piLp (2 : ENNReal)).2
  intro i
  let qpartial : Phase d → ℝ := fun x =>
    fderiv ℝ (fun q : Pos d => a (Phase.mk q x.p)) x.q
      (EuclideanSpace.single i 1)
  have heq : qpartial = fun x => GKEK.gradQ (fun z : ℝ × Phase d => a z.2)
      (0,x) i := by
    funext x
    dsimp [qpartial, GKEK.gradQ]
    exact lionsSpatialEquationGradientCoordinate
      (fun q => a (Phase.mk q x.p)) x.q i
  rw [← heq]
  exact lionsSpatialEquationPositionPartialContDiff a ha i

private theorem lionsSpatialEquationGradPContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x : Phase d => GKEK.gradP (fun z => a z.2) (0,x)) := by
  apply (contDiff_piLp (2 : ENNReal)).2
  intro i
  have heq : (fun x : Phase d => GKEK.gradP (fun z : ℝ × Phase d => a z.2)
      (0,x) i) = fun x => GKEK.phaseMomentumPartial a i x := by
    funext x
    dsimp [GKEK.gradP, GKEK.phaseMomentumPartial]
    exact (lionsSpatialEquationGradientCoordinate
      (fun p => a (Phase.mk x.q p)) x.p i).symm
  rw [heq]
  exact lionsSpatialEquationPhaseMomentumPartialContDiff a ha i

private theorem lionsSpatialEquationLapPContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x : Phase d => GKEK.lapP (fun z => a z.2) (0,x)) := by
  classical
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hsum (x : Phase d) :
      Δ (fun p : Pos d => a (Phase.mk x.q p)) x.p =
        ∑ i : Fin d, fderiv ℝ
          (fun p : Pos d => fderiv ℝ (fun p' => a (Phase.mk x.q p')) p
            (EuclideanSpace.single i 1)) x.p (EuclideanSpace.single i 1) := by
    let fₓ : Pos d → ℝ := fun p => a (Phase.mk x.q p)
    have hfₓ : ContDiff ℝ ∞ fₓ := ha.comp (by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (x.q,p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
    have hsum' : Δ fₓ x.p = ∑ i : Fin d,
        fderiv ℝ (fun p => fderiv ℝ fₓ p (EuclideanSpace.single i 1)) x.p
          (EuclideanSpace.single i 1) := by
      rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis fₓ
        (EuclideanSpace.basisFun (Fin d) ℝ)]
      simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
      apply Finset.sum_congr rfl
      intro i hi
      have hfd : DifferentiableAt ℝ (fderiv ℝ fₓ) x.p :=
        (contDiff_infty_iff_fderiv.mp hfₓ).2.differentiable (by simp) x.p
      rw [fderiv_clm_apply hfd (differentiableAt_const _)]
      simp
    simpa [fₓ] using hsum'
  have hpartial (x : Phase d) (i : Fin d) :
      GKEK.phaseMomentumPartial (fun y => GKEK.phaseMomentumPartial a i y) i x =
        fderiv ℝ (fun p : Pos d => fderiv ℝ
          (fun p' => a (Phase.mk x.q p')) p (EuclideanSpace.single i 1)) x.p
            (EuclideanSpace.single i 1) := by
    rfl
  have hpoint (x : Phase d) : GKEK.lapP (fun z => a z.2) (0,x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial (fun y => GKEK.phaseMomentumPartial a i y) i x := by
    unfold GKEK.lapP
    change Δ (fun p : Pos d => a (Phase.mk x.q p)) x.p = _
    rw [hsum x]
    apply Finset.sum_congr rfl
    intro i hi
    exact (hpartial x i).symm
  rw [show (fun x : Phase d => GKEK.lapP (fun z => a z.2) (0,x)) =
      fun x => ∑ i : Fin d,
        GKEK.phaseMomentumPartial (fun y => GKEK.phaseMomentumPartial a i y) i x
      from funext hpoint]
  exact ContDiff.sum (s := Finset.univ) fun i hi =>
    lionsSpatialEquationPhaseMomentumPartialContDiff
      (GKEK.phaseMomentumPartial a i) (lionsSpatialEquationPhaseMomentumPartialContDiff a ha i) i

private theorem lionsSpatialEquationForceDivContDiff {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (fun x : Phase d =>
      GKEK.generator U γ ε (fun z => phaseMollify φ δ f z.2) (0,x) +
        momentumDivergence (fun z => forceCommutator U φ δ
          (fun y => f y.2) z.1 z.2) (0,x)) := by
  classical
  let a : Phase d → ℝ := phaseMollify φ δ f
  let A : ℝ × Phase d → ℝ := fun z => a z.2
  let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ
    (fun y => f y.2) z.1 z.2
  let H : Fin d → Phase d → ℝ := fun i y => f y * gradient U y.q i
  let Hi : Fin d → Phase d → ℝ := fun i => phaseMollify φ δ (H i)
  have ha : ContDiff ℝ ∞ a := lionsSpatialEquationPhaseMollifyContDiff φ hφ δ f hf
  have hA : A = fun z => a z.2 := rfl
  have hHi : ∀ i, ContDiff ℝ ∞ (Hi i) := by
    intro i
    have hlocal : LocallyIntegrable (H i) volume := by
      dsimp [H]
      exact (lionsForceCommutator_componentConvolution U hLip φ hφ δ f hf i).1
    dsimp [Hi]
    exact lionsSpatialEquationPhaseMollifyContDiff φ hφ δ (H i) hlocal
  have hforceFormula (i : Fin d) (x : Phase d) :
      F (0,x) i = a x * gradient U x.q i - Hi i x := by
    have h := (lionsForceCommutator_componentConvolution U hLip φ hφ δ f hf i).2 x
    change forceCommutator U φ δ (fun y : ℝ × Phase d => f y.2) 0 x i = _
    simpa [F, a, Hi, H, spacetimePhaseMollify] using h
  have hderiv (i : Fin d) (x : Phase d) :
      GKEK.phaseMomentumPartial (fun y => F (0,y) i) i x =
        gradient U x.q i * GKEK.phaseMomentumPartial a i x -
          GKEK.phaseMomentumPartial (Hi i) i x := by
    let u : Pos d → ℝ := fun p => F (0,Phase.mk x.q p) i
    let a' : Pos d → ℝ := fun p => a (Phase.mk x.q p)
    let h' : Pos d → ℝ := fun p => Hi i (Phase.mk x.q p)
    have heq : u = fun p => a' p * gradient U x.q i - h' p := by
      funext p
      exact hforceFormula i (Phase.mk x.q p)
    have hfd := congrArg
      (fun g : Pos d → ℝ => fderiv ℝ g x.p (EuclideanSpace.single i 1)) heq
    have ha' : DifferentiableAt ℝ a' x.p :=
      ((ha.comp (by
        change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p)
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
          (by norm_num)).differentiableAt
    have hh' : DifferentiableAt ℝ h' x.p :=
      ((hHi i).comp (by
        change ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p)
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))).differentiable
          (by norm_num) x.p
    change fderiv ℝ u x.p (EuclideanSpace.single i 1) = _
    rw [hfd]
    change fderiv ℝ ((fun p : Pos d => a' p * gradient U x.q i) - h') x.p
        (EuclideanSpace.single i 1) = _
    rw [fderiv_sub (ha'.mul_const _) hh', fderiv_mul_const ha' _]
    simp only [sub_apply, smul_apply, smul_eq_mul, GKEK.phaseMomentumPartial, a', h']
  have hdiv (x : Phase d) :
      momentumDivergence F (0,x) =
        inner ℝ (gradient U x.q) (GKEK.gradP A (0,x)) -
          ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x := by
    rw [momentumDivergence]
    simp_rw [hderiv]
    have hgrad (i : Fin d) :
        (GKEK.gradP A (0,x)) i = GKEK.phaseMomentumPartial a i x := by
      dsimp [GKEK.gradP, GKEK.phaseMomentumPartial]
      exact (lionsSpatialEquationGradientCoordinate
        (fun p => a (Phase.mk x.q p)) x.p i).symm
    rw [Finset.sum_sub_distrib]
    congr 1
    rw [lionsSpatialEquationInnerComponents]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hgrad i]
  have hq : ContDiff ℝ ∞ (fun x : Phase d => GKEK.gradQ A (0,x)) := by
    simpa [A] using lionsSpatialEquationGradQContDiff a ha
  have hp : ContDiff ℝ ∞ (fun x : Phase d => GKEK.gradP A (0,x)) := by
    simpa [A] using lionsSpatialEquationGradPContDiff a ha
  have hlap : ContDiff ℝ ∞ (fun x : Phase d => GKEK.lapP A (0,x)) := by
    simpa [A] using lionsSpatialEquationLapPContDiff a ha
  have hsumSmooth : ContDiff ℝ ∞ (fun x : Phase d =>
      ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x) :=
    ContDiff.sum (s := Finset.univ) fun i hi =>
      lionsSpatialEquationPhaseMomentumPartialContDiff (Hi i) (hHi i) i
  have hphaseP : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞ (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact WithLp.contDiff_ofLp.snd
  have h1 : ContDiff ℝ ∞ (fun x : Phase d => inner ℝ x.p (GKEK.gradQ A (0,x))) :=
    ContDiff.inner ℝ hphaseP hq
  have h2 : ContDiff ℝ ∞ (fun x : Phase d =>
      inner ℝ (γ • x.p) (GKEK.gradP A (0,x))) :=
    ContDiff.inner ℝ (ContDiff.const_smul γ hphaseP) hp
  have h3 : ContDiff ℝ ∞ (fun x : Phase d => γ * ε * GKEK.lapP A (0,x)) :=
    ContDiff.const_smul (γ * ε) hlap
  have hres : ContDiff ℝ ∞ (fun x : Phase d =>
      inner ℝ x.p (GKEK.gradQ A (0,x)) -
        inner ℝ (γ • x.p) (GKEK.gradP A (0,x)) +
        γ * ε * GKEK.lapP A (0,x) -
          ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x) :=
    ((h1.sub h2).add h3).sub hsumSmooth
  have hEq (x : Phase d) :
      GKEK.generator U γ ε A (0,x) + momentumDivergence F (0,x) =
        inner ℝ x.p (GKEK.gradQ A (0,x)) -
          inner ℝ (γ • x.p) (GKEK.gradP A (0,x)) +
          γ * ε * GKEK.lapP A (0,x) -
            ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x := by
    rw [GKEK.generator, hdiv]
    simp only [inner_add_left, real_inner_smul_left]
    ring
  have hfun : (fun x : Phase d =>
      GKEK.generator U γ ε A (0,x) + momentumDivergence F (0,x)) =
      fun x => inner ℝ x.p (GKEK.gradQ A (0,x)) -
        inner ℝ (γ • x.p) (GKEK.gradP A (0,x)) +
        γ * ε * GKEK.lapP A (0,x) -
          ∑ i : Fin d, GKEK.phaseMomentumPartial (Hi i) i x := by
    funext x
    exact hEq x
  change ContDiff ℝ ∞ (fun x : Phase d =>
    GKEK.generator U γ ε A (0,x) + momentumDivergence F (0,x))
  rw [hfun]
  exact hres

private theorem lionsSpatialEquationCommutatorKernelContDiff {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (commutatorKernel .forward γ φ δ) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hgrad : ContDiff ℝ ∞ (gradient ρ) := hρ.gradient_right (by simp)
  have hp : ContDiff ℝ ∞ (fun x : Phase d => x.p) := by
    change ContDiff ℝ ∞ ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact contDiff_snd.comp WithLp.contDiff_ofLp
  have hlin : ContDiff ℝ ∞ (linearDriftDerivative (d := d) .forward γ) := by
    change ContDiff ℝ ∞ (fun x : Phase d => WithLp.toLp 2 (x.p, -γ • x.p))
    exact WithLp.contDiff_toLp.comp (hp.prodMk (ContDiff.const_smul _ hp))
  unfold commutatorKernel linearDriftDerivative
  have hfirst : ContDiff ℝ ∞ (fun x : Phase d =>
      inner ℝ (linearDrift .forward γ x) (gradient ρ x)) :=
    ContDiff.inner ℝ hlin hgrad
  simpa [ρ] using hfirst.sub (contDiff_const.mul hρ)

private theorem lionsSpatialEquationCommutatorKernelSupport {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    tsupport (commutatorKernel .forward γ φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hsupport : tsupport (commutatorKernel .forward γ φ δ) ⊆ tsupport ρ := by
    change closure (Function.support (commutatorKernel .forward γ φ δ)) ⊆ tsupport ρ
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro x hx
    by_contra hnot
    have hρzero : ρ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
    have hderiv : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hgradzero : gradient ρ x = 0 := by simp [gradient, hderiv]
    have hkernel : commutatorKernel .forward γ φ δ x = 0 := by
      simp [commutatorKernel, linearDriftDerivative, ρ, hρzero, hgradzero]
    exact (Function.mem_support.mp hx) hkernel
  exact hsupport.trans (phaseMollifier_isPhaseTest_and_support φ hφ δ |>.2.1)

private theorem lionsSpatialEquationCommutatorKernelCompactSupport {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    HasCompactSupport (commutatorKernel .forward γ φ δ) := by
  change IsCompact (tsupport (commutatorKernel .forward γ φ δ))
  exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
    (isClosed_tsupport _) (lionsSpatialEquationCommutatorKernelSupport γ φ hφ δ)

private theorem lionsSpatialEquationCommutatorKernelEven {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    commutatorKernel .forward γ φ δ (-x) = commutatorKernel .forward γ φ δ x := by
  have heven (z : Phase d) : phaseMollifier φ δ (-z) = phaseMollifier φ δ z := by
    simp [phaseMollifier, hφ.2.2.1]
  have hgrad : gradient (phaseMollifier φ δ) (-x) =
      -gradient (phaseMollifier φ δ) x := by
    have hnegComp (f : Phase d → ℝ) (y : Phase d) :
        gradient (fun z => f (-z)) y = -gradient f (-y) := by
      have hfun : (fun z : Phase d => f (-z)) = fun z => f ((-1 : ℝ) • z) := by
        funext z
        simp
      rw [hfun, gradient, gradient, fderiv_comp_smul]
      simp
    have hfun : (fun y : Phase d => phaseMollifier φ δ (-y)) =
        phaseMollifier φ δ := funext heven
    have h := hnegComp (phaseMollifier φ δ) x
    rw [hfun] at h
    simpa using (congrArg Neg.neg h).symm
  change inner ℝ (linearDrift .forward γ (-x))
      (gradient (phaseMollifier φ δ) (-x)) - γ * (d : ℝ) *
        phaseMollifier φ δ (-x) =
    inner ℝ (linearDrift .forward γ x) (gradient (phaseMollifier φ δ) x) -
      γ * (d : ℝ) * phaseMollifier φ δ x
  have hlin : linearDrift .forward γ (-x) = -linearDrift .forward γ x := by
    apply WithLp.ofLp_injective
    simp [linearDrift, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_neg, smul_neg]
  rw [hlin, hgrad, heven]
  simp

private theorem lionsSpatialEquationCommutatorKernelConvolution {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ)
    (hf : Integrable f volume) (x : Phase d) :
    commutator (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0 x =
      ∫ y, f y * commutatorKernel .forward γ φ δ (x-y) ∂volume := by
  let k : Phase d → ℝ := commutatorKernel .forward γ φ δ
  have hkcont : Continuous k := lionsSpatialEquationCommutatorKernelContDiff γ φ hφ δ |>.continuous
  have hkcompact : HasCompactSupport k :=
    lionsSpatialEquationCommutatorKernelCompactSupport γ φ hφ δ
  have hkmean : ∫ y, k y ∂volume = 0 := lionsSpatialEquationKernelMeanZero γ φ hφ δ
  obtain ⟨Ck, hCk⟩ := hkcont.bounded_above_of_compact_support hkcompact
  have hfirst : Integrable (fun y => f y * k (x-y)) volume := by
    apply (hf.norm.const_mul Ck).mono'
    · exact hf.aestronglyMeasurable.mul
        (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_eq_abs]
      calc
        |f y * k (x-y)| = |f y| * |k (x-y)| := abs_mul _ _
        _ ≤ |f y| * Ck := by gcongr; exact hCk (x-y)
        _ = Ck * ‖f y‖ := by rw [← Real.norm_eq_abs]; ring
  have hshiftint : Integrable (fun y : Phase d => k (x-y)) volume := by
    have hone : LocallyIntegrable (fun _ : Phase d => (1 : ℝ)) volume :=
      continuous_const.locallyIntegrable
    have h := lionsSpatialEquationConvolutionIntegrable k hkcont hkcompact
      (fun _ => 1) hone x
    simpa using h
  have hsecond : Integrable (fun y => f x * k (x-y)) volume := hshiftint.const_mul (f x)
  have hshift : ∫ y, k (x-y) ∂volume = ∫ y, k y ∂volume := by
    calc
      ∫ y, k (x-y) ∂volume = ∫ y, k (y-x) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        calc
          k (x-y) = k (-(y-x)) := congrArg k (by abel)
          _ = k (y-x) := by
            simpa [k] using lionsSpatialEquationCommutatorKernelEven γ φ hφ δ (y-x)
      _ = ∫ y, k y ∂volume := integral_sub_right_eq_self k x
  have hsplit (y : Phase d) :
      (f y - f x) * k (x-y) = f y * k (x-y) - f x * k (x-y) := by ring
  change (∫ y, (f y - f x) * k (x-y) ∂volume) =
    ∫ y, f y * commutatorKernel .forward γ φ δ (x-y) ∂volume
  calc
    (∫ y, (f y - f x) * k (x-y) ∂volume) =
        ∫ y, (f y * k (x-y) - f x * k (x-y)) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hsplit
    _ = ∫ y, f y * k (x-y) ∂volume - ∫ y, f x * k (x-y) ∂volume :=
      integral_sub hfirst hsecond
    _ = ∫ y, f y * k (x-y) ∂volume := by
      rw [integral_const_mul, hshift, hkmean]
      ring

private theorem lionsSpatialEquationCommutatorContDiff {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ)
    (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (commutator (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0) := by
  have hkcontDiff := lionsSpatialEquationCommutatorKernelContDiff γ φ hφ δ
  have hkcompact := lionsSpatialEquationCommutatorKernelCompactSupport γ φ hφ δ
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let B : Set (Phase d) := Metric.closedBall x (δ.1 + 1)
  let fB : Phase d → ℝ := B.indicator f
  have hB : IsCompact B := isCompact_closedBall _ _
  have hfBlocal : IntegrableOn f B volume := (locallyIntegrable_iff.mp hf) B hB
  have hfB : Integrable fB volume :=
    (integrable_indicator_iff hB.measurableSet).2 hfBlocal
  have hconv : ContDiff ℝ ∞
      (fun x' => ∫ y, fB y * commutatorKernel .forward γ φ δ (x'-y) ∂volume) := by
    exact lionsSpatialEquationConvolutionContDiff
      (commutatorKernel .forward γ φ δ) hkcontDiff hkcompact fB hfB.locallyIntegrable
  have hlocalEq :
      (fun x' => commutator (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0 x') =ᶠ[𝓝 x]
      (fun x' => ∫ y, fB y * commutatorKernel .forward γ φ δ (x'-y) ∂volume) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with x' hx'
    have hxB : x' ∈ B := by
      have hdist : dist x' x < 1 := Metric.mem_ball.mp hx'
      change dist x' x ≤ δ.1 + 1
      exact hdist.le.trans (by linarith [δ.2])
    rw [← lionsSpatialEquationCommutatorKernelConvolution γ φ hφ δ fB hfB x']
    unfold commutator
    apply integral_congr_ae
    filter_upwards with y
    by_cases hyB : y ∈ B
    · simp [fB, hxB, hyB]
    · have hkernelzero : commutatorKernel .forward γ φ δ (x'-y) = 0 := by
        by_contra hne
        have hmem : x'-y ∈ Metric.closedBall (0 : Phase d) δ.1 :=
          lionsSpatialEquationCommutatorKernelSupport γ φ hφ δ (subset_tsupport _ hne)
        apply hyB
        rw [Metric.mem_closedBall]
        calc
          dist y x ≤ dist y x' + dist x' x := dist_triangle y x' x
          _ = dist x' y + dist x' x := by rw [dist_comm]
          _ ≤ δ.1 + 1 := by
            have hxy := Metric.mem_closedBall.mp hmem
            have hdist : dist x' y = dist (x'-y) 0 := by
              simp only [dist_eq_norm, sub_zero]
            have hx'x : dist x' x < 1 := Metric.mem_ball.mp hx'
            rw [← hdist] at hxy
            linarith
      simp [fB, hxB, hyB, hkernelzero]
  exact hconv.contDiffAt.congr_of_eventuallyEq hlocalEq

private theorem lionsSpatialEquationAdjointIntegralContDiff {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (fun x => ∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y ∂volume) := by
  let b : Fin d → Phase d → ℝ := fun i y => f y * y.p i
  let c : Fin d → Phase d → ℝ := fun i y => f y * gradient U y.q i
  let B : Fin d → Phase d → ℝ := fun i => phaseMollify φ δ (b i)
  let C : Fin d → Phase d → ℝ := fun i => phaseMollify φ δ (c i)
  let a : Phase d → ℝ := phaseMollify φ δ f
  have hb (i : Fin d) : LocallyIntegrable (b i) volume := by
    dsimp [b]
    exact lionsSpatialEquationPhaseCoordinateLocallyIntegrable f hf i
  have hc (i : Fin d) : LocallyIntegrable (c i) volume := by
    dsimp [c]
    exact (lionsForceCommutator_componentConvolution U hLip φ hφ δ f hf i).1
  have hB (i : Fin d) : ContDiff ℝ ∞ (B i) := by
    dsimp [B]
    exact lionsSpatialEquationPhaseMollifyContDiff φ hφ δ (b i) (hb i)
  have hC (i : Fin d) : ContDiff ℝ ∞ (C i) := by
    dsimp [C]
    exact lionsSpatialEquationPhaseMollifyContDiff φ hφ δ (c i) (hc i)
  have ha : ContDiff ℝ ∞ a := by
    dsimp [a]
    exact lionsSpatialEquationPhaseMollifyContDiff φ hφ δ f hf
  have hq (i : Fin d) : ContDiff ℝ ∞ (fun x =>
      fderiv ℝ (B i) x (Phase.mk (EuclideanSpace.single i 1) 0)) := by
    exact (hB i).fderiv_right (by simp) |>.clm_apply contDiff_const
  have hp (i : Fin d) : ContDiff ℝ ∞ (fun x =>
      fderiv ℝ (C i) x (Phase.mk 0 (EuclideanSpace.single i 1))) := by
    exact (hC i).fderiv_right (by simp) |>.clm_apply contDiff_const
  have hv (i : Fin d) : ContDiff ℝ ∞ (fun x =>
      fderiv ℝ (B i) x (Phase.mk 0 (EuclideanSpace.single i 1))) := by
    exact (hB i).fderiv_right (by simp) |>.clm_apply contDiff_const
  have hQ : ContDiff ℝ ∞ (fun x => ∑ i : Fin d,
      fderiv ℝ (B i) x (Phase.mk (EuclideanSpace.single i 1) 0)) :=
    ContDiff.sum (s := Finset.univ) fun i hi => hq i
  have hP : ContDiff ℝ ∞ (fun x => ∑ i : Fin d,
      fderiv ℝ (C i) x (Phase.mk 0 (EuclideanSpace.single i 1))) :=
    ContDiff.sum (s := Finset.univ) fun i hi => hp i
  have hV : ContDiff ℝ ∞ (fun x => ∑ i : Fin d,
      fderiv ℝ (B i) x (Phase.mk 0 (EuclideanSpace.single i 1))) :=
    ContDiff.sum (s := Finset.univ) fun i hi => hv i
  have hLap : ContDiff ℝ ∞ (fun x => GKEK.lapP (fun z => a z.2) (0,x)) :=
    lionsSpatialEquationLapPContDiff a ha
  have hformula (x : Phase d) :=
    lionsSpatialEquationAdjointIntegralFormula U γ ε hLip φ hφ δ f hf x
  have hfun : (fun x => ∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y ∂volume) =
      fun x => (∑ i : Fin d, fderiv ℝ (B i) x
          (Phase.mk (EuclideanSpace.single i 1) 0)) -
        (∑ i : Fin d, fderiv ℝ (C i) x
          (Phase.mk 0 (EuclideanSpace.single i 1)))-
        γ * (∑ i : Fin d, fderiv ℝ (B i) x
          (Phase.mk 0 (EuclideanSpace.single i 1))) +
        γ * (d : ℝ) * a x + γ * ε * GKEK.lapP (fun z => a z.2) (0,x) := by
    funext x
    simpa [B, C, a, b, c] using hformula x
  rw [hfun]
  have haTerm : ContDiff ℝ ∞ (fun x => γ * (d : ℝ) * a x) := by
    simpa [smul_eq_mul] using ContDiff.const_smul (γ * (d : ℝ)) ha
  have hLapTerm : ContDiff ℝ ∞ (fun x => γ * ε * GKEK.lapP (fun z => a z.2) (0,x)) :=
    ContDiff.const_smul (γ * ε) hLap
  have hVscaled : ContDiff ℝ ∞ (fun x => γ *
      (∑ i : Fin d, fderiv ℝ (B i) x (Phase.mk 0 (EuclideanSpace.single i 1)))) := by
    simpa [smul_eq_mul] using ContDiff.const_smul γ hV
  exact ((((hQ.sub hP).sub hVscaled).add haTerm).add hLapTerm)

private theorem lionsSpatialEquationGradientComponentLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (i : Fin d) :
    LocallyIntegrable (fun x : Phase d => gradient U x.q i) volume := by
  have hOne : LocallyIntegrable (fun _ : Phase d => (1 : ℝ)) volume :=
    continuous_const.locallyIntegrable
  have h := (lionsForceCommutator_componentConvolution U hLip φ hφ δ
    (fun _ : Phase d => 1) hOne i).1
  simpa using h

private theorem lionsSpatialEquationSliceGenTestIntegrable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    Integrable (fun x => ψ x * GKEK.generator U γ ε
      (fun z => phaseMollify φ δ f z.2) (0,x)) volume := by
  let a : Phase d → ℝ := phaseMollify φ δ f
  let A : ℝ × Phase d → ℝ := fun z => a z.2
  have ha : ContDiff ℝ ∞ a := lionsSpatialEquationPhaseMollifyContDiff φ hφ δ f hf
  have hq : ContDiff ℝ ∞ (fun x : Phase d => GKEK.gradQ A (0,x)) := by
    simpa [A] using lionsSpatialEquationGradQContDiff a ha
  have hp : ContDiff ℝ ∞ (fun x : Phase d => GKEK.gradP A (0,x)) := by
    simpa [A] using lionsSpatialEquationGradPContDiff a ha
  have hlap : ContDiff ℝ ∞ (fun x : Phase d => GKEK.lapP A (0,x)) := by
    simpa [A] using lionsSpatialEquationLapPContDiff a ha
  have hphaseP : Continuous (fun x : Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hqcont : Continuous (fun x : Phase d => GKEK.gradQ A (0,x)) := hq.continuous
  have hpcont : Continuous (fun x : Phase d => GKEK.gradP A (0,x)) := hp.continuous
  have hlapcont : Continuous (fun x : Phase d => GKEK.lapP A (0,x)) := hlap.continuous
  have hQ : Integrable (fun x : Phase d => ψ x *
      inner ℝ x.p (GKEK.gradQ A (0,x))) volume := by
    exact (hψ.1.continuous.mul
      (continuous_inner.comp (hphaseP.prodMk hqcont))).integrable_of_hasCompactSupport
        hψ.2.mul_right
  have hF : Integrable (fun x : Phase d => ψ x *
      inner ℝ (γ • x.p) (GKEK.gradP A (0,x))) volume := by
    exact (hψ.1.continuous.mul (continuous_inner.comp
      ((hphaseP.const_smul γ).prodMk hpcont))).integrable_of_hasCompactSupport
        hψ.2.mul_right
  have hL : Integrable (fun x : Phase d => ψ x *
      (γ * ε * GKEK.lapP A (0,x))) volume := by
    exact (hψ.1.continuous.mul
      ((continuous_const.mul continuous_const).mul hlapcont)).integrable_of_hasCompactSupport
        hψ.2.mul_right
  have hGradU (i : Fin d) :
      LocallyIntegrable (fun x : Phase d => gradient U x.q i) volume :=
    lionsSpatialEquationGradientComponentLocallyIntegrable U hLip φ hφ δ i
  have hUterm (i : Fin d) : Integrable (fun x : Phase d =>
      ψ x * gradient U x.q i * GKEK.gradP A (0,x) i) volume := by
    have hpcoord : Continuous (fun x : Phase d => GKEK.gradP A (0,x) i) := by
      exact (PiLp.continuous_apply (p := (2 : ENNReal))
        (β := fun _ : Fin d => ℝ) i).comp hpcont
    have hc : Continuous (fun x : Phase d => ψ x * GKEK.gradP A (0,x) i) := by
      exact hψ.1.continuous.mul hpcoord
    have hci : HasCompactSupport (fun x : Phase d => ψ x * GKEK.gradP A (0,x) i) :=
      hψ.2.mul_right
    have hmul := (hGradU i).integrable_smul_left_of_hasCompactSupport hc hci
    apply hmul.congr
    filter_upwards with x
    ring
  have hU : Integrable (fun x : Phase d => ψ x *
      inner ℝ (gradient U x.q) (GKEK.gradP A (0,x))) volume := by
    have hsum : Integrable (fun x : Phase d =>
        ∑ i : Fin d, ψ x * gradient U x.q i * GKEK.gradP A (0,x) i) volume :=
      integrable_finsetSum Finset.univ fun i hi => hUterm i
    apply hsum.congr
    filter_upwards with x
    rw [lionsSpatialEquationInnerComponents]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hparts : Integrable (fun x : Phase d => ψ x *
      (inner ℝ x.p (GKEK.gradQ A (0,x)) -
        inner ℝ (gradient U x.q) (GKEK.gradP A (0,x)) -
        inner ℝ (γ • x.p) (GKEK.gradP A (0,x)) +
        γ * ε * GKEK.lapP A (0,x))) volume := by
    have h := (((hQ.sub hU).sub hF).add hL)
    apply h.congr
    filter_upwards with x
    simp only [mul_sub, mul_add, mul_assoc]
    rfl
  have hgenFormula (x : Phase d) :
      GKEK.generator U γ ε (fun z => phaseMollify φ δ f z.2) (0,x) =
        inner ℝ x.p (GKEK.gradQ A (0,x)) -
          inner ℝ (gradient U x.q) (GKEK.gradP A (0,x)) -
          inner ℝ (γ • x.p) (GKEK.gradP A (0,x)) +
          γ * ε * GKEK.lapP A (0,x) := by
    simp only [GKEK.generator, inner_add_left]
    ring
  apply hparts.congr
  filter_upwards with x
  rw [hgenFormula x]

private theorem lionsSpatialEquationContinuousOfTestPairing {d : ℕ}
    (f g : Phase d → ℝ) (hf : LocallyIntegrable f volume)
    (hg : LocallyIntegrable g volume) (hfc : Continuous f) (hgc : Continuous g)
    (hpair : ∀ ψ : Phase d → ℝ, GKEK.IsPhaseTest ψ →
      ∫ x, ψ x * f x ∂volume = ∫ x, ψ x * g x ∂volume) :
    ∀ x, f x = g x := by
  have hae := ae_eq_of_integral_contDiff_smul_eq hf hg (by
    intro ψ hψ hψc
    simpa only [smul_eq_mul] using hpair ψ ⟨hψ, hψc⟩)
  have heq : f =ᵐ[volume] g := hae
  intro x
  exact congrFun ((hfc.ae_eq_iff_eq volume hgc).1 heq) x

/-- A step in the proof of the mollified equation through the initial time; on almost every time
slice the mollified Lebesgue adjoint equals the generator minus the linear commutator plus the force
divergence. -/
theorem lionsAe_phaseMollify_spatialEquation {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (I : Set ℝ) (hI : IsOpen I) (w : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ Set.univ) (volume.prod volume)) :
    ∀ᵐ t ∂(volume.restrict I), ∀ x,
      (∫ y, w (t,y) * GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun y₀ => phaseMollifier φ δ (x-y₀)) y ∂volume) =
      GKEK.generator U γ ε
        (fun z => phaseMollify φ δ (fun y => w (t,y)) z.2) (0,x)
        - commutator w .forward γ φ δ t x
        + momentumDivergence (fun z => forceCommutator U φ δ w z.1 z.2) (t,x) := by
  classical
  have hproj : GKEK.projQ (Set.univ : Set (Phase d)) = Set.univ := by
    ext q
    constructor
    · intro _
      trivial
    · intro _
      exact ⟨Phase.mk q 0, trivial, rfl⟩
  have hUloc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (Phase d))) U := by
    rw [hproj]
    exact hLip.locallyLipschitzOn
  have hSlices := aeLocallyIntegrableOnTimeSlice I Set.univ hI isOpen_univ w hw
  have hAlgebra := commutatorSpatialAlgebra U γ ε hγ hε .forward φ hφ δ
    I Set.univ hI isOpen_univ hUloc w hw
  have htestSupport (ψ : Phase d → ℝ) :
      tsupport ψ ⊆ phaseδInterior (Set.univ : Set (Phase d)) δ.1 := by
    intro x hx
    simp [phaseδInterior]
  filter_upwards [hSlices, hAlgebra] with t htSlice htAlg
  let f : Phase d → ℝ := fun y => w (t,y)
  have hf : LocallyIntegrable f volume := by
    dsimp [f]
    exact locallyIntegrableOn_univ.mp htSlice
  let L : Phase d → ℝ := fun x => ∫ y, w (t,y) *
    GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun y₀ => phaseMollifier φ δ (x-y₀)) y ∂volume
  have hL : ContDiff ℝ ∞ L := by
    dsimp [L]
    exact lionsSpatialEquationAdjointIntegralContDiff U γ ε hLip φ hφ δ f hf
  let G : Phase d → ℝ := fun x => GKEK.generator U γ ε
    (fun z => phaseMollify φ δ f z.2) (0,x)
  let C : Phase d → ℝ := fun x => commutator w .forward γ φ δ t x
  let D : Phase d → ℝ := fun x => momentumDivergence
    (fun z => forceCommutator U φ δ w z.1 z.2) (t,x)
  let R : Phase d → ℝ := fun x => G x - C x + D x
  have hForceSlice (x : Phase d) :
      forceCommutator U φ δ (fun z => f z.2) 0 x =
        forceCommutator U φ δ w t x := by
    rfl
  have hForceComponent (i : Fin d) :
      (fun x => forceCommutator U φ δ (fun z => f z.2) 0 x i) =
        fun x => forceCommutator U φ δ w t x i := by
    funext x
    exact congrArg (fun F : Pos d => F i) (hForceSlice x)
  have hDivEq : (fun x => momentumDivergence
      (fun z => forceCommutator U φ δ (fun y => f y.2) z.1 z.2) (0,x)) = D := by
    funext x
    simp only [momentumDivergence, D]
    simp_rw [hForceComponent]
  have hGDbase := lionsSpatialEquationForceDivContDiff U γ ε hLip φ hφ δ f hf
  have hGD : ContDiff ℝ ∞ (fun x => G x + D x) := by
    have heq : (fun x => G x + D x) = fun x =>
        GKEK.generator U γ ε (fun z => phaseMollify φ δ f z.2) (0,x) +
          momentumDivergence
            (fun z => forceCommutator U φ δ (fun y => f y.2) z.1 z.2) (0,x) := by
      funext x
      simp only [G]
      rw [← congrFun hDivEq x]
    rw [heq]
    exact hGDbase
  have hCommEq : (fun x => commutator
      (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0 x) = C := by
    funext x
    rfl
  have hCbase := lionsSpatialEquationCommutatorContDiff γ φ hφ δ f hf
  have hC : ContDiff ℝ ∞ C := by
    rw [← hCommEq]
    exact hCbase
  have hR : ContDiff ℝ ∞ R := by
    have heq : (fun x => R x) = (fun x => G x + D x - C x) := by
      funext x
      simp [R]
      ring
    have hAlt : ContDiff ℝ ∞ (fun x => G x + D x - C x) := hGD.sub hC
    rw [← heq] at hAlt
    exact hAlt
  have hpair : ∀ ψ : Phase d → ℝ, GKEK.IsPhaseTest ψ →
      ∫ x, ψ x * L x ∂volume = ∫ x, ψ x * R x ∂volume := by
    intro ψ hψ
    have hAlg :
        (∫ x, ψ x * G x ∂volume) -
          (∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (phaseMollify φ δ ψ) y ∂volume) =
          (∫ x, ψ x * C x ∂volume) +
            ∫ x, inner ℝ (forceCommutator U φ δ w t x)
              (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
      simpa [G, C, f] using htAlg ψ hψ (htestSupport ψ)
    have hAdj := lionsAdjointMollifier_slicePairing U γ ε hγ hε hLip φ hφ δ
      f hf ψ hψ
    have hIBP := lionsForceCommutator_sliceIbp U hLip φ hφ δ w t hf ψ hψ
    have hGenInt : Integrable (fun x => ψ x * G x) volume := by
      simpa [G] using lionsSpatialEquationSliceGenTestIntegrable
        U γ ε hLip φ hφ δ f hf ψ hψ
    have hSumInt : Integrable (fun x => ψ x * (G x + D x)) volume := by
      exact (hψ.1.continuous.mul hGD.continuous).integrable_of_hasCompactSupport hψ.2.mul_right
    have hDivInt : Integrable (fun x => ψ x * D x) volume := by
      have h := hSumInt.sub hGenInt
      apply h.congr
      filter_upwards with x
      dsimp
      ring
    have hCommInt : Integrable (fun x => ψ x * C x) volume := by
      exact (hψ.1.continuous.mul hC.continuous).integrable_of_hasCompactSupport hψ.2.mul_right
    calc
      (∫ x, ψ x * L x ∂volume) =
          ∫ y, f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
            (phaseMollify φ δ ψ) y ∂volume := hAdj
      _ = (∫ x, ψ x * G x ∂volume) - (∫ x, ψ x * C x ∂volume) +
          ∫ x, ψ x * D x ∂volume := by
            linarith [hAlg, hIBP]
      _ = (∫ x, ψ x * (G x + D x) ∂volume) -
          ∫ x, ψ x * C x ∂volume := by
            calc
              _ = ((∫ x, ψ x * G x ∂volume) +
                    ∫ x, ψ x * D x ∂volume) -
                    ∫ x, ψ x * C x ∂volume := by ring
              _ = (∫ x, ψ x * G x + ψ x * D x ∂volume) -
                    ∫ x, ψ x * C x ∂volume := by
                      rw [← integral_add hGenInt hDivInt]
              _ = _ := by
                    congr 1
                    apply integral_congr_ae
                    filter_upwards with x
                    ring
      _ = ∫ x, ψ x * ((G x + D x) - C x) ∂volume := by
            rw [← integral_sub hSumInt hCommInt]
            apply integral_congr_ae
            filter_upwards with x
            ring
      _ = ∫ x, ψ x * R x ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by dsimp [R]; ring
  have hpoint := lionsSpatialEquationContinuousOfTestPairing L R
    hL.continuous.locallyIntegrable hR.continuous.locallyIntegrable
    hL.continuous hR.continuous hpair
  intro x
  simpa [L, R, G, C, D, f] using hpoint x

end GKEK.Internal.Cauchy

end
