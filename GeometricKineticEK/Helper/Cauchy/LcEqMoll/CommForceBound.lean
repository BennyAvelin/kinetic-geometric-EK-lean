/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

import TauCeti.Analysis.Calculus.Gradient

/-!
# Compact bounds for the mollified commutators in Lions' equation
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Convolution ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsCommForce_linearFDerivCompact {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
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
  have hterm (i : ι) :
      Integrable (fun x => inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume := by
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
  have hsumint :
      Integrable (fun x => ∑ i : ι, inner ℝ (b i) x * fderiv ℝ f x (A (b i))) volume :=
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
    have hfderivcont : Continuous
        (fun x => fderiv ℝ f x (A (b i))) := by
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
      (fun x hx => by
        rw [hc_eq]
        fun_prop)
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
          exact Filter.Eventually.of_forall hpoint
    _ = ∑ i : ι,
        ∫ x, inner ℝ (b i) x * fderiv ℝ f x (A (b i)) ∂volume := by
          rw [integral_finsetSum Finset.univ (fun i hi => hterm i)]
    _ = -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
          simp_rw [hparts]
          calc
            (∑ i : ι, -inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) =
                ∑ i, -(inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = -(∑ i : ι, inner ℝ (b i) (A (b i)) * ∫ x, f x ∂volume) := by
              rw [Finset.sum_neg_distrib]
            _ = -(∑ i : ι, inner ℝ (b i) (A (b i))) * ∫ x, f x ∂volume := by
              rw [← Finset.sum_mul]
              ring

private noncomputable def lionsCommForceForwardDriftCLM {d : ℕ} (γ : ℝ) :
    Phase d →L[ℝ] Phase d :=
  let e : Phase d ≃L[ℝ] Pos d × Pos d :=
    WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let s : (Pos d × Pos d) →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prod s ((-γ) • s)).comp e.toContinuousLinearMap)

private theorem lionsCommForceForwardDriftCLM_apply {d : ℕ} (γ : ℝ) (x : Phase d) :
    lionsCommForceForwardDriftCLM γ x = linearDrift .forward γ x := by
  simp [lionsCommForceForwardDriftCLM, linearDrift, GKEK.Phase.p, GKEK.Phase.mk]

private theorem lionsCommForceForwardDriftTrace {d : ℕ} (γ : ℝ) :
    ∑ i : Fin d ⊕ Fin d,
      inner ℝ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
        (EuclideanSpace.basisFun (Fin d) ℝ) i)
        (linearDrift .forward γ ((EuclideanSpace.basisFun (Fin d) ℝ).prod
          (EuclideanSpace.basisFun (Fin d) ℝ) i)) = -(γ * (d : ℝ)) := by
  simp [linearDrift, OrthonormalBasis.prod, GKEK.Phase.p, GKEK.Phase.mk,
    inner_smul_right]
  ring

private theorem lionsCommForceForwardDriftIntegral {d : ℕ} (γ : ℝ)
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∫ x, fderiv ℝ f x (linearDrift .forward γ x) ∂volume =
      γ * (d : ℝ) * ∫ x, f x ∂volume := by
  let b : OrthonormalBasis (Fin d ⊕ Fin d) ℝ (Phase d) :=
    OrthonormalBasis.prod (EuclideanSpace.basisFun (Fin d) ℝ)
      (EuclideanSpace.basisFun (Fin d) ℝ)
  have hmain := lionsCommForce_linearFDerivCompact b
    (lionsCommForceForwardDriftCLM γ) f hf hfc
  have htrace : ∑ i : Fin d ⊕ Fin d, inner ℝ (b i)
      (lionsCommForceForwardDriftCLM γ (b i)) = -(γ * (d : ℝ)) := by
    simp_rw [lionsCommForceForwardDriftCLM_apply]
    exact lionsCommForceForwardDriftTrace γ
  have hpoint (x : Phase d) :
      fderiv ℝ f x (linearDrift .forward γ x) =
        fderiv ℝ f x (lionsCommForceForwardDriftCLM γ x) := by
    rw [lionsCommForceForwardDriftCLM_apply]
  rw [show (∫ x, fderiv ℝ f x (linearDrift .forward γ x) ∂volume) =
      ∫ x, fderiv ℝ f x (lionsCommForceForwardDriftCLM γ x) ∂volume from ?_]
  · rw [hmain, htrace]
    ring
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => (hpoint x).symm

private theorem lionsCommForce_kernelContinuous {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) : Continuous (commutatorKernel .forward γ φ δ) := by
  have hρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hgrad : Continuous (gradient (phaseMollifier φ δ)) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘
      fderiv ℝ (phaseMollifier φ δ))
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (hρ.continuous_fderiv (by simp))
  have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hp : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hlin : Continuous (linearDrift .forward γ : Phase d → Phase d) := by
    change Continuous (fun x : Phase d => Phase.mk x.p (-γ • x.p))
    exact hmk.comp (hp.prodMk (hp.const_smul (-γ)))
  unfold commutatorKernel linearDriftDerivative
  exact (hlin.inner hgrad).sub (continuous_const.mul (hρ.continuous))

private theorem lionsCommForce_kernelSupport {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    tsupport (commutatorKernel .forward γ φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hsupport : tsupport (commutatorKernel .forward γ φ δ) ⊆ tsupport ρ := by
    change closure (Function.support (commutatorKernel .forward γ φ δ)) ⊆ tsupport ρ
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro x hx
    by_contra hnot
    have hρzero : ρ x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
    have hderiv : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hgradzero : gradient ρ x = 0 := by simp [gradient, hderiv]
    have hkernel : commutatorKernel .forward γ φ δ x = 0 := by
      simp [commutatorKernel, linearDriftDerivative, ρ, hρzero, hgradzero]
    exact (Function.mem_support.mp hx) hkernel
  exact hsupport.trans (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1

private theorem lionsCommForce_kernelCompactSupport {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    HasCompactSupport (commutatorKernel .forward γ φ δ) := by
  change IsCompact (tsupport (commutatorKernel .forward γ φ δ))
  exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
    (isClosed_tsupport _) (lionsCommForce_kernelSupport γ φ hφ δ)

private theorem lionsCommForce_gradientNegComp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    gradient (fun y => f (-y)) x = -gradient f (-x) := by
  have hfun : (fun y : E => f (-y)) = fun y => f ((-1 : ℝ) • y) := by
    funext y
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem lionsCommForce_gradientNegOfEven {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ)
    (heven : ∀ x, f (-x) = f x) (x : E) : gradient f (-x) = -gradient f x := by
  have hfun : (fun y : E => f (-y)) = f := funext heven
  have h := lionsCommForce_gradientNegComp f x
  rw [hfun] at h
  simpa using (congrArg Neg.neg h).symm

private theorem lionsCommForce_linearDriftSmul {d : ℕ}
    (γ c : ℝ) (x : Phase d) :
    linearDrift .forward γ (c • x) = c • linearDrift .forward γ x := by
  simp only [linearDrift, GKEK.Phase.p, GKEK.Phase.mk]
  rw [← WithLp.toLp_smul]
  apply congrArg (WithLp.toLp 2)
  ext <;> simp [smul_smul, mul_comm, mul_assoc]

private theorem lionsCommForce_linearDriftNeg {d : ℕ} (γ : ℝ) (x : Phase d) :
    linearDrift .forward γ (-x) = -linearDrift .forward γ x := by
  rw [show -x = (-1 : ℝ) • x by simp, lionsCommForce_linearDriftSmul]
  simp

private theorem lionsCommForce_kernelEven {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    commutatorKernel .forward γ φ δ (-x) = commutatorKernel .forward γ φ δ x := by
  have heven (z : Phase d) :
      phaseMollifier φ δ (-z) = phaseMollifier φ δ z :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.2 z
  have hgrad := lionsCommForce_gradientNegOfEven
    (phaseMollifier φ δ) heven x
  have hlin := lionsCommForce_linearDriftNeg γ x
  change inner ℝ (linearDrift .forward γ (-x))
      (gradient (phaseMollifier φ δ) (-x)) -
        γ * (d : ℝ) * phaseMollifier φ δ (-x) =
      inner ℝ (linearDrift .forward γ x)
        (gradient (phaseMollifier φ δ) x) -
        γ * (d : ℝ) * phaseMollifier φ δ x
  rw [hlin, hgrad, heven]
  simp

private theorem lionsCommForce_kernelMeanZero {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, commutatorKernel .forward γ φ δ x ∂volume = 0 := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρcompact : HasCompactSupport ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hρint : Integrable ρ volume := hρ.continuous.integrable_of_hasCompactSupport hρcompact
  have hdrift := lionsCommForceForwardDriftIntegral γ ρ hρ hρcompact
  have hderivInt : Integrable
      (fun x => fderiv ℝ ρ x (linearDrift .forward γ x)) volume := by
    let A : Phase d →L[ℝ] Phase d := lionsCommForceForwardDriftCLM γ
    have hcont : Continuous (fun x => fderiv ℝ ρ x (A x)) := by
      exact (hρ.continuous_fderiv (by simp)).clm_apply (A.continuous.comp continuous_id)
    have hcompact : HasCompactSupport (fun x => fderiv ℝ ρ x (A x)) := by
      change IsCompact (tsupport (fun x => fderiv ℝ ρ x (A x)))
      apply hρcompact.isCompact.of_isClosed_subset (isClosed_tsupport _)
      change closure (Function.support (fun x => fderiv ℝ ρ x (A x))) ⊆ tsupport ρ
      apply closure_minimal _ (isClosed_tsupport ρ)
      intro x hx
      by_contra hnot
      have hfd : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      exact (Function.mem_support.mp hx) (by simp [hfd])
    have hint : Integrable (fun x => fderiv ℝ ρ x (A x)) volume :=
      hcont.integrable_of_hasCompactSupport hcompact
    apply hint.congr
    filter_upwards with x
    rw [lionsCommForceForwardDriftCLM_apply]
  have hfirstEq :
      ∫ x, inner ℝ (linearDrift .forward γ x) (gradient ρ x) ∂volume =
        ∫ x, fderiv ℝ ρ x (linearDrift .forward γ x) ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    rw [real_inner_comm, inner_gradient_left]
  have hfirstInt :
      Integrable (fun x => inner ℝ (linearDrift .forward γ x) (gradient ρ x)) volume := by
    apply hderivInt.congr
    filter_upwards with x
    have hinner : inner ℝ (linearDrift .forward γ x) (gradient ρ x) =
        fderiv ℝ ρ x (linearDrift .forward γ x) := by
      rw [real_inner_comm, inner_gradient_left]
    exact hinner.symm
  have hpoint (x : Phase d) : commutatorKernel .forward γ φ δ x =
      inner ℝ (linearDrift .forward γ x) (gradient ρ x) - γ * (d : ℝ) * ρ x := by
    simp [commutatorKernel, linearDriftDerivative, ρ]
  calc
    ∫ x, commutatorKernel .forward γ φ δ x ∂volume =
        ∫ x, (inner ℝ (linearDrift .forward γ x) (gradient ρ x) -
          γ * (d : ℝ) * ρ x) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = ∫ x, inner ℝ (linearDrift .forward γ x) (gradient ρ x) ∂volume -
          ∫ x, γ * (d : ℝ) * ρ x ∂volume := integral_sub hfirstInt
            (hρint.const_mul (γ * (d : ℝ)))
    _ = γ * (d : ℝ) * ∫ x, ρ x ∂volume -
          γ * (d : ℝ) * ∫ x, ρ x ∂volume := by
      rw [hfirstEq, hdrift, integral_const_mul]
    _ = 0 := sub_self _

private theorem lionsCommForce_kernelConvolution {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ)
    (hf : Integrable f volume) (x : Phase d) :
    commutator (fun z : ℝ × Phase d => f z.2) .forward γ φ δ 0 x =
      ∫ y, f y * commutatorKernel .forward γ φ δ (x-y) ∂volume := by
  let k := commutatorKernel .forward γ φ δ
  have hkcont : Continuous k := lionsCommForce_kernelContinuous γ φ hφ δ
  have hkcompact : HasCompactSupport k := lionsCommForce_kernelCompactSupport γ φ hφ δ
  have hkmean : ∫ y, k y ∂volume = 0 := lionsCommForce_kernelMeanZero γ φ hφ δ
  obtain ⟨Ck, hCk⟩ := hkcont.bounded_above_of_compact_support hkcompact
  have hfirst : Integrable (fun y => f y * k (x-y)) volume := by
    apply hf.mul_bdd
    · exact (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      simpa using hCk (x-y)
  have hshiftfun : HasCompactSupport (fun y : Phase d => k (x-y)) := by
    let S := (fun z : Phase d => x-z) '' tsupport k
    have hS : IsCompact S := hkcompact.isCompact.image (continuous_const.sub continuous_id)
    have hsupp : tsupport (fun y : Phase d => k (x-y)) ⊆ S := by
      change closure (Function.support (fun y : Phase d => k (x-y))) ⊆ S
      apply closure_minimal _ hS.isClosed
      intro y hy
      have hky : k (x-y) ≠ 0 := Function.mem_support.mp hy
      exact ⟨x-y, subset_tsupport k hky, by abel_nf⟩
    change IsCompact (tsupport (fun y : Phase d => k (x-y)))
    exact hS.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hshiftcont : Continuous (fun y : Phase d => k (x-y)) :=
    hkcont.comp (continuous_const.sub continuous_id)
  have hshiftint : Integrable (fun y : Phase d => k (x-y)) volume :=
    hshiftcont.integrable_of_hasCompactSupport hshiftfun
  have hsecond : Integrable (fun y => f x * k (x-y)) volume := hshiftint.const_mul (f x)
  have hshift : ∫ y, k (x-y) ∂volume = 0 := by
    calc
      ∫ y, k (x-y) ∂volume = ∫ y, k (y-x) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          calc
            k (x-y) = k (-(y-x)) := by congr 1; abel_nf
            _ = k (y-x) := lionsCommForce_kernelEven γ φ hφ δ (y-x)
      _ = ∫ y, k y ∂volume := integral_sub_right_eq_self k x
      _ = 0 := hkmean
  change (∫ y, (f y - f x) * k (x-y) ∂volume) =
    ∫ y, f y * k (x-y) ∂volume
  calc
    (∫ y, (f y - f x) * k (x-y) ∂volume) =
        ∫ y, (f y * k (x-y) - f x * k (x-y)) ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by ring
    _ = (∫ y, f y * k (x-y) ∂volume) -
          ∫ y, f x * k (x-y) ∂volume := integral_sub hfirst hsecond
    _ = ∫ y, f y * k (x-y) ∂volume := by
      rw [integral_const_mul, hshift]
      ring

set_option linter.style.haveILetI false in
private theorem lionsCommForce_L1Bound {d : ℕ} (K : Set (Phase d))
    (hK : IsCompact K) (f : Phase d → ℝ)
    (hf : MemLp f 2 (volume.restrict K)) :
    ∫ y in K, |f y| ∂volume ≤
      Real.sqrt (volume K).toReal * (eLpNorm f 2 (volume.restrict K)).toReal := by
  letI instCauchyLcEqMollCommForceBoundFiniteK :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  have hconst : MemLp (fun _ : Phase d => (1 : ℝ)) 2 (volume.restrict K) :=
    memLp_const 1
  have hf' : MemLp f (ENNReal.ofReal 2) (volume.restrict K) := by simpa using hf
  have hconst' : MemLp (fun _ : Phase d => (1 : ℝ)) (ENNReal.ofReal 2)
      (volume.restrict K) := by simpa using hconst
  have hholder := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2)
    (by constructor <;> norm_num : (2 : ℝ).HolderConjugate 2) hf' hconst'
  have hformula := hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)
  have hformulaReal : (eLpNorm f 2 (volume.restrict K)).toReal =
      (∫ y in K, ‖f y‖ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ := by
    rw [hformula, ENNReal.toReal_ofReal]
    · norm_num
    · exact Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _
  have hconstIntegral :
      (∫ y in K, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ =
        Real.sqrt (volume K).toReal := by
    rw [integral_const]
    simp [Real.sqrt_eq_rpow, Measure.real_def]
  calc
    ∫ y in K, |f y| ∂volume ≤
        (∫ y in K, ‖f y‖ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ *
          (∫ y in K, ‖(1 : ℝ)‖ ^ (2 : ℝ) ∂volume) ^ (2 : ℝ)⁻¹ := by
      simpa using hholder
    _ = (eLpNorm f 2 (volume.restrict K)).toReal * Real.sqrt (volume K).toReal := by
      rw [hformulaReal, hconstIntegral]
    _ = Real.sqrt (volume K).toReal * (eLpNorm f 2 (volume.restrict K)).toReal := by ring

set_option linter.style.haveILetI false in
/-- A step in the proof of the mollified equation through the initial time; the mollified commutator
and force are bounded on compact sets by the local (L^2) norm. -/
theorem lionsCommForce_bound_on_compact {d : ℕ}
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (R : ℝ) (hR : δ.1 ≤ R) (K : Set (Phase d)) (hK : IsCompact K) :
    let K₁ := {y : Phase d | ∃ x ∈ K, dist y x ≤ R}
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : ℝ × Phase d → ℝ) (t : ℝ),
      MemLp (fun y => w (t,y)) 2 (volume.restrict K₁) → ∀ x ∈ K,
        |commutator w .forward γ φ δ t x| ≤
          C * (eLpNorm (fun y => w (t,y)) 2 (volume.restrict K₁)).toReal ∧
        ‖forceCommutator U φ δ w t x‖ ≤
          C * (eLpNorm (fun y => w (t,y)) 2 (volume.restrict K₁)).toReal := by
  classical
  have _hγ := hγ
  dsimp only
  let K₁ : Set (Phase d) := {y : Phase d | ∃ x ∈ K, dist y x ≤ R}
  let μK : Measure (Phase d) := volume.restrict K₁
  have hRpos : 0 < R := lt_of_lt_of_le δ.2 hR
  have hK₁compact : IsCompact K₁ := by
    have hcthickening : K₁ = Metric.cthickening R K := by
      rw [hK.cthickening_eq_biUnion_closedBall hRpos.le]
      ext y
      simp [K₁, Metric.mem_closedBall]
    rw [hcthickening]
    exact hK.cthickening
  have hK₁meas : MeasurableSet K₁ := hK₁compact.measurableSet
  letI instCauchyLcEqMollCommForceBoundFiniteK₁ : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK₁compact.measure_lt_top⟩
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hqK : IsCompact (Phase.q '' K₁) := hK₁compact.image hqcont
  have hLipOn : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    (locallyLipschitzOn_univ).2 hLip
  obtain ⟨Gₙₙ, hG⟩ := exists_norm_gradient_le_on_compact U Set.univ
    (Phase.q '' K₁) isOpen_univ hqK (by simp) hLipOn
  let G : ℝ := Gₙₙ
  have hGnonneg : 0 ≤ G := Gₙₙ.2
  have hgradBound (y : Phase d) (hy : y ∈ K₁) : ‖gradient U y.q‖ ≤ G := by
    exact_mod_cast hG y.q ⟨y, hy, rfl⟩
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let k : Phase d → ℝ := commutatorKernel .forward γ φ δ
  have hρsmooth : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρcont : Continuous ρ := hρsmooth.continuous
  have hρcompact : HasCompactSupport ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hρsupport : tsupport ρ ⊆ Metric.closedBall 0 δ.1 :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1
  obtain ⟨Mρ, hMρ⟩ := hρcont.bounded_above_of_compact_support hρcompact
  let Bρ : ℝ := max Mρ 0
  have hBρnonneg : 0 ≤ Bρ := le_max_right _ _
  have hρbound (z : Phase d) : ‖ρ z‖ ≤ Bρ := (hMρ z).trans (le_max_left _ _)
  have hkernelCont : Continuous k := lionsCommForce_kernelContinuous γ φ hφ δ
  have hkernelSupport : tsupport k ⊆ Metric.closedBall 0 δ.1 :=
    lionsCommForce_kernelSupport γ φ hφ δ
  have hkernelCompact : HasCompactSupport k :=
    lionsCommForce_kernelCompactSupport γ φ hφ δ
  obtain ⟨Mk, hMk⟩ := hkernelCont.bounded_above_of_compact_support hkernelCompact
  let Bk : ℝ := max Mk 0
  have hBknonneg : 0 ≤ Bk := le_max_right _ _
  have hkernelBound (z : Phase d) : ‖k z‖ ≤ Bk := (hMk z).trans (le_max_left _ _)
  have hK₁contains (x : Phase d) (hx : x ∈ K) : x ∈ K₁ := by
    exact ⟨x, hx, by simpa [dist_self] using hRpos.le⟩
  have hρzero (x : Phase d) (hx : x ∈ K) {y : Phase d} (hy : y ∉ K₁) :
      ρ (x-y) = 0 := by
    by_contra hne
    have hball : x-y ∈ Metric.closedBall (0 : Phase d) δ.1 :=
      hρsupport (subset_tsupport ρ hne)
    have hdist : dist y x ≤ δ.1 := by
      have hnorm : ‖x-y‖ ≤ δ.1 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hball
      calc
        dist y x = dist x y := dist_comm _ _
        _ = ‖x-y‖ := dist_eq_norm _ _
        _ ≤ δ.1 := hnorm
    exact hy ⟨x, hx, hdist.trans hR⟩
  have hkernelNear (x : Phase d) (hx : x ∈ K) {y : Phase d}
      (hne : k (x-y) ≠ 0) : y ∈ K₁ := by
    have hball : x-y ∈ Metric.closedBall (0 : Phase d) δ.1 :=
      hkernelSupport (subset_tsupport k hne)
    have hdist : dist y x ≤ δ.1 := by
      have hnorm : ‖x-y‖ ≤ δ.1 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hball
      calc
        dist y x = dist x y := dist_comm _ _
        _ = ‖x-y‖ := dist_eq_norm _ _
        _ ≤ δ.1 := hnorm
    exact ⟨x, hx, hdist.trans hR⟩
  let L : ℝ := Real.sqrt (volume K₁).toReal
  have hLnonneg : 0 ≤ L := Real.sqrt_nonneg _
  let C : ℝ := max (Bk * L) (2 * Bρ * G * L)
  refine ⟨C, le_max_iff.mpr (Or.inr (by positivity)), ?_⟩
  intro w t hw x hx
  let B : ℝ := (eLpNorm (fun y => w (t,y)) 2 μK).toReal
  have hwInt : Integrable (fun y : Phase d => w (t,y)) μK :=
    hw.integrable (by norm_num)
  have hL1 := lionsCommForce_L1Bound K₁ hK₁compact
    (fun y : Phase d => w (t,y)) hw
  have hL1' : (∫ y, |w (t,y)| ∂μK) ≤ L * B := by
    simpa [μK, L, B] using hL1
  have hρmeas (x : Phase d) : Measurable (fun y : Phase d => ρ (x-y)) :=
    (hρcont.comp (continuous_const.sub continuous_id)).measurable
  have hkernelMeas (x : Phase d) : Measurable (fun y : Phase d => k (x-y)) :=
    (hkernelCont.comp (continuous_const.sub continuous_id)).measurable
  have hkernelInt (x : Phase d) : Integrable (fun y => w (t,y) * k (x-y)) μK := by
    apply hwInt.mul_bdd (hkernelMeas x).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => hkernelBound (x-y)
  have hρInt (x : Phase d) : Integrable (fun y => w (t,y) * ρ (x-y)) μK := by
    apply hwInt.mul_bdd (hρmeas x).aestronglyMeasurable
    exact Filter.Eventually.of_forall fun y => hρbound (x-y)
  let a : Phase d → Pos d := fun y => ρ (x-y) • gradient U y.q
  have haMeas : Measurable a :=
    (hρmeas x).smul ((TauCeti.measurable_gradient U).comp hqcont.measurable)
  have haBound (y : Phase d) (hy : y ∈ K₁) : ‖a y‖ ≤ Bρ * G := by
    change ‖ρ (x-y) • gradient U y.q‖ ≤ Bρ * G
    rw [norm_smul]
    exact mul_le_mul (hρbound (x-y)) (hgradBound y hy)
      (norm_nonneg _) hBρnonneg
  have haBoundAE : ∀ᵐ y ∂μK, ‖a y‖ ≤ Bρ * G := by
    filter_upwards [ae_restrict_mem hK₁meas] with y hy
    exact haBound y hy
  have hvecInt : Integrable (fun y => w (t,y) • a y) μK :=
    hwInt.smul_bdd (Bρ * G) haMeas.aestronglyMeasurable haBoundAE
  have hscalarAbs (x : Phase d) :
      |∫ y, w (t,y) * k (x-y) ∂μK| ≤ Bk * (∫ y, |w (t,y)| ∂μK) := by
    calc
      |∫ y, w (t,y) * k (x-y) ∂μK| ≤
          ∫ y, |w (t,y) * k (x-y)| ∂μK := abs_integral_le_integral_abs
      _ ≤ ∫ y, Bk * |w (t,y)| ∂μK := by
        apply integral_mono_ae (hkernelInt x).abs (hwInt.norm.const_mul Bk)
        filter_upwards with y
        rw [abs_mul]
        calc
          |w (t,y)| * |k (x-y)| ≤ |w (t,y)| * Bk :=
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hkernelBound (x-y))
              (abs_nonneg _)
          _ = Bk * |w (t,y)| := by ring
      _ = Bk * (∫ y, |w (t,y)| ∂μK) := by rw [integral_const_mul]
  have hscalarAbsρ (x : Phase d) :
      |∫ y, w (t,y) * ρ (x-y) ∂μK| ≤ Bρ * (∫ y, |w (t,y)| ∂μK) := by
    calc
      |∫ y, w (t,y) * ρ (x-y) ∂μK| ≤
          ∫ y, |w (t,y) * ρ (x-y)| ∂μK := abs_integral_le_integral_abs
      _ ≤ ∫ y, Bρ * |w (t,y)| ∂μK := by
        apply integral_mono_ae (hρInt x).abs (hwInt.norm.const_mul Bρ)
        filter_upwards with y
        rw [abs_mul]
        calc
          |w (t,y)| * |ρ (x-y)| ≤ |w (t,y)| * Bρ :=
            mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hρbound (x-y))
              (abs_nonneg _)
          _ = Bρ * |w (t,y)| := by ring
      _ = Bρ * (∫ y, |w (t,y)| ∂μK) := by rw [integral_const_mul]
  have hvecBound :
      ‖∫ y, w (t,y) • a y ∂μK‖ ≤ (Bρ * G) * (∫ y, |w (t,y)| ∂μK) := by
    calc
      ‖∫ y, w (t,y) • a y ∂μK‖ ≤ ∫ y, ‖w (t,y) • a y‖ ∂μK :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Bρ * G) * |w (t,y)| ∂μK := by
        apply integral_mono_ae hvecInt.norm (hwInt.norm.const_mul (Bρ * G))
        filter_upwards [haBoundAE] with y hy
        rw [norm_smul, Real.norm_eq_abs]
        calc
          |w (t,y)| * ‖a y‖ ≤ |w (t,y)| * (Bρ * G) :=
            mul_le_mul_of_nonneg_left hy (abs_nonneg _)
          _ = (Bρ * G) * |w (t,y)| := by ring
      _ = (Bρ * G) * (∫ y, |w (t,y)| ∂μK) := by rw [integral_const_mul]
  let fB : Phase d → ℝ := K₁.indicator (fun y => w (t,y))
  have hfB : Integrable fB volume := by
    apply (integrable_indicator_iff hK₁meas).2
    exact hwInt
  have hcommEq (x : Phase d) (hx : x ∈ K) :
      commutator w .forward γ φ δ t x =
        commutator (fun z : ℝ × Phase d => fB z.2) .forward γ φ δ t x := by
    unfold commutator
    apply integral_congr_ae
    filter_upwards with y
    by_cases hzero : k (x-y) = 0
    · have hzero' : commutatorKernel .forward γ φ δ (x-y) = 0 := by
        simpa [k] using hzero
      simp [hzero']
    · have hyK₁ := hkernelNear x hx hzero
      have hxK₁ := hK₁contains x hx
      simp [fB, hxK₁, hyK₁]
  have hcommConv (x : Phase d) :
      commutator (fun z : ℝ × Phase d => fB z.2) .forward γ φ δ t x =
        ∫ y, fB y * k (x-y) ∂volume := by
    simpa [commutator] using lionsCommForce_kernelConvolution γ φ hφ δ fB hfB x
  have hcommConvRestr (x : Phase d) (hx : x ∈ K) :
      commutator w .forward γ φ δ t x =
        ∫ y, w (t,y) * k (x-y) ∂μK := by
    rw [hcommEq x hx, hcommConv x]
    have hfun : (fun y => fB y * k (x-y)) =
        K₁.indicator (fun y => w (t,y) * k (x-y)) := by
      funext y
      by_cases hy : y ∈ K₁ <;> simp [fB, hy]
    rw [hfun, integral_indicator hK₁meas]
  have hphaseRestr (x : Phase d) (hx : x ∈ K) :
      phaseMollify φ δ (fun y => w (t,y)) x =
        ∫ y, w (t,y) * ρ (x-y) ∂μK := by
    have hfun : (fun y => w (t,y) * ρ (x-y)) =
        K₁.indicator (fun y => w (t,y) * ρ (x-y)) := by
      funext y
      by_cases hy : y ∈ K₁
      · simp [hy]
      · simp [hy, hρzero x hx hy]
    calc
      phaseMollify φ δ (fun y => w (t,y)) x =
          ∫ y, K₁.indicator (fun y => w (t,y) * ρ (x-y)) y ∂volume := by
        unfold phaseMollify
        simpa [ρ] using congrArg (fun f : Phase d → ℝ => ∫ y, f y ∂volume) hfun
      _ = ∫ y, w (t,y) * ρ (x-y) ∂μK := by
        simpa [μK] using (integral_indicator hK₁meas
          (f := fun y => w (t,y) * ρ (x-y)) (μ := volume))
  have hforceVectorRestr :
      (∫ y, (w (t,y) * ρ (x-y)) • gradient U y.q ∂volume) =
        ∫ y, w (t,y) • a y ∂μK := by
    have hfun : (fun y => (w (t,y) * ρ (x-y)) • gradient U y.q) =
        K₁.indicator (fun y => (w (t,y) * ρ (x-y)) • gradient U y.q) := by
      funext y
      by_cases hy : y ∈ K₁
      · simp [hy]
      · simp [hy, hρzero x hx hy]
    calc
      (∫ y, (w (t,y) * ρ (x-y)) • gradient U y.q ∂volume) =
          ∫ y, K₁.indicator
            (fun y => (w (t,y) * ρ (x-y)) • gradient U y.q) y ∂volume := by
        exact congrArg (fun f : Phase d → Pos d => ∫ y, f y ∂volume) hfun
      _ = ∫ y, w (t,y) • a y ∂μK := by
        simpa [μK, a, smul_smul, ρ] using (integral_indicator hK₁meas
          (f := fun y => (w (t,y) * ρ (x-y)) • gradient U y.q) (μ := volume))
  have hL1 := hL1'
  have hBnonneg : 0 ≤ B := by positivity
  have hcommBound : |commutator w .forward γ φ δ t x| ≤ (Bk * L) * B := by
    rw [hcommConvRestr x hx]
    calc
      |∫ y, w (t,y) * k (x-y) ∂μK| ≤ Bk * (∫ y, |w (t,y)| ∂μK) := hscalarAbs x
      _ ≤ (Bk * L) * B := by
        exact (mul_le_mul_of_nonneg_left hL1 hBknonneg) |>.trans_eq (by ring)
  have hforceBound : ‖forceCommutator U φ δ w t x‖ ≤ (2 * Bρ * G * L) * B := by
    rw [forceCommutator]
    change ‖phaseMollify φ δ (fun y => w (t,y)) x • gradient U x.q -
      (∫ y, (w (t,y) * ρ (x-y)) • gradient U y.q ∂volume)‖ ≤ _
    rw [hphaseRestr x hx, hforceVectorRestr]
    calc
      ‖(∫ y, w (t,y) * ρ (x-y) ∂μK) • gradient U x.q -
          ∫ y, w (t,y) • a y ∂μK‖ ≤
          ‖(∫ y, w (t,y) * ρ (x-y) ∂μK) • gradient U x.q‖ +
            ‖∫ y, w (t,y) • a y ∂μK‖ := norm_sub_le _ _
      _ ≤ (Bρ * (∫ y, |w (t,y)| ∂μK)) * G +
            (Bρ * G) * (∫ y, |w (t,y)| ∂μK) := by
        apply add_le_add
        · rw [norm_smul]
          exact mul_le_mul (hscalarAbsρ x) (hgradBound x (hK₁contains x hx))
            (norm_nonneg _) (mul_nonneg hBρnonneg
              (integral_nonneg fun _ => abs_nonneg _))
        · exact hvecBound
      _ ≤ (Bρ * (L * B)) * G + (Bρ * G) * (L * B) := by
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL1 hBρnonneg) hGnonneg
        · exact mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = (2 * Bρ * G * L) * B := by ring
  constructor
  · calc
      |commutator w .forward γ φ δ t x| ≤ (Bk * L) * B := hcommBound
      _ ≤ C * B := by exact mul_le_mul_of_nonneg_right (le_max_left _ _) hBnonneg
  · calc
      ‖forceCommutator U φ δ w t x‖ ≤ (2 * Bρ * G * L) * B := hforceBound
      _ ≤ C * B := by exact mul_le_mul_of_nonneg_right (le_max_right _ _) hBnonneg

end GKEK.Internal.Cauchy
