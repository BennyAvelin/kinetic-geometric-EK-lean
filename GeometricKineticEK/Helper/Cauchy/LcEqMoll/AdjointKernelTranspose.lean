/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian

/-!
# Transpose identity for the mollified adjoint kernel
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution Laplacian

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem lionsAdjointKernel_convolutionFDeriv {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : Integrable f volume) (x v : Phase d) :
    fderiv ℝ (fun z => ∫ y, f y * k (z-y) ∂volume) x v =
      ∫ y, f y * fderiv ℝ k (x-y) v ∂volume := by
  haveI instCauchyMollifiedConvolutionBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyMollifiedConvolutionContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hderiv := hkc.hasFDerivAt_convolution_right L hf.locallyIntegrable
    (hk.of_le (by norm_num)) x
  have hfun : (fun z => ∫ y, f y * k (z-y) ∂volume) =
      f ⋆[L, volume] k := by
    funext z
    rfl
  have hderiv' : HasFDerivAt (fun z => ∫ y, f y * k (z-y) ∂volume)
      ((f ⋆[L.precompR (Phase d), volume] fderiv ℝ k) x) x :=
    hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (congrFun hfun z).symm)
  rw [hderiv'.fderiv]
  rw [convolution_precompR_apply L hf.locallyIntegrable (hkc.fderiv ℝ)
    (hk.continuous_fderiv (by norm_num)) x v]
  rfl

set_option linter.style.haveILetI false in
private theorem lionsAdjointKernel_convolutionSecondFDeriv {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : Integrable f volume) (x v w : Phase d) :
    fderiv ℝ (fun y => fderiv ℝ
      (fun z => ∫ a, f a * k (z-a) ∂volume) y v) x w =
      ∫ a, f a * fderiv ℝ (fun y => fderiv ℝ k y v) (x-a) w ∂volume := by
  let k₁ : Phase d → ℝ := fun y => fderiv ℝ k y v
  have hk₁ : ContDiff ℝ ∞ k₁ := by
    exact (hk.fderiv_right (by simp)).clm_apply contDiff_const
  have hkc₁ : HasCompactSupport k₁ := by
    change IsCompact (tsupport k₁)
    have hsupport : tsupport k₁ ⊆ tsupport k := by
      change tsupport (fun y => fderiv ℝ k y v) ⊆ tsupport k
      exact tsupport_fderiv_apply_subset ℝ v
    exact hkc.isCompact.of_isClosed_subset (isClosed_tsupport k₁) hsupport
  have hfirst (y : Phase d) :
      fderiv ℝ (fun z => ∫ a, f a * k (z-a) ∂volume) y v =
        ∫ a, f a * k₁ (y-a) ∂volume := by
    exact lionsAdjointKernel_convolutionFDeriv k hk hkc f hf y v
  have hfun : (fun y => fderiv ℝ
      (fun z => ∫ a, f a * k (z-a) ∂volume) y v) =
      fun y => ∫ a, f a * k₁ (y-a) ∂volume := by
    funext y
    exact hfirst y
  rw [hfun]
  exact lionsAdjointKernel_convolutionFDeriv k₁ hk₁ hkc₁ f hf x w

private theorem lionsAdjointKernel_iteratedFDerivTwo {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (x v : Phase d) :
    iteratedFDeriv ℝ 2 g x ![v, v] =
      fderiv ℝ (fun z => fderiv ℝ g z v) x v := by
  rw [iteratedFDeriv_two_apply]
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (contDiff_infty_iff_fderiv.mp hg).2.differentiable (by simp) x
  have happ := fderiv_clm_apply (c := fun z : Phase d => fderiv ℝ g z)
    (u := fun _ : Phase d => v) hfd (differentiableAt_const v)
  have heval := congrArg (fun L : Phase d →L[ℝ] ℝ => L v) happ
  have hsecond :
      fderiv ℝ (fun z => fderiv ℝ g z v) x v =
        fderiv ℝ (fderiv ℝ g) x v v := by
    simpa using heval
  change fderiv ℝ (fderiv ℝ g) x v v = _
  rw [← hsecond]

set_option linter.style.haveILetI false in
private theorem lionsAdjointKernel_translateFDeriv {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ ∞ g) (x y v : Phase d) :
    fderiv ℝ (fun z => g (z-x)) y v = fderiv ℝ g (y-x) v := by
  haveI instCauchyMollifiedTranslateFirstBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyMollifiedTranslateFirstContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hshift (z : Phase d) : HasFDerivAt (fun w : Phase d => w-x)
      (ContinuousLinearMap.id ℝ (Phase d)) z := by
    simpa using (hasFDerivAt_id z).sub_const x
  have hcomp := (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := y-x) |>.comp y (hshift y)
  change fderiv ℝ (g ∘ (fun z : Phase d => z-x)) y v = _
  simpa [hshift y] using congrArg (fun L : Phase d →L[ℝ] ℝ => L v) hcomp.fderiv

set_option linter.style.haveILetI false in
private theorem lionsAdjointKernel_translateIteratedFDerivTwo {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x y v : Phase d) :
    iteratedFDeriv ℝ 2 (fun z => g (z-x)) y ![v, v] =
      fderiv ℝ (fun z => fderiv ℝ g z v) (y-x) v := by
  haveI instCauchyMollifiedTranslateBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyMollifiedTranslateContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hshift (z : Phase d) : HasFDerivAt (fun w : Phase d => w-x)
      (ContinuousLinearMap.id ℝ (Phase d)) z := by
    simpa using (hasFDerivAt_id z).sub_const x
  have hfirst (z : Phase d) :
      fderiv ℝ (fun w => g (w-x)) z = fderiv ℝ g (z-x) := by
    ext v
    exact lionsAdjointKernel_translateFDeriv g hg x z v
  have hG : ContDiff ℝ ∞ (fun z => fderiv ℝ g z v) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hshiftSecond (z : Phase d) :
      fderiv ℝ (fun w => fderiv ℝ g (w-x) v) z v =
        fderiv ℝ (fun w => fderiv ℝ g w v) (z-x) v := by
    have hcomp := (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := z-x) |>.comp z (hshift z)
    have h := hcomp.fderiv
    change fderiv ℝ ((fun z => fderiv ℝ g z v) ∘
      (fun w : Phase d => w-x)) z v = _
    simpa [hshift z] using congrArg (fun L : Phase d →L[ℝ] ℝ => L v) h
  calc
    iteratedFDeriv ℝ 2 (fun z => g (z-x)) y ![v, v] =
        fderiv ℝ (fun z => fderiv ℝ (fun w => g (w-x)) z v) y v :=
      lionsAdjointKernel_iteratedFDerivTwo (fun z => g (z-x))
        (hg.comp (by fun_prop)) y v
    _ = fderiv ℝ (fun z => fderiv ℝ g (z-x) v) y v := by
      have hfun : (fun z => fderiv ℝ (fun w => g (w-x)) z v) =
          fun z => fderiv ℝ g (z-x) v := by
        funext z
        exact congrArg (fun A : Phase d →L[ℝ] ℝ => A v) (hfirst z)
      rw [hfun]
    _ = fderiv ℝ (fun z => fderiv ℝ g z v) (y-x) v := hshiftSecond y
private theorem lionsMollifiedAdjointConvolutionPairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (y : Phase d) :
    ∫ x, ψ x * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y ∂volume =
        GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (phaseMollify φ δ ψ) y := by
  classical
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let V : Phase d → ℝ := phaseMollify φ δ ψ
  have hρ : ContDiff ℝ ∞ ρ := by
    have hcomp : ContDiff ℝ ∞ (fun z : Phase d => φ ((δ.1⁻¹) • z)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞ (((δ.1⁻¹) ^ (2*d)) •
      (fun z : Phase d => φ ((δ.1⁻¹) • z)))
    exact ContDiff.const_smul (((δ.1⁻¹) ^ (2*d) : ℝ)) hcomp
  have hρc : HasCompactSupport ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hψInt : Integrable ψ volume := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hV : ContDiff ℝ ∞ V := by
    have hfun : V = ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] ρ := by
      funext z
      rfl
    rw [hfun]
    exact hρc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      hψInt.locallyIntegrable hρ
  have hEven (z : Phase d) : ρ (-z) = ρ z := by
    exact (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.2 z
  have hKernelEven (x : Phase d) : (fun z => ρ (x-z)) = fun z => ρ (z-x) := by
    funext z
    rw [show x-z = -(z-x) by abel]
    exact hEven (z-x)
  have hKernelCD (x : Phase d) : ContDiff ℝ ∞ (fun z => ρ (x-z)) :=
    hρ.comp (by fun_prop)
  have hKernelCD1 (x : Phase d) : ContDiff ℝ 1 (fun z => ρ (x-z)) :=
    (hKernelCD x).of_le (by norm_num)
  have hKernelCD2 (x : Phase d) : ContDiff ℝ 2 (fun z => ρ (x-z)) :=
    (hKernelCD x).of_le (by norm_num)
  let qdir : Phase d := Phase.mk y.p 0
  let pdir : Phase d := Phase.mk 0 (gradient U y.q + γ • y.p)
  have hQkernel (x : Phase d) :
      inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
        fderiv ℝ ρ (y-x) qdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) (hKernelCD1 x) y y.p 0
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y qdir =
        inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa [qdir] using hs
    calc
      _ = fderiv ℝ (fun z : Phase d => ρ (x-z)) y qdir := hsplit.symm
      _ = fderiv ℝ (fun z : Phase d => ρ (z-x)) y qdir := by
        exact congrArg (fun f : Phase d → ℝ => fderiv ℝ f y qdir) (hKernelEven x)
      _ = fderiv ℝ ρ (y-x) qdir :=
        lionsAdjointKernel_translateFDeriv ρ hρ x y qdir
  have hPkernel (x : Phase d) :
      inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
        fderiv ℝ ρ (y-x) pdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) (hKernelCD1 x) y 0
        (gradient U y.q + γ • y.p)
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y pdir =
        inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa [pdir] using hs
    calc
      _ = fderiv ℝ (fun z : Phase d => ρ (x-z)) y pdir := hsplit.symm
      _ = fderiv ℝ (fun z : Phase d => ρ (z-x)) y pdir := by
        exact congrArg (fun f : Phase d → ℝ => fderiv ℝ f y pdir) (hKernelEven x)
      _ = fderiv ℝ ρ (y-x) pdir :=
        lionsAdjointKernel_translateFDeriv ρ hρ x y pdir
  have hQV : inner ℝ y.p (GKEK.gradQ (fun z => V z.2) (0,y)) =
      fderiv ℝ V y qdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP V
      (hV.of_le (by norm_num)) y y.p 0
    simpa [qdir] using hs.symm
  have hPV : inner ℝ (gradient U y.q + γ • y.p)
      (GKEK.gradP (fun z => V z.2) (0,y)) = fderiv ℝ V y pdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP V
      (hV.of_le (by norm_num)) y 0 (gradient U y.q + γ • y.p)
    simpa [pdir] using hs.symm
  have hQpair :
      ∫ x, ψ x * inner ℝ y.p
        (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) ∂volume =
        inner ℝ y.p (GKEK.gradQ (fun z => V z.2) (0,y)) := by
    calc
      _ = ∫ x, ψ x * fderiv ℝ ρ (y-x) qdir ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a) (hQkernel x)
      _ = fderiv ℝ V y qdir :=
        (lionsAdjointKernel_convolutionFDeriv ρ hρ hρc ψ hψInt y qdir).symm
      _ = _ := hQV.symm
  have hPpair :
      ∫ x, ψ x * inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) ∂volume =
        inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z => V z.2) (0,y)) := by
    calc
      _ = ∫ x, ψ x * fderiv ℝ ρ (y-x) pdir ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a) (hPkernel x)
      _ = fderiv ℝ V y pdir :=
        (lionsAdjointKernel_convolutionFDeriv ρ hρ hρc ψ hψInt y pdir).symm
      _ = _ := hPV.symm
  have hzero : ∫ x, ψ x * ρ (x-y) ∂volume = V y := by
    change ∫ x, ψ x * ρ (x-y) ∂volume = ∫ x, ψ x * ρ (y-x) ∂volume
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ψ x * ρ (x-y) = ψ x * ρ (y-x)
      rw [show x-y = -(y-x) by abel]
      exact congrArg (fun a : ℝ => ψ x * a) (hEven (y-x))
  let eP : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  have hSecondCont (i : Fin d) : ContDiff ℝ ∞
      (fun z : Phase d => fderiv ℝ (fun w => fderiv ℝ ρ w (eP i)) z (eP i)) := by
    have hρ₁ : ContDiff ℝ ∞ (fun w : Phase d => fderiv ℝ ρ w (eP i)) :=
      (hρ.fderiv_right (by simp)).clm_apply contDiff_const
    have hρ₂ : ContDiff ℝ ∞ (fderiv ℝ
        (fun w : Phase d => fderiv ℝ ρ w (eP i))) := hρ₁.fderiv_right (by simp)
    exact hρ₂.clm_apply contDiff_const
  have hSecondInt (i : Fin d) : Integrable
      (fun x => ψ x * fderiv ℝ (fun z => fderiv ℝ ρ z (eP i))
        (y-x) (eP i)) volume := by
    have hfunCont : ContDiff ℝ ∞ (fun x : Phase d =>
        fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (y-x) (eP i)) :=
      (hSecondCont i).comp (by fun_prop)
    exact (hψ.1.continuous.mul hfunCont.continuous).integrable_of_hasCompactSupport
      hψ.2.mul_right
  have hSecondKernel (i : Fin d) (x : Phase d) :
      iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i] =
        fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (y-x) (eP i) := by
    calc
      _ = iteratedFDeriv ℝ 2 (fun z => ρ (z-x)) y ![eP i, eP i] := by
        exact congrArg (fun f : Phase d → ℝ => iteratedFDeriv ℝ 2 f y ![eP i, eP i])
          (hKernelEven x)
      _ = _ := lionsAdjointKernel_translateIteratedFDerivTwo ρ hρ x y (eP i)
  have hSecondPair (i : Fin d) :
      ∫ x, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
        ![eP i, eP i] ∂volume = iteratedFDeriv ℝ 2 V y ![eP i, eP i] := by
    calc
      _ = ∫ x, ψ x * fderiv ℝ (fun z => fderiv ℝ ρ z (eP i))
          (y-x) (eP i) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a) (hSecondKernel i x)
      _ = fderiv ℝ (fun z => fderiv ℝ V z (eP i)) y (eP i) :=
        (lionsAdjointKernel_convolutionSecondFDeriv ρ hρ hρc ψ hψInt y
          (eP i) (eP i)).symm
      _ = iteratedFDeriv ℝ 2 V y ![eP i, eP i] :=
        (lionsAdjointKernel_iteratedFDerivTwo V hV y (eP i)).symm
  have hLapKernel (x : Phase d) :
      GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
      ∑ i, iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i] := by
    simpa [eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv
      (fun z => ρ (x-z)) (hKernelCD2 x) y
  have hLapV : GKEK.lapP (fun z => V z.2) (0,y) =
      ∑ i, iteratedFDeriv ℝ 2 V y ![eP i, eP i] := by
    simpa [eP] using GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv V
      (hV.of_le (by norm_num)) y
  have hLapPair :
      ∫ x, ψ x * GKEK.lapP
        (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) ∂volume =
        GKEK.lapP (fun z => V z.2) (0,y) := by
    calc
      _ = ∫ x, ∑ i, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
            ![eP i, eP i] ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change ψ x * GKEK.lapP
              (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
            ∑ i, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
              ![eP i, eP i]
          rw [hLapKernel x]
          simp only [Finset.mul_sum]
      _ = ∑ i, ∫ x, ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y
            ![eP i, eP i] ∂volume := by
        apply integral_finsetSum
        intro i hi
        exact (hSecondInt i).congr
          (ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a)
            (hSecondKernel i x).symm)
      _ = ∑ i, iteratedFDeriv ℝ 2 V y ![eP i, eP i] := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hSecondPair i
      _ = _ := hLapV.symm
  let Q : Phase d → ℝ := fun x => ψ x *
    inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y))
  let P : Phase d → ℝ := fun x => ψ x *
    inner ℝ (gradient U y.q + γ • y.p)
      (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y))
  let Z : Phase d → ℝ := fun x => ψ x * ρ (x-y)
  let L : Phase d → ℝ := fun x => ψ x *
    GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)
  have hQderiv : Continuous (fun x : Phase d => fderiv ℝ ρ (y-x) qdir) := by
    exact ((hρ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (by fun_prop)
  have hPderiv : Continuous (fun x : Phase d => fderiv ℝ ρ (y-x) pdir) := by
    exact ((hρ.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp
      (by fun_prop)
  have hQbaseInt : Integrable (fun x => ψ x * fderiv ℝ ρ (y-x) qdir) volume :=
    (hψ.1.continuous.mul hQderiv).integrable_of_hasCompactSupport hψ.2.mul_right
  have hPbaseInt : Integrable (fun x => ψ x * fderiv ℝ ρ (y-x) pdir) volume :=
    (hψ.1.continuous.mul hPderiv).integrable_of_hasCompactSupport hψ.2.mul_right
  have hQInt : Integrable Q volume := by
    exact hQbaseInt.congr (ae_of_all _ fun x => by simp [Q, hQkernel x])
  have hPInt : Integrable P volume := by
    exact hPbaseInt.congr (ae_of_all _ fun x => by simp [P, hPkernel x])
  have hZInt : Integrable Z volume := by
    exact (hψ.1.continuous.mul (hρ.continuous.comp
      (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport hψ.2.mul_right
  have hLInt : Integrable L volume := by
    have hsum : Integrable (fun x => ∑ i : Fin d,
        ψ x * iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i]) volume :=
      integrable_finsetSum Finset.univ (fun i hi => by
        apply (hSecondInt i).congr
        exact ae_of_all _ fun x => congrArg (fun a : ℝ => ψ x * a)
          (hSecondKernel i x).symm)
    apply hsum.congr
    exact ae_of_all _ fun x => by
      simp only [L, hLapKernel x, Finset.mul_sum]
  have hwhole : Integrable (fun x => -Q x + P x + (γ * (d : ℝ)) * Z x +
      (γ * ε) * L x) volume := by
    exact ((hQInt.neg.add hPInt).add (hZInt.const_mul (γ * (d : ℝ)))).add
      (hLInt.const_mul (γ * ε))
  have hrewrite (x : Phase d) :
      ψ x * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun z => ρ (x-z)) y = -Q x + P x +
            (γ * (d : ℝ)) * Z x + (γ * ε) * L x := by
    simp [Q, P, Z, L, ρ, GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint]
    ring
  have hgroup : (fun x : Phase d => -Q x + P x +
      (γ * (d : ℝ)) * Z x + (γ * ε) * L x) =
      fun x => (-Q x + P x) + ((γ * (d : ℝ)) * Z x + (γ * ε) * L x) := by
    funext x
    ring
  have hsplitIntegral :
      (∫ x, (-Q x + P x) +
          ((γ * (d : ℝ)) * Z x + (γ * ε) * L x) ∂volume) =
        (∫ x, -Q x + P x ∂volume) +
          (∫ x, (γ * (d : ℝ)) * Z x + (γ * ε) * L x ∂volume) :=
    integral_add (hQInt.neg.add hPInt)
      ((hZInt.const_mul (γ * (d : ℝ))).add (hLInt.const_mul (γ * ε)))
  have hsplitLeft : (∫ x, -Q x + P x ∂volume) =
      (∫ x, -Q x ∂volume) + (∫ x, P x ∂volume) :=
    integral_add hQInt.neg hPInt
  have hsplitRight :
      (∫ x, (γ * (d : ℝ)) * Z x + (γ * ε) * L x ∂volume) =
        (∫ x, (γ * (d : ℝ)) * Z x ∂volume) +
          (∫ x, (γ * ε) * L x ∂volume) :=
    integral_add (hZInt.const_mul (γ * (d : ℝ))) (hLInt.const_mul (γ * ε))
  calc
    _ = ∫ x, -Q x + P x + (γ * (d : ℝ)) * Z x + (γ * ε) * L x ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => hrewrite x
    _ = ∫ x, (-Q x + P x) +
          ((γ * (d : ℝ)) * Z x + (γ * ε) * L x) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => congrFun hgroup x
    _ = -(∫ x, Q x ∂volume) + (∫ x, P x ∂volume) +
          (γ * (d : ℝ)) * (∫ x, Z x ∂volume) +
          (γ * ε) * (∫ x, L x ∂volume) := by
      rw [hsplitIntegral, hsplitLeft, hsplitRight, integral_neg,
        integral_const_mul, integral_const_mul]
      ring
    _ = -inner ℝ y.p (GKEK.gradQ (fun z => V z.2) (0,y)) +
          inner ℝ (gradient U y.q + γ • y.p) (GKEK.gradP (fun z => V z.2) (0,y)) +
          (γ * (d : ℝ)) * V y + (γ * ε) * GKEK.lapP (fun z => V z.2) (0,y) := by
      rw [← hQpair, ← hPpair, ← hzero, ← hLapPair]
    _ = GKEK.phaseLebesgueAdjointFor .forward U γ ε V y := by
      simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint]

/-- The adjoint of convolution by the even phase mollifier is convolution of the test (a step in the
proof of the mollified equation through the initial time). -/
theorem lionsAdjointMollifier_transpose_at {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (y : Phase d) :
    (∫ x, ψ x * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y ∂volume) =
      GKEK.phaseLebesgueAdjointFor .forward U γ ε (phaseMollify φ δ ψ) y := by
  have _hγ := hγ
  have _hε := hε
  have _hLip := hLip
  exact lionsMollifiedAdjointConvolutionPairing U γ ε φ hφ δ ψ hψ y

end GKEK.Internal.Cauchy

end
