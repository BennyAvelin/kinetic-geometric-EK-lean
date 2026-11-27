/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Momentum derivative formula for phase mollification
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff Convolution

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem lionsPhaseMollifyFDerivIntegral {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (x v : Phase d) :
    fderiv ℝ (phaseMollify φ δ f) x v =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
  haveI instCauchyLionsPhaseMollifierDerivativeBoundedSMul :
      IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyLionsPhaseMollifierDerivativeContinuousSMul :
      ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelCD : ContDiff ℝ 1 (phaseMollifier φ δ) :=
    hkernel.1.1.of_le (by norm_num)
  have hderiv := hkernel.1.2.hasFDerivAt_convolution_right L hf hkernelCD x
  have hfun : (fun z => phaseMollify φ δ f z) =
      f ⋆[L, volume] phaseMollifier φ δ := by
    funext z
    rfl
  have hderiv' : HasFDerivAt (fun z => phaseMollify φ δ f z)
      ((f ⋆[L.precompR (Phase d), volume]
        fderiv ℝ (phaseMollifier φ δ)) x) x :=
    hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (congrFun hfun z).symm)
  have hFderiv : fderiv ℝ (fun z => phaseMollify φ δ f z) x =
      (f ⋆[L.precompR (Phase d), volume]
        fderiv ℝ (phaseMollifier φ δ)) x := hderiv'.fderiv
  rw [hFderiv]
  rw [convolution_precompR_apply L hf (hkernel.1.2.fderiv ℝ)
    (hkernel.1.1.continuous_fderiv (by norm_num)) x v]
  rfl

set_option linter.style.haveILetI false in
/-- The phase mollification is smooth and its momentum gradient is the convolution with the
derivative of the reflected kernel (the full slab convergence step in the proof of the initial-value
chain rule for the L² weak class ). -/
theorem lionsPhaseMollifyGradPFormula {d : ℕ} (f : Phase d → ℝ)
    (hf : LocallyIntegrable f volume) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) ∧
      ∀ (x : Phase d) (i : Fin d),
        GKEK.gradP (fun z : ℝ × Phase d => phaseMollify φ δ f z.2) (0,x) i =
          -∫ y, f y * GKEK.phaseMomentumPartial
            (fun w => phaseMollifier φ δ (x - w)) i y ∂volume := by
  haveI instCauchyLionsPhaseMollifierFormulaBoundedSMul :
      IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyLionsPhaseMollifierFormulaContinuousSMul :
      ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelCD : ContDiff ℝ ∞ (phaseMollifier φ δ) := hkernel.1.1
  have hkernelCompact : HasCompactSupport (phaseMollifier φ δ) := hkernel.1.2
  have hkernelCD1 : ContDiff ℝ 1 (phaseMollifier φ δ) :=
    hkernelCD.of_le (by norm_num)
  have hconvolution : phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext z
    rfl
  have hsmooth : ContDiff ℝ ∞ (phaseMollify φ δ f) := by
    rw [hconvolution]
    exact hkernelCompact.contDiff_convolution_right
      (ContinuousLinearMap.mul ℝ ℝ) hf hkernelCD
  refine ⟨hsmooth, ?_⟩
  intro x i
  let v : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  have hderivIntegral := lionsPhaseMollifyFDerivIntegral φ hφ δ f hf x v
  have hreflectedSmooth :
      ContDiff ℝ 1 (fun w : Phase d => phaseMollifier φ δ (x-w)) :=
    hkernelCD1.comp (by fun_prop)
  have hreflectedMomentum (y : Phase d) :
      GKEK.phaseMomentumPartial
          (fun w => phaseMollifier φ δ (x-w)) i y =
        fderiv ℝ (fun w : Phase d => phaseMollifier φ δ (x-w)) y v := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun w : Phase d => phaseMollifier φ δ (x-w)) hreflectedSmooth y 0
      (EuclideanSpace.single i 1)
    have hinner : inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP
          (fun z : ℝ × Phase d => phaseMollifier φ δ (x-z.2)) (0,y)) =
        GKEK.phaseMomentumPartial
          (fun w => phaseMollifier φ δ (x-w)) i y := by
      change inner ℝ (EuclideanSpace.single i 1)
          (gradient (fun p : Pos d =>
            phaseMollifier φ δ (x - Phase.mk y.q p)) y.p) = _
      rw [real_inner_comm]
      exact inner_gradient_left
    have hsplit' : fderiv ℝ
        (fun w : Phase d => phaseMollifier φ δ (x-w)) y v =
          inner ℝ (EuclideanSpace.single i 1)
            (GKEK.gradP
              (fun z : ℝ × Phase d => phaseMollifier φ δ (x-z.2)) (0,y)) := by
      simpa [v] using hsplit
    exact hinner.symm.trans hsplit'.symm
  have hchain : ∀ y : Phase d,
      fderiv ℝ (fun w : Phase d => phaseMollifier φ δ (x-w)) y v =
        -fderiv ℝ (phaseMollifier φ δ) (x-y) v := by
    intro y
    have hsub : HasFDerivAt (fun z : Phase d => x-z)
        (-ContinuousLinearMap.id ℝ (Phase d)) y := by
      simpa using (hasFDerivAt_id y).const_sub x
    have hkAt : DifferentiableAt ℝ (phaseMollifier φ δ) (x-y) :=
      (hkernelCD1.differentiable (by norm_num)).differentiableAt
    have hcomp := hkAt.hasFDerivAt.comp y hsub
    have heval := congrArg (fun L : Phase d →L[ℝ] ℝ => L v) hcomp.fderiv
    simpa [ContinuousLinearMap.comp_apply, Function.comp_def] using heval
  have hchain' (y : Phase d) :
      fderiv ℝ (phaseMollifier φ δ) (x-y) v =
        -fderiv ℝ (fun w : Phase d => phaseMollifier φ δ (x-w)) y v := by
    linarith [hchain y]
  have hgradCoordinate :
      GKEK.gradP (fun z : ℝ × Phase d => phaseMollify φ δ f z.2) (0,x) i =
        fderiv ℝ (phaseMollify φ δ f) x v := by
    have hsplit := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (phaseMollify φ δ f) (hsmooth.of_le (by norm_num)) x 0
      (EuclideanSpace.single i 1)
    have hsplit' : fderiv ℝ (phaseMollify φ δ f) x v =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP
            (fun z : ℝ × Phase d => phaseMollify φ δ f z.2) (0,x)) := by
      simpa [v] using hsplit
    calc
      GKEK.gradP (fun z : ℝ × Phase d => phaseMollify φ δ f z.2) (0,x) i =
          inner ℝ (EuclideanSpace.single i 1)
            (GKEK.gradP
              (fun z : ℝ × Phase d => phaseMollify φ δ f z.2) (0,x)) := by
                rw [EuclideanSpace.inner_single_left]
                simp
      _ = fderiv ℝ (phaseMollify φ δ f) x v := hsplit'.symm
  calc
    GKEK.gradP (fun z : ℝ × Phase d => phaseMollify φ δ f z.2) (0,x) i =
        fderiv ℝ (phaseMollify φ δ f) x v := hgradCoordinate
    _ = ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume :=
          hderivIntegral
    _ = -∫ y, f y * GKEK.phaseMomentumPartial
          (fun w => phaseMollifier φ δ (x-w)) i y ∂volume := by
            rw [show (fun y => f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v) =
                fun y => -(f y * GKEK.phaseMomentumPartial
                  (fun w => phaseMollifier φ δ (x-w)) i y) by
                  funext y
                  rw [hchain' y, hreflectedMomentum y]
                  ring]
            rw [integral_neg]

end GKEK.Internal.Cauchy

end
