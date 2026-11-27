/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.ForceMomentum
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseSmoothness
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.LaplacianKernel

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.Separation.Regular
import TauCeti.Analysis.Calculus.Gradient

/-! # The spatial adjoint equation for phase mollification -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution Laplacian
open scoped Pointwise

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem localChainAdjointKernelFDerivConvolution {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) (x v : Phase d) :
    fderiv ℝ (fun x => ∫ y, f y * k (x-y) ∂volume) x v =
      ∫ y, f y * fderiv ℝ k (x-y) v ∂volume := by
  haveI instCauchyAdjointKernelPhaseBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointKernelPhaseContinuousSMul : ContinuousSMul ℝ (Phase d) :=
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

private theorem localChainAdjointKernelCompactExtension {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (x : Phase d) (hx : x ∈ phaseδInterior D δ.1) :
    ∃ K f, IsCompact K ∧ Metric.closedBall x δ.1 ⊆ K ∧ K ⊆ D ∧
      f = K.indicator w ∧ Integrable f volume ∧
      phaseMollify φ δ w =ᶠ[𝓝 x] phaseMollify φ δ f := by
  classical
  let B : Set (Phase d) := Metric.closedBall x δ.1
  have hBcompact : IsCompact B := isCompact_closedBall x δ.1
  have hBD : B ⊆ D := hx
  obtain ⟨η, hη, hηD⟩ := hBcompact.exists_cthickening_subset_open hD hBD
  let K : Set (Phase d) := B + Metric.closedBall (0 : Phase d) (η / 2)
  have hKcompact : IsCompact K := by
    exact hBcompact.add (isCompact_closedBall (0 : Phase d) (η / 2))
  have hKD : K ⊆ D := by
    rintro y ⟨a, ha, b, hb, rfl⟩
    apply hηD
    have hdist : dist (a + b) a = dist b 0 := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    exact Metric.mem_cthickening_of_dist_le (a + b) a η B ha (by
      calc
        dist (a + b) a = dist b 0 := hdist
        _ ≤ η / 2 := Metric.mem_closedBall.mp hb
        _ ≤ η := by linarith)
  have hwK : IntegrableOn w K volume := hw.integrableOn_compact_subset hKD hKcompact
  let f : Phase d → ℝ := K.indicator w
  have hf : Integrable f volume := (integrable_indicator_iff hKcompact.measurableSet).2 hwK
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hreadsInK : ∀ x' ∈ Metric.ball x (η / 2), ∀ y,
      phaseMollifier φ δ (x' - y) ≠ 0 → y ∈ K := by
    intro x' hx' y hkernelNe
    have hkernelBall := hkernel.2.1 (subset_tsupport _ hkernelNe)
    have hdistxy : dist x' y ≤ δ.1 := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hkernelBall
    change y ∈ Metric.closedBall x δ.1 + Metric.closedBall (0 : Phase d) (η / 2)
    refine Set.mem_add.mpr ⟨y - (x' - x), ?_, x' - x, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      calc
        dist (y - (x' - x)) x = dist y x' := by
          rw [dist_eq_norm, dist_eq_norm]
          congr 1
          abel
        _ = dist x' y := dist_comm _ _
        _ ≤ δ.1 := hdistxy
    · rw [Metric.mem_closedBall]
      simpa [dist_eq_norm] using (Metric.mem_ball.mp hx').le
    · abel
  have hlocalEq : ∀ x' ∈ Metric.ball x (η / 2),
      phaseMollify φ δ w x' = phaseMollify φ δ f x' := by
    intro x' hx'
    unfold phaseMollify
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : y ∈ K
    · simp [f, hy]
    · have hkernelZero : phaseMollifier φ δ (x' - y) = 0 := by
        by_contra hne
        exact hy (hreadsInK x' hx' y hne)
      simp [f, hy, hkernelZero]
  have hnear : phaseMollify φ δ w =ᶠ[𝓝 x] phaseMollify φ δ f := by
    filter_upwards [Metric.ball_mem_nhds x (half_pos hη)] with x' hx'
    exact hlocalEq x' hx'
  exact ⟨K, f, hKcompact, fun y hy => Set.mem_add.mpr ⟨y, hy, 0,
      Metric.mem_closedBall_self (by positivity), by simp⟩,
    hKD, rfl, hf, hnear⟩

private theorem localChainAdjointKernelFDerivLocal {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (x : Phase d) (hx : x ∈ phaseδInterior D δ.1) (v : Phase d) :
    fderiv ℝ (phaseMollify φ δ w) x v =
      ∫ y, w y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
  obtain ⟨K, f, hK, hBK, hKD, hfdef, hf, hnear⟩ :=
    localChainAdjointKernelCompactExtension D hD φ hφ δ w hw x hx
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkCD : ContDiff ℝ ∞ (phaseMollifier φ δ) := hkernel.1.1
  have hderivLocal : fderiv ℝ (phaseMollify φ δ w) x v =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
    rw [hnear.fderiv_eq]
    change fderiv ℝ (fun z => ∫ y, f y * phaseMollifier φ δ (z-y) ∂volume) x v = _
    exact localChainAdjointKernelFDerivConvolution
      (phaseMollifier φ δ) hkCD hkernel.1.2 f hf.locallyIntegrable x v
  have hsupport : ∀ y ∉ K,
      fderiv ℝ (phaseMollifier φ δ) (x-y) v = 0 := by
    intro y hy
    have hnot : x-y ∉ tsupport (phaseMollifier φ δ) := by
      intro hz
      have hzball := hkernel.2.1 hz
      have hyB : y ∈ Metric.closedBall x δ.1 := by
        rw [Metric.mem_closedBall]
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using
          Metric.mem_closedBall.mp hzball
      exact hy (hBK hyB)
    exact congrArg (fun L : Phase d →L[ℝ] ℝ => L v)
      (fderiv_of_notMem_tsupport ℝ hnot)
  rw [hderivLocal]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ K
  · simp [hfdef, hy]
  · simp [hfdef, hy, hsupport y hy]

private theorem localChainAdjointKernelLapPTrace {d : ℕ} (g : Phase d → ℝ)
    (x : Phase d) :
    GKEK.lapP (fun z => g z.2) (0, x) =
      ∑ i : Fin d, iteratedFDeriv ℝ 2 (fun p : Pos d => g (Phase.mk x.q p)) x.p
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [GKEK.lapP]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (fun p : Pos d => g (Phase.mk x.q p)) (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply]

private theorem localChainAdjointKernelLapPLocal {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (x : Phase d) (hx : x ∈ phaseδInterior D δ.1) :
    GKEK.lapP (fun z => phaseMollify φ δ w z.2) (0, x) =
      ∫ y, w y * GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0, x-y) ∂volume := by
  obtain ⟨K, f, hK, hBK, hKD, hfdef, hf, hnear⟩ :=
    localChainAdjointKernelCompactExtension D hD φ hφ δ w hw x hx
  have hslice : (fun p : Pos d => phaseMollify φ δ w (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun p => phaseMollify φ δ f (Phase.mk x.q p)) := by
    have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
      have hcont : ContDiff ℝ 1 (fun p : Pos d => Phase.mk x.q p) := by
        change ContDiff ℝ 1 (fun p : Pos d => WithLp.toLp 2 (x.q, p))
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      have hxphase : Phase.mk x.q x.p = x := by
        apply WithLp.ofLp_injective
        rfl
      rw [← hxphase]
      exact hcont.continuous.continuousAt
    exact hnear.comp_tendsto hmap
  have hjet := hslice.iteratedFDeriv ℝ 2
  have hjetx := hjet.eq_of_nhds
  have hlapCongr : GKEK.lapP (fun z => phaseMollify φ δ w z.2) (0,x) =
      GKEK.lapP (fun z => phaseMollify φ δ f z.2) (0,x) := by
    rw [localChainAdjointKernelLapPTrace, localChainAdjointKernelLapPTrace]
    apply Finset.sum_congr rfl
    intro i hi
    exact congrArg (fun F : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Pos d) ℝ =>
      F ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]) hjetx
  rw [hlapCongr]
  rw [GKEK.Internal.Cauchy.lapP_phaseMollify φ hφ δ f hf x]
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelLapZero : ∀ y ∉ K,
      GKEK.lapP (fun z => phaseMollifier φ δ z.2) (0, x-y) = 0 := by
    intro y hy
    have hnot : x-y ∉ tsupport (phaseMollifier φ δ) := by
      intro hz
      have hzball := hkernel.2.1 hz
      have hyB : y ∈ Metric.closedBall x δ.1 := by
        rw [Metric.mem_closedBall]
        simpa [dist_eq_norm, norm_sub_rev] using Metric.mem_closedBall.mp hzball
      exact hy (hBK hyB)
    have hzero : phaseMollifier φ δ =ᶠ[𝓝 (x-y)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp hnot
    have hmap : Tendsto (fun p : Pos d => Phase.mk (x-y).q p)
        (𝓝 (x-y).p) (𝓝 (x-y)) := by
      have hcont : ContDiff ℝ 1 (fun p : Pos d => Phase.mk (x-y).q p) := by
        change ContDiff ℝ 1 (fun p : Pos d => WithLp.toLp 2 ((x-y).q, p))
        exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
      have hxphase : Phase.mk (x-y).q (x-y).p = x-y := by
        apply WithLp.ofLp_injective
        rfl
      rw [← hxphase]
      exact hcont.continuous.continuousAt
    have hzeroSlice : (fun p : Pos d => phaseMollifier φ δ
        (Phase.mk (x-y).q p)) =ᶠ[𝓝 (x-y).p] 0 := hzero.comp_tendsto hmap
    have hzeroJet := (hzeroSlice.iteratedFDeriv ℝ 2).eq_of_nhds
    rw [localChainAdjointKernelLapPTrace]
    simp [hzeroJet]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : y ∈ K
  · simp [hfdef, hy]
  · simp [hfdef, hy, hkernelLapZero y hy]

private theorem localChainAdjointKernelMomentumPartialFDeriv {d : ℕ}
    (f : Phase d → ℝ) (x : Phase d) (i : Fin d)
    (hf : DifferentiableAt ℝ f x) :
    phaseMomentumPartial f i x =
      fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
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
  have hcomp := hf.hasFDerivAt.comp x.p hP
  have hderiv := congrArg
    (fun L : Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hcomp.fderiv
  simpa [phaseMomentumPartial, P, Function.comp_def, hx, hiP,
    ContinuousLinearMap.comp_apply] using hderiv

private theorem localChainAdjointKernelGradientNegComp {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x : E) :
    gradient (fun y => f (-y)) x = -gradient f (-x) := by
  have hfun : (fun y : E => f (-y)) = fun y => f ((-1 : ℝ) • y) := by
    funext y
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem localChainAdjointKernelFDerivQSlice {d : ℕ}
    (f : Phase d → ℝ) (x : Phase d) (q : Pos d)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (Phase.mk q 0) =
      fderiv ℝ (fun y : Pos d => f (Phase.mk y x.p)) x.q q := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iQ : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Pos d) (Pos d))
  have hiQ (y : Pos d) : iQ y = Phase.mk y 0 := by simp [iQ, e, Phase.mk]
  let Q : Pos d → Phase d := fun y => Phase.mk y x.p
  have hQeq : Q = fun y => iQ y + Phase.mk 0 x.p := by
    funext y
    rw [hiQ]
    apply WithLp.ofLp_injective
    change (y, x.p) = (y, 0) + (0, x.p)
    simp
  have hQ : HasFDerivAt Q iQ x.q := by
    rw [hQeq]
    exact iQ.hasFDerivAt.add_const (Phase.mk 0 x.p)
  have hx : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hcomp := hf.hasFDerivAt.comp x.q hQ
  have hderiv := congrArg (fun L : Pos d →L[ℝ] ℝ => L q) hcomp.fderiv
  simpa [Q, Function.comp_def, hx, hiQ, ContinuousLinearMap.comp_apply] using hderiv.symm

private theorem localChainAdjointKernelFDerivPSlice {d : ℕ}
    (f : Phase d → ℝ) (x : Phase d) (p : Pos d)
    (hf : DifferentiableAt ℝ f x) :
    fderiv ℝ f x (Phase.mk 0 p) =
      fderiv ℝ (fun y : Pos d => f (Phase.mk x.q y)) x.p p := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let iP : Pos d →L[ℝ] Phase d :=
    e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ (Pos d) (Pos d))
  have hiP (y : Pos d) : iP y = Phase.mk 0 y := by simp [iP, e, Phase.mk]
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
  have hcomp := hf.hasFDerivAt.comp x.p hP
  have hderiv := congrArg (fun L : Pos d →L[ℝ] ℝ => L p) hcomp.fderiv
  simpa [P, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply] using hderiv.symm

set_option linter.style.haveILetI false in
private theorem localChainAdjointKernelPhaseFDerivSplit {d : ℕ}
    (f : Phase d → ℝ) (x : Phase d) (hf : DifferentiableAt ℝ f x)
    (q p : Pos d) :
    fderiv ℝ f x (Phase.mk q p) =
      inner ℝ q (GKEK.gradQ (fun z => f z.2) (0,x)) +
        inner ℝ p (GKEK.gradP (fun z => f z.2) (0,x)) := by
  haveI instCauchyAdjointKernelSplitIsBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointKernelSplitContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hq := localChainAdjointKernelFDerivQSlice f x q hf
  have hp := localChainAdjointKernelFDerivPSlice f x p hf
  have hqGrad : inner ℝ q (GKEK.gradQ (fun z => f z.2) (0,x)) =
      fderiv ℝ (fun y : Pos d => f (Phase.mk y x.p)) x.q q := by
    change inner ℝ q (gradient (fun y : Pos d => f (Phase.mk y x.p)) x.q) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  have hpGrad : inner ℝ p (GKEK.gradP (fun z => f z.2) (0,x)) =
      fderiv ℝ (fun y : Pos d => f (Phase.mk x.q y)) x.p p := by
    change inner ℝ p (gradient (fun y : Pos d => f (Phase.mk x.q y)) x.p) = _
    rw [real_inner_comm]
    exact inner_gradient_left
  have hphase : Phase.mk q p = Phase.mk q 0 + Phase.mk 0 p := by
    apply WithLp.ofLp_injective
    change (q, p) = (q, 0) + (0, p)
    simp
  calc
    fderiv ℝ f x (Phase.mk q p) =
        fderiv ℝ f x (Phase.mk q 0) + fderiv ℝ f x (Phase.mk 0 p) := by
          rw [hphase, map_add]
    _ = inner ℝ q (GKEK.gradQ (fun z => f z.2) (0,x)) +
        inner ℝ p (GKEK.gradP (fun z => f z.2) (0,x)) := by
          rw [hq, hp, ← hqGrad, ← hpGrad]

set_option linter.style.haveILetI false in
private def localChainAdjointKernelDriftCLM {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) :
    Phase d →L[ℝ] Phase d :=
  letI _instCauchyAdjointKernelDriftIsBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  letI _instCauchyAdjointKernelDriftContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let e : Phase d ≃ₗ[ℝ] Pos d × Pos d := WithLp.linearEquiv 2 ℝ (Pos d × Pos d)
  let s : (Pos d × Pos d) →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  let first : (Pos d × Pos d) →L[ℝ] Pos d := match direction with
    | .forward => s
    | .adjoint => -s
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prod first ((-γ) • s)).comp e.toContinuousLinearMap)

private theorem localChainAdjointKernelDriftCLMApply {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (x : Phase d) :
    localChainAdjointKernelDriftCLM direction γ x = linearDrift direction γ x := by
  cases direction <;> simp [localChainAdjointKernelDriftCLM, linearDrift,
    GKEK.Phase.p, GKEK.Phase.mk, WithLp.linearEquiv]

private theorem localChainAdjointKernelDriftSub {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (x y : Phase d) :
    linearDrift direction γ y =
      linearDrift direction γ x - linearDrift direction γ (x-y) := by
  rw [← localChainAdjointKernelDriftCLMApply direction γ y,
    ← localChainAdjointKernelDriftCLMApply direction γ x,
    ← localChainAdjointKernelDriftCLMApply direction γ (x-y), ← map_sub]
  congr 1
  abel

private theorem localChainAdjointKernelPhaseOperatorFormula {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (g : Phase d → ℝ) (x : Phase d) (hg : DifferentiableAt ℝ g x) :
    (if direction = .forward then
        GKEK.generator U γ ε (fun z => g z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => g z.2) (0,x)) =
      fderiv ℝ g x (linearDrift direction γ x) -
        (if direction = .forward then 1 else -1) *
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => g z.2) (0,x)) +
        γ * ε * GKEK.lapP (fun z => g z.2) (0,x) := by
  cases direction with
  | forward =>
      have h := localChainAdjointKernelPhaseFDerivSplit g x hg x.p (-γ • x.p)
      simp only [ite_true]
      rw [GKEK.generator]
      change inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0,x)) -
          inner ℝ (gradient U x.q + γ • x.p) (GKEK.gradP (fun z => g z.2) (0,x)) +
          γ * ε * GKEK.lapP (fun z => g z.2) (0,x) = _
      rw [show linearDrift .forward γ x = Phase.mk x.p (-γ • x.p) by rfl]
      rw [h]
      simp [inner_add_left, inner_smul_left]
      ring
  | adjoint =>
      have h := localChainAdjointKernelPhaseFDerivSplit g x hg (-x.p) (-γ • x.p)
      simp only [reduceCtorEq, ite_false]
      rw [GKEK.adjOp]
      change -inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0,x)) +
          inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => g z.2) (0,x)) +
          γ * ε * GKEK.lapP (fun z => g z.2) (0,x) = _
      rw [show linearDrift .adjoint γ x = Phase.mk (-x.p) (-γ • x.p) by rfl]
      rw [h]
      simp [inner_sub_left, inner_smul_left]
      ring

set_option linter.style.haveILetI false in
private theorem localChainAdjointKernelPhaseLebesgueDriftFormula {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (b : Phase d → ℝ)
    (hb : ContDiff ℝ 1 b) (x : Phase d) :
    inner ℝ (linearDrift direction γ x) (gradient b x) =
      if direction = .forward then
        inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
          γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x))
      else
        -inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
          γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x)) := by
  haveI instCauchyAdjointKernelDriftFormulaIsBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointKernelDriftFormulaContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  cases direction with
  | forward =>
      simp only [ite_true]
      have hderiv : inner ℝ (linearDrift .forward γ x) (gradient b x) =
          fderiv ℝ b x (Phase.mk x.p (-γ • x.p)) := by
        calc
          inner ℝ (linearDrift .forward γ x) (gradient b x) =
              inner ℝ (gradient b x) (linearDrift .forward γ x) :=
                real_inner_comm (gradient b x) (linearDrift .forward γ x)
          _ = fderiv ℝ b x (linearDrift .forward γ x) := inner_gradient_left
          _ = fderiv ℝ b x (Phase.mk x.p (-γ • x.p)) := rfl
      rw [hderiv]
      have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP b hb x x.p (-γ • x.p)
      simpa [inner_smul_left, inner_neg_left, sub_eq_add_neg] using h
  | adjoint =>
      simp only [reduceCtorEq, ite_false]
      have hderiv : inner ℝ (linearDrift .adjoint γ x) (gradient b x) =
          fderiv ℝ b x (Phase.mk (-x.p) (-γ • x.p)) := by
        calc
          inner ℝ (linearDrift .adjoint γ x) (gradient b x) =
              inner ℝ (gradient b x) (linearDrift .adjoint γ x) :=
                real_inner_comm (gradient b x) (linearDrift .adjoint γ x)
          _ = fderiv ℝ b x (linearDrift .adjoint γ x) := inner_gradient_left
          _ = fderiv ℝ b x (Phase.mk (-x.p) (-γ • x.p)) := rfl
      rw [hderiv]
      have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP b hb x (-x.p) (-γ • x.p)
      simpa [inner_smul_left, inner_neg_left, sub_eq_add_neg] using h

private theorem localChainAdjointKernelPhaseLebesgueFormula {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (b : Phase d → ℝ) (hb : ContDiff ℝ 1 b) (x : Phase d) :
    GKEK.phaseLebesgueAdjointFor direction U γ ε b x =
      -(inner ℝ (linearDrift direction γ x) (gradient b x) -
          γ * (d : ℝ) * b x) +
        (if direction = .forward then 1 else -1) *
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => b z.2) (0,x)) +
        γ * ε * GKEK.lapP (fun z => b z.2) (0,x) := by
  cases direction with
  | forward =>
      have hDrift0 := localChainAdjointKernelPhaseLebesgueDriftFormula .forward γ b hb x
      have hDrift : inner ℝ (linearDrift .forward γ x) (gradient b x) =
          inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x)) := by
        simpa using hDrift0
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, ite_true]
      rw [hDrift]
      simp only [inner_add_left, inner_smul_left]
      have hstar : (starRingEnd ℝ) γ = γ :=
        (starRingEnd_apply γ).trans (star_trivial γ)
      rw [hstar, sub_eq_add_neg]
      ring
  | adjoint =>
      have hDrift0 := localChainAdjointKernelPhaseLebesgueDriftFormula .adjoint γ b hb x
      have hDrift : inner ℝ (linearDrift .adjoint γ x) (gradient b x) =
          -inner ℝ x.p (GKEK.gradQ (fun z => b z.2) (0,x)) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0,x)) := by
        simpa using hDrift0
      simp only [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp, reduceCtorEq, ite_false]
      rw [hDrift]
      simp only [inner_sub_left, inner_smul_left]
      have hstar : (starRingEnd ℝ) γ = γ :=
        (starRingEnd_apply γ).trans (star_trivial γ)
      rw [hstar, sub_eq_add_neg]
      ring

private theorem localChainAdjointKernelForceDensityLocallyIntegrableOn {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) (w : Phase d → ℝ)
    (hw : LocallyIntegrableOn w D volume) :
    LocallyIntegrableOn (fun y : Phase d => w y • gradient U y.q) D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 (Pos d) (Pos d))
  let Q : Set (Pos d) := Phase.q '' K
  have hQcompact : IsCompact Q := hK.image hqcont
  have hqOpen : IsOpenMap (Phase.q : Phase d → Pos d) := by
    change IsOpenMap ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp
      (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  have hprojOpen : IsOpen (GKEK.projQ D) := hqOpen D hD
  have hQproj : Q ⊆ GKEK.projQ D := by
    rintro q ⟨y, hy, rfl⟩
    exact ⟨y, hKD hy, rfl⟩
  obtain ⟨L, hLcompact, _hLclosed, hQL, hLU⟩ :=
    exists_compact_closed_between hQcompact hprojOpen hQproj
  obtain ⟨Cgrad, hUbound⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hLcompact
      (hUloc.mono hLU)
  let C : ℝ := Cgrad
  have hC : 0 ≤ C := by exact_mod_cast Cgrad.2
  have hW : Integrable w (volume.restrict K) := hw.integrableOn_compact_subset hKD hK
  have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U (Phase.q y)))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp hqcont.measurable)
  have hgradAEM : AEStronglyMeasurable (fun y : Phase d => gradient U y.q)
      (volume.restrict K) :=
    hgradMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  let F : Phase d → Pos d := fun y => w y • gradient U y.q
  have hFAEM : AEStronglyMeasurable F (volume.restrict K) :=
    hW.aestronglyMeasurable.smul hgradAEM
  have hmajorant : Integrable (fun y => C * ‖w y‖) (volume.restrict K) := by
    simpa [C, mul_comm] using hW.norm.const_mul (Cgrad : ℝ)
  refine hmajorant.mono' hFAEM ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  have hyQ : y.q ∈ Q := ⟨y, hy, rfl⟩
  have hyInterior : y.q ∈ interior L := hQL hyQ
  have hyNhd : L ∈ 𝓝 y.q := mem_interior_iff_mem_nhds.mp hyInterior
  have hderivU : ‖fderiv ℝ U y.q‖ ≤ C := norm_fderiv_le_of_lipschitzOn ℝ hyNhd hUbound
  have hgradBound : ‖gradient U y.q‖ ≤ C := by
    calc
      ‖gradient U y.q‖ = ‖fderiv ℝ U y.q‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ C := hderivU
  calc
    ‖F y‖ = ‖w y‖ * ‖gradient U y.q‖ := norm_smul _ _
    _ ≤ ‖w y‖ * C := mul_le_mul_of_nonneg_left hgradBound (norm_nonneg _)
    _ = C * ‖w y‖ := by ring

private theorem localChainAdjointKernelForceComponentLocallyIntegrableOn {d : ℕ}
    (U : Pos d → ℝ) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U) (w : Phase d → ℝ)
    (hw : LocallyIntegrableOn w D volume) (i : Fin d) :
    LocallyIntegrableOn (fun y : Phase d => w y * gradient U y.q i) D volume := by
  let evi : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hcomp := evi.locallyIntegrableOn_comp
    (localChainAdjointKernelForceDensityLocallyIntegrableOn U D hD hUloc w hw)
  change LocallyIntegrableOn
    (fun y : Phase d => evi (w y • gradient U y.q)) D volume at hcomp
  have heq : (fun y : Phase d => evi (w y • gradient U y.q)) =
      fun y => w y * gradient U y.q i := by
    funext y
    simp [evi, smul_eq_mul]
  rw [heq] at hcomp
  exact hcomp

private theorem localChainAdjointKernelReflectedPartial {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x y : Phase d) (i : Fin d) :
    phaseMomentumPartial (fun z => phaseMollifier φ δ (x-z)) i y =
      -fderiv ℝ (phaseMollifier φ δ) (x-y)
        (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  let b : Phase d → ℝ := fun z => k (x-z)
  have hk : ContDiff ℝ ∞ k := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hb : ContDiff ℝ ∞ b := hk.comp (by fun_prop)
  have hpartial := localChainAdjointKernelMomentumPartialFDeriv b y i
    (hb.differentiable (by norm_num) y)
  have heven : ∀ z : Phase d, k (-z) = k z := by
    intro z
    simp [k, phaseMollifier, hφ.2.2.1]
  have hreflect : b = fun z => k (z-x) := by
    funext z
    dsimp [b]
    rw [show x-z = -(z-x) by abel, heven]
  have htranslate : fderiv ℝ b y = fderiv ℝ k (y-x) := by
    rw [hreflect]
    exact fderiv_comp_sub (𝕜 := ℝ) (f := k) x (x := y)
  have hnegative : fderiv ℝ k (x-y) = -fderiv ℝ k (y-x) := by
    have hfun : (fun z : Phase d => k ((-1 : ℝ) • z)) = k := by
      funext z
      simpa using heven z
    have h := fderiv_comp_smul (𝕜 := ℝ) (-1 : ℝ) (f := k) (x := x-y)
    rw [hfun] at h
    simpa using h
  change phaseMomentumPartial b i y = _ at hpartial
  rw [hpartial, htranslate]
  have hi := congrArg (fun L : Phase d →L[ℝ] ℝ => L
    (Phase.mk 0 (EuclideanSpace.single i 1))) hnegative
  simpa using congrArg Neg.neg hi.symm

private theorem localChainAdjointKernelPullbackCompact {d : ℕ}
    (k : Phase d → ℝ) (hk : Continuous k) (_hkc : HasCompactSupport k)
    (δ : ℝ) (hks : tsupport k ⊆ Metric.closedBall (0 : Phase d) δ)
    (x : Phase d) :
    Continuous (fun y => k (x-y)) ∧ HasCompactSupport (fun y => k (x-y)) ∧
      tsupport (fun y => k (x-y)) ⊆ Metric.closedBall x δ := by
  let H : Phase d → ℝ := fun y => k (x-y)
  have hmap : Continuous (fun y : Phase d => x-y) := by fun_prop
  have hH : Continuous H := hk.comp hmap
  have hpre : tsupport H ⊆ (fun y : Phase d => x-y) ⁻¹' tsupport k :=
    tsupport_comp_subset_preimage k hmap
  have hHsupport : tsupport H ⊆ Metric.closedBall x δ := by
    intro y hy
    have harg := hks (hpre hy)
    rw [Metric.mem_closedBall] at harg ⊢
    simpa [dist_eq_norm, norm_sub_rev] using harg
  have hHcompact : HasCompactSupport H := by
    change IsCompact (tsupport H)
    exact (isCompact_closedBall x δ).of_isClosed_subset (isClosed_tsupport H) hHsupport
  exact ⟨hH, hHcompact, hHsupport⟩

private theorem localChainAdjointKernelFDerivProfile {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (hkc : HasCompactSupport k)
    (δ : ℝ) (hks : tsupport k ⊆ Metric.closedBall (0 : Phase d) δ)
    (x v : Phase d) :
    Continuous (fun y => fderiv ℝ k (x-y) v) ∧
      HasCompactSupport (fun y => fderiv ℝ k (x-y) v) ∧
      tsupport (fun y => fderiv ℝ k (x-y) v) ⊆ Metric.closedBall x δ := by
  let k' : Phase d → ℝ := fun z => fderiv ℝ k z v
  have hk'cont : Continuous k' := by
    change Continuous (fun z => (fderiv ℝ k z) v)
    exact (hk.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hk'compact : HasCompactSupport k' := by
    exact hkc.fderiv_apply ℝ v
  have hk'support : tsupport k' ⊆ Metric.closedBall 0 δ := by
    exact (tsupport_fderiv_apply_subset ℝ v).trans hks
  exact localChainAdjointKernelPullbackCompact k' hk'cont hk'compact δ hk'support x

private theorem localChainAdjointKernelLapKernelProfile {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (_hkc : HasCompactSupport k)
    (δ : ℝ) (hks : tsupport k ⊆ Metric.closedBall (0 : Phase d) δ)
    (x : Phase d) :
    Continuous (fun y => GKEK.lapP (fun z => k z.2) (0, x-y)) ∧
      HasCompactSupport (fun y => GKEK.lapP (fun z => k z.2) (0, x-y)) ∧
      tsupport (fun y => GKEK.lapP (fun z => k z.2) (0, x-y)) ⊆
        Metric.closedBall x δ := by
  let L : Phase d → ℝ := fun z => GKEK.lapP (fun z => k z.2) (0,z)
  have htrace (z : Phase d) : L z = ∑ i : Fin d,
      iteratedFDeriv ℝ 2 k z
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] := by
    simpa [L] using lapP_eq_sum_iteratedFDeriv k (hk.of_le (by norm_num)) z
  have hiter : Continuous (iteratedFDeriv ℝ 2 k) := hk.continuous_iteratedFDeriv (by norm_num)
  have heval (i : Fin d) : Continuous (fun z : Phase d =>
      iteratedFDeriv ℝ 2 k z
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    exact ContinuousEval.continuous_eval.comp
      (hiter.prodMk (continuous_const : Continuous fun _ : Phase d =>
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]))
  have hLcont : Continuous L := by
    have hsum : Continuous (fun z : Phase d => ∑ i : Fin d,
        iteratedFDeriv ℝ 2 k z
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]) :=
      continuous_finsetSum _ (fun i hi => heval i)
    rw [show L = fun z => ∑ i : Fin d,
        iteratedFDeriv ℝ 2 k z
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)]
        from funext htrace]
    exact hsum
  have hLsupport : tsupport L ⊆ Metric.closedBall 0 δ := by
    change closure (Function.support L) ⊆ Metric.closedBall 0 δ
    apply closure_minimal _ Metric.isClosed_closedBall
    intro z hz
    by_contra hball
    have hnot : z ∉ tsupport k := by
      intro hz'
      exact hball (hks hz')
    have hnotIter : z ∉ tsupport (iteratedFDeriv ℝ 2 k) := by
      intro hz'
      exact hnot ((tsupport_iteratedFDeriv_subset (f := k) 2) hz')
    have hzero : iteratedFDeriv ℝ 2 k z = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnotIter).eq_of_nhds
    have hLzero : L z = 0 := by
      rw [htrace z]
      simp [hzero]
    exact (Function.mem_support.mp hz) hLzero
  have hLcompact : HasCompactSupport L := by
    change IsCompact (tsupport L)
    exact (isCompact_closedBall (0 : Phase d) δ).of_isClosed_subset
      (isClosed_tsupport L) hLsupport
  exact localChainAdjointKernelPullbackCompact L hLcont hLcompact δ hLsupport x

private theorem localChainAdjointKernelLapPReflection {d : ℕ}
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (x y : Phase d) :
    GKEK.lapP (fun z => (fun z' => k (x-z')) z.2) (0,y) =
      GKEK.lapP (fun z => k z.2) (0,x-y) := by
  classical
  let L : Phase d →L[ℝ] Phase d := (-1 : ℝ) • ContinuousLinearMap.id ℝ (Phase d)
  let eP (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)
  let b : Phase d → ℝ := fun z => k (x-z)
  let g : Phase d → ℝ := fun z => k (x+z)
  have hb : b = g ∘ L := by
    funext z
    simp [b, g, L]
    abel
  have hgb : ContDiff ℝ ∞ g := hk.comp (by fun_prop)
  have hbCD : ContDiff ℝ ∞ b := hk.comp (by fun_prop)
  have hiter := (L.iteratedFDeriv_comp_right (f := g) hgb y (i := 2) (by norm_num))
  have htraceB := lapP_eq_sum_iteratedFDeriv b (hbCD.of_le (by norm_num)) y
  have htraceK := lapP_eq_sum_iteratedFDeriv k (hk.of_le (by norm_num)) (x-y)
  rw [htraceB, htraceK]
  apply Finset.sum_congr rfl
  intro i hi
  have hshift : iteratedFDeriv ℝ 2 g (L y) = iteratedFDeriv ℝ 2 k (x + L y) := by
    exact iteratedFDeriv_comp_add_left 2 x (L y)
  have hEval : iteratedFDeriv ℝ 2 b y ![eP i,eP i] =
      iteratedFDeriv ℝ 2 k (x-y) ![eP i,eP i] := by
    rw [hb, hiter, hshift]
    have hLy : L y = -y := by simp [L]
    have hxy : x + L y = x-y := by rw [hLy]; abel
    rw [hxy]
    have hLe : L (eP i) = (-1 : ℝ) • eP i := by simp [L]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    have htuple : ![eP i,eP i] = fun _ : Fin 2 => eP i := by
      funext j
      fin_cases j <;> simp
    rw [htuple]
    change (iteratedFDeriv ℝ 2 k (x-y))
        (fun _ : Fin 2 => L (eP i)) =
      (iteratedFDeriv ℝ 2 k (x-y)) (fun _ : Fin 2 => eP i)
    rw [hLe]
    change (iteratedFDeriv ℝ 2 k (x-y)) (fun _ : Fin 2 =>
        (-1 : ℝ) • eP i) =
      (iteratedFDeriv ℝ 2 k (x-y)) (fun _ : Fin 2 => eP i)
    have hmul := (iteratedFDeriv ℝ 2 k (x-y)).map_smul_univ
      (fun _ : Fin 2 => (-1 : ℝ)) (fun _ : Fin 2 => eP i)
    simpa using hmul
  exact hEval

set_option linter.style.haveILetI false in
private theorem localChainAdjointKernelGradPCoordinate {d : ℕ}
    (b : Phase d → ℝ) (x : Phase d) (i : Fin d) :
    (GKEK.gradP (fun z => b z.2) (0,x)) i = phaseMomentumPartial b i x := by
  haveI instCauchyAdjointKernelCoordIsBoundedSMul : IsBoundedSMul ℝ (Pos d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointKernelCoordContinuousSMul : ContinuousSMul ℝ (Pos d) :=
    IsBoundedSMul.continuousSMul
  change gradient (fun p : Pos d => b (Phase.mk x.q p)) x.p i = _
  calc
    gradient (fun p : Pos d => b (Phase.mk x.q p)) x.p i =
        inner ℝ (gradient (fun p : Pos d => b (Phase.mk x.q p)) x.p)
          (EuclideanSpace.single i 1) := by
            rw [EuclideanSpace.inner_single_right]
            simp
    _ = fderiv ℝ (fun p : Pos d => b (Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) := inner_gradient_left
    _ = phaseMomentumPartial b i x := rfl

private theorem localChainAdjointKernelProductIntegrable {d : ℕ}
    (D : Set (Phase d)) (_hD : IsOpen D) (x : Phase d) (δ : ℝ)
    (hx : Metric.closedBall x δ ⊆ D) (g : Phase d → ℝ)
    (hg : LocallyIntegrableOn g D volume) (H : Phase d → ℝ)
    (hH : Continuous H) (hHc : HasCompactSupport H)
    (hHs : tsupport H ⊆ Metric.closedBall x δ) :
    Integrable (fun y => g y * H y) volume := by
  let K : Set (Phase d) := Metric.closedBall x δ
  have hKcompact : IsCompact K := isCompact_closedBall x δ
  have hGK : IntegrableOn g K volume := hg.integrableOn_compact_subset hx hKcompact
  let gK : Phase d → ℝ := K.indicator g
  have hgK : Integrable gK volume :=
    (integrable_indicator_iff hKcompact.measurableSet).2 hGK
  have hHtop : MemLp H ⊤ volume := hH.memLp_top_of_hasCompactSupport hHc volume
  have hprod : Integrable (fun y => H y * gK y) volume := hgK.mul_of_top_right hHtop
  have heq : (fun y => g y * H y) =ᵐ[volume] fun y => H y * gK y := by
    filter_upwards [] with y
    by_cases hy : y ∈ K
    · simp [gK, hy]
      ring
    · have hHzero : H y = 0 := by
        by_contra hne
        exact hy (hHs (subset_tsupport H hne))
      simp [gK, hy, hHzero]
  exact hprod.congr heq.symm

private theorem localChainAdjointKernelCommutatorCompact {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    Continuous (commutatorKernel direction γ φ δ) ∧
      HasCompactSupport (commutatorKernel direction γ φ δ) ∧
      tsupport (commutatorKernel direction γ φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρsupport : tsupport ρ ⊆ Metric.closedBall 0 δ.1 :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1
  have hgrad : Continuous (gradient ρ) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ ρ)
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (hρ.continuous_fderiv (by simp))
  have hdrift : Continuous (linearDrift direction γ : Phase d → Phase d) :=
    (localChainAdjointKernelDriftCLM direction γ).continuous.congr
      (fun x => localChainAdjointKernelDriftCLMApply direction γ x)
  have hcont : Continuous (commutatorKernel direction γ φ δ) := by
    unfold commutatorKernel linearDriftDerivative
    exact (continuous_inner.comp (hdrift.prodMk hgrad)).sub
      (continuous_const.mul hρ.continuous)
  have hsupport : tsupport (commutatorKernel direction γ φ δ) ⊆ tsupport ρ := by
    change closure (Function.support (commutatorKernel direction γ φ δ)) ⊆ tsupport ρ
    apply closure_minimal _ (isClosed_tsupport ρ)
    intro x hx
    by_contra hnot
    have hρzero : ρ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
    have hderiv : fderiv ℝ ρ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hgradzero : gradient ρ x = 0 := by simp [gradient, hderiv]
    have hkernel : commutatorKernel direction γ φ δ x = 0 := by
      simp [commutatorKernel, linearDriftDerivative, ρ, hρzero, hgradzero]
    exact (Function.mem_support.mp hx) hkernel
  have hcompact : HasCompactSupport (commutatorKernel direction γ φ δ) := by
    change IsCompact (tsupport (commutatorKernel direction γ φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (hsupport.trans hρsupport)
  exact ⟨hcont, hcompact, hsupport.trans hρsupport⟩


set_option linter.style.haveILetI false in
private theorem localChainAdjointKernelDriftIdentity {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x y : Phase d) :
    -(inner ℝ (linearDrift direction γ y)
        (gradient (fun z => phaseMollifier φ δ (x-z)) y) -
      γ * (d : ℝ) * phaseMollifier φ δ (x-y)) =
      fderiv ℝ (phaseMollifier φ δ) (x-y) (linearDrift direction γ x) -
        commutatorKernel direction γ φ δ (x-y) := by
  haveI instCauchyAdjointKernelDriftIdIsBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointKernelDriftIdContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let k : Phase d → ℝ := phaseMollifier φ δ
  let b : Phase d → ℝ := fun z => k (x-z)
  have heven : ∀ z : Phase d, k (-z) = k z := by
    intro z
    simp [k, phaseMollifier, hφ.2.2.1]
  have hreflect : b = fun z => k (z-x) := by
    funext z
    dsimp [b]
    rw [show x-z = -(z-x) by abel, heven]
  have htranslate : fderiv ℝ b y = fderiv ℝ k (y-x) := by
    rw [hreflect]
    exact fderiv_comp_sub (𝕜 := ℝ) (f := k) x (x := y)
  have hnegative : fderiv ℝ k (x-y) = -fderiv ℝ k (y-x) := by
    have hfun : (fun z : Phase d => k ((-1 : ℝ) • z)) = k := by
      funext z
      simpa using heven z
    have h := fderiv_comp_smul (𝕜 := ℝ) (-1 : ℝ) (f := k) (x := x-y)
    rw [hfun] at h
    simpa using h
  have hreflect : fderiv ℝ b y = -fderiv ℝ k (x-y) := by
    rw [htranslate]
    have h := congrArg Neg.neg hnegative
    simpa using h.symm
  have hinnerB : inner ℝ (linearDrift direction γ y) (gradient b y) =
      fderiv ℝ b y (linearDrift direction γ y) := by
    rw [real_inner_comm]
    exact inner_gradient_left
  have hinnerK : inner ℝ (linearDrift direction γ (x-y)) (gradient k (x-y)) =
      fderiv ℝ k (x-y) (linearDrift direction γ (x-y)) := by
    rw [real_inner_comm]
    exact inner_gradient_left
  have hdrift := localChainAdjointKernelDriftSub direction γ x y
  have hD : fderiv ℝ k (x-y) (linearDrift direction γ y) =
      fderiv ℝ k (x-y) (linearDrift direction γ x) -
        fderiv ℝ k (x-y) (linearDrift direction γ (x-y)) := by
    rw [hdrift]
    exact map_sub (fderiv ℝ k (x-y)) _ _
  change -(inner ℝ (linearDrift direction γ y) (gradient b y) -
      γ * (d : ℝ) * k (x-y)) = _
  rw [hinnerB, hreflect]
  unfold commutatorKernel linearDriftDerivative
  simp only [neg_apply]
  rw [hinnerK, hD]
  dsimp [k]
  ring

private theorem localChainAdjointKernelLinearDriftSmul {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ c : ℝ) (x : Phase d) :
    linearDrift direction γ (c • x) = c • linearDrift direction γ x := by
  cases direction <;> simp only [linearDrift, GKEK.Phase.p, GKEK.Phase.mk]
  all_goals rw [← WithLp.toLp_smul]
  all_goals apply congrArg (WithLp.toLp 2)
  all_goals ext <;> simp [smul_smul, mul_comm, mul_assoc]

private theorem localChainAdjointKernelLinearDriftNeg {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (x : Phase d) :
    linearDrift direction γ (-x) = -linearDrift direction γ x := by
  rw [show -x = (-1 : ℝ) • x by simp, localChainAdjointKernelLinearDriftSmul]
  simp

set_option linter.style.haveILetI false in
private theorem localChainAdjointKernelCommutatorKernelEven {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x : Phase d) :
    commutatorKernel direction γ φ δ (-x) = commutatorKernel direction γ φ δ x := by
  haveI instCauchyAdjointKernelEvenIsBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointKernelEvenContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let k : Phase d → ℝ := phaseMollifier φ δ
  have heven : ∀ z : Phase d, k (-z) = k z := by
    intro z
    simp [k, phaseMollifier, hφ.2.2.1]
  have hgrad : gradient k (-x) = -gradient k x := by
    have hfun : (fun y : Phase d => k (-y)) = k := funext heven
    have h := localChainAdjointKernelGradientNegComp k x
    rw [hfun] at h
    simpa using (congrArg Neg.neg h).symm
  change inner ℝ (linearDrift direction γ (-x)) (gradient k (-x)) -
      γ * (d : ℝ) * k (-x) = _
  rw [localChainAdjointKernelLinearDriftNeg, hgrad, heven]
  simp [commutatorKernel, linearDriftDerivative, k]

private theorem localChainAdjointKernelCommutatorConvolution {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (D : Set (Phase d)) (hD : IsOpen D)
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume)
    (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D) :
    commutator (fun z : ℝ × Phase d => w z.2) direction γ φ δ 0 x =
      ∫ y, w y * commutatorKernel direction γ φ δ (x-y) ∂volume := by
  let K : Phase d → ℝ := commutatorKernel direction γ φ δ
  let T : Phase d → ℝ := fun y => K (x-y)
  obtain ⟨hKcont, hKcompact, hKsupport⟩ :=
    localChainAdjointKernelCommutatorCompact direction γ φ hφ δ
  have hT := localChainAdjointKernelPullbackCompact K hKcont hKcompact δ.1 hKsupport x
  have hprod := localChainAdjointKernelProductIntegrable D hD x δ.1 hx w hw T
    hT.1 hT.2.1 hT.2.2
  have hTintegrable : Integrable T volume := hT.1.integrable_of_hasCompactSupport hT.2.1
  have hconst : Integrable (fun y : Phase d => w x * T y) volume := hTintegrable.const_mul (w x)
  have hmean : ∫ y : Phase d, T y ∂volume = 0 := by
    calc
      ∫ y, T y ∂volume = ∫ y, K y ∂volume := by
        calc
          ∫ y, K (x-y) ∂volume = ∫ y, K (y-x) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun y => by
              change K (x-y) = K (y-x)
              calc
                K (x-y) = K (-(y-x)) := by congr 1; abel
                _ = K (y-x) := by
                  simpa [K] using
                    localChainAdjointKernelCommutatorKernelEven direction γ φ hφ δ (y-x)
          _ = ∫ y, K y ∂volume := integral_sub_right_eq_self K x
      _ = 0 := commutatorKernel_meanZero direction γ φ hφ δ
  change (∫ y, (w y - w x) * K (x-y) ∂volume) = _
  calc
    (∫ y, (w y - w x) * K (x-y) ∂volume) =
        ∫ y, w y * T y - w x * T y ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by simp [T, K]; ring
    _ = (∫ y, w y * T y ∂volume) - ∫ y, w x * T y ∂volume :=
      integral_sub hprod hconst
    _ = ∫ y, w y * T y ∂volume := by
      rw [integral_const_mul, hmean]
      simp

private theorem localChainAdjointKernelMomentumKernelProfile {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (x : Phase d) (i : Fin d) :
    Continuous (fun y => phaseMomentumPartial (fun z => phaseMollifier φ δ (x-z)) i y) ∧
      HasCompactSupport (fun y => phaseMomentumPartial
        (fun z => phaseMollifier φ δ (x-z)) i y) ∧
      tsupport (fun y => phaseMomentumPartial
        (fun z => phaseMollifier φ δ (x-z)) i y) ⊆ Metric.closedBall x δ.1 := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hk : ContDiff ℝ ∞ k := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hkc : HasCompactSupport k := (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hks : tsupport k ⊆ Metric.closedBall 0 δ.1 :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1
  obtain ⟨hDcont, hDcompact, hDsupport⟩ :=
    localChainAdjointKernelFDerivProfile k hk hkc δ.1 hks x
      (Phase.mk 0 (EuclideanSpace.single i 1))
  have hEq : (fun y => phaseMomentumPartial (fun z => phaseMollifier φ δ (x-z)) i y) =
      fun y => -fderiv ℝ k (x-y) (Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext y
    exact localChainAdjointKernelReflectedPartial φ hφ δ x y i
  rw [hEq]
  exact ⟨hDcont.neg, hDcompact.neg, by simpa using hDsupport⟩

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): Pairing the reflected
mollifier's Lebesgue adjoint with `w` gives the selected kinetic operator on the phase
mollification, minus the drift commutator plus the signed momentum divergence of the force
commutator. -/
theorem localChainAdjointKernelEquation {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d))
    (hD : IsOpen D) (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w : Phase d → ℝ) (hw : LocallyIntegrableOn w D volume) :
    let F := fun z : ℝ × Phase d => forceCommutator U φ δ (fun y => w y.2) 0 z.2
    ∀ x ∈ phaseδInterior D δ.1,
      (∫ y, w y * phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x-y₀)) y ∂volume) =
        (if direction = .forward then generator U γ ε else adjOp U γ ε)
          (fun z => phaseMollify φ δ w z.2) (0,x)
          - commutator (fun z => w z.2) direction γ φ δ 0 x
          + (if direction = .forward then 1 else -1) *
              momentumDivergence F (0,x) := by
  dsimp only
  intro x hx
  have _hγε : 0 < γ * ε := mul_pos hγ hε
  let k : Phase d → ℝ := phaseMollifier φ δ
  let a : Phase d → ℝ := phaseMollify φ δ w
  let b : Phase d → ℝ := fun y => k (x-y)
  let σ : ℝ := if direction = .forward then 1 else -1
  let Dker : Phase d → ℝ := fun y =>
    fderiv ℝ k (x-y) (linearDrift direction γ x)
  let Cker : Phase d → ℝ := fun y => commutatorKernel direction γ φ δ (x-y)
  let Pker : Phase d → ℝ := fun y =>
    inner ℝ (gradient U y.q) (GKEK.gradP (fun z => b z.2) (0,y))
  let Lker : Phase d → ℝ := fun y => GKEK.lapP (fun z => k z.2) (0,x-y)
  let H : Fin d → Phase d → ℝ := fun i y => w y * gradient U y.q i
  let P : Fin d → Phase d → ℝ := fun i y => phaseMomentumPartial b i y
  let F : ℝ × Phase d → Pos d := fun z =>
    forceCommutator U φ δ (fun y => w y.2) 0 z.2
  have hO := phaseδInterior_geometry D hD δ
  have hxD : Metric.closedBall x δ.1 ⊆ D := hx
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkCD : ContDiff ℝ ∞ k := by simpa [k] using hk.1.1
  have hkc : HasCompactSupport k := by simpa [k] using hk.1.2
  have hks : tsupport k ⊆ Metric.closedBall 0 δ.1 := by simpa [k] using hk.2.1
  have hbCD : ContDiff ℝ ∞ b := by
    dsimp [b, k]
    exact hk.1.1.comp (by fun_prop)
  have haOn : ContDiffOn ℝ ∞ a (phaseδInterior D δ.1) := by
    simpa [a] using
      phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ w hw
  have haDiff : DifferentiableAt ℝ a x :=
    (haOn.differentiableOn (by norm_num) x hx).differentiableAt (hO.1.mem_nhds hx)
  have hDriftProfile := localChainAdjointKernelFDerivProfile k hkCD hkc δ.1 hks x
    (linearDrift direction γ x)
  have hDint := localChainAdjointKernelProductIntegrable D hD x δ.1 hxD w hw Dker
    hDriftProfile.1 hDriftProfile.2.1 hDriftProfile.2.2
  obtain ⟨hCcont, hCcompact, hCsupport⟩ :=
    localChainAdjointKernelCommutatorCompact direction γ φ hφ δ
  have hCprofile := localChainAdjointKernelPullbackCompact (commutatorKernel direction γ φ δ)
    hCcont hCcompact δ.1 hCsupport x
  have hCint := localChainAdjointKernelProductIntegrable D hD x δ.1 hxD w hw Cker
    hCprofile.1 hCprofile.2.1 hCprofile.2.2
  have hLprofile := localChainAdjointKernelLapKernelProfile k hkCD hkc δ.1 hks x
  have hLint := localChainAdjointKernelProductIntegrable D hD x δ.1 hxD w hw Lker
    hLprofile.1 hLprofile.2.1 hLprofile.2.2
  have hHloc (i : Fin d) : LocallyIntegrableOn (H i) D volume := by
    simpa [H] using
      localChainAdjointKernelForceComponentLocallyIntegrableOn U D hD hUloc w hw i
  have hPprofile (i : Fin d) := localChainAdjointKernelMomentumKernelProfile φ hφ δ x i
  have hPint (i : Fin d) : Integrable (fun y => H i y * P i y) volume := by
    exact localChainAdjointKernelProductIntegrable D hD x δ.1 hxD (H i) (hHloc i)
      (P i) (hPprofile i).1 (hPprofile i).2.1 (hPprofile i).2.2
  have hsumInt : Integrable (fun y => ∑ i : Fin d, H i y * P i y) volume :=
    integrable_finsetSum Finset.univ (fun i hi => hPint i)
  have hinnerPoint (y : Phase d) : w y * Pker y =
      ∑ i : Fin d, H i y * P i y := by
    let basis := EuclideanSpace.basisFun (Fin d) ℝ
    have hbasis := basis.sum_inner_mul_inner (gradient U y.q)
      (GKEK.gradP (fun z => b z.2) (0,y))
    have hcoord (i : Fin d) :
        inner ℝ (gradient U y.q) (basis i) *
          inner ℝ (basis i) (GKEK.gradP (fun z => b z.2) (0,y)) =
        gradient U y.q i * P i y := by
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      have hleft : inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (GKEK.gradP (fun z => b z.2) (0,y)) =
          (GKEK.gradP (fun z => b z.2) (0,y)) i := by
        rw [EuclideanSpace.inner_single_left]
        simp
      rw [hleft, localChainAdjointKernelGradPCoordinate]
      simp [P]
    have hsum : inner ℝ (gradient U y.q)
        (GKEK.gradP (fun z => b z.2) (0,y)) =
        ∑ i : Fin d, gradient U y.q i * P i y := by
      simpa only [hcoord] using hbasis.symm
    calc
      w y * Pker y = w y *
          (∑ i : Fin d, gradient U y.q i * P i y) := by
            dsimp [Pker]
            rw [hsum]
      _ = ∑ i : Fin d, (w y * gradient U y.q i) * P i y := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i : Fin d, H i y * P i y := by simp [H]
  have hPkerInt : Integrable (fun y => w y * Pker y) volume :=
    hsumInt.congr (Filter.Eventually.of_forall fun y => (hinnerPoint y).symm)
  have hPIntegral :
      (∫ y, w y * Pker y ∂volume) =
        -(∑ i : Fin d, phaseMomentumPartial
          (phaseMollify φ δ (H i)) i x) := by
    have hcomponent (i : Fin d) :
        (∫ y, H i y * P i y ∂volume) =
          -phaseMomentumPartial (phaseMollify φ δ (H i)) i x := by
      have hHiOn : ContDiffOn ℝ ∞ (phaseMollify φ δ (H i))
          (phaseδInterior D δ.1) :=
        phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ (H i) (hHloc i)
      have hHiDiff : DifferentiableAt ℝ (phaseMollify φ δ (H i)) x :=
        (hHiOn.differentiableOn (by norm_num) x hx).differentiableAt (hO.1.mem_nhds hx)
      have hpartial : phaseMomentumPartial (phaseMollify φ δ (H i)) i x =
          ∫ y, H i y * fderiv ℝ k (x-y)
            (Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
        calc
          phaseMomentumPartial (phaseMollify φ δ (H i)) i x =
              fderiv ℝ (phaseMollify φ δ (H i)) x
                (Phase.mk 0 (EuclideanSpace.single i 1)) :=
                  localChainAdjointKernelMomentumPartialFDeriv
                    (phaseMollify φ δ (H i)) x i hHiDiff
          _ = ∫ y, H i y * fderiv ℝ k (x-y)
              (Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume :=
                localChainAdjointKernelFDerivLocal D hD φ hφ δ (H i) (hHloc i)
                  x hx (Phase.mk 0 (EuclideanSpace.single i 1))
      calc
        ∫ y, H i y * P i y ∂volume =
            ∫ y, -(H i y * fderiv ℝ k (x-y)
              (Phase.mk 0 (EuclideanSpace.single i 1))) ∂volume := by
                apply integral_congr_ae
                exact Filter.Eventually.of_forall fun y => by
                  change H i y * phaseMomentumPartial b i y = _
                  rw [localChainAdjointKernelReflectedPartial φ hφ δ x y i]
                  ring
        _ = -(∫ y, H i y * fderiv ℝ k (x-y)
              (Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume) := integral_neg _
        _ = -phaseMomentumPartial (phaseMollify φ δ (H i)) i x := by rw [hpartial]
    calc
      ∫ y, w y * Pker y ∂volume =
          ∑ i : Fin d, ∫ y, H i y * P i y ∂volume := by
            calc
              ∫ y, w y * Pker y ∂volume =
                  ∫ y, ∑ i : Fin d, H i y * P i y ∂volume := by
                    apply integral_congr_ae
                    exact Filter.Eventually.of_forall fun y => hinnerPoint y
              _ = ∑ i : Fin d, ∫ y, H i y * P i y ∂volume :=
                    integral_finsetSum _ (fun i hi => hPint i)
      _ = ∑ i : Fin d, -phaseMomentumPartial
            (phaseMollify φ δ (H i)) i x := by
              apply Finset.sum_congr rfl
              intro i hi
              exact hcomponent i
      _ = -(∑ i : Fin d, phaseMomentumPartial
            (phaseMollify φ δ (H i)) i x) := by simp
  have hForceFormula : momentumDivergence F (0,x) =
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => a z.2) (0,x)) -
        ∑ i : Fin d, phaseMomentumPartial (phaseMollify φ δ (H i)) i x := by
    have h := (localChainForceMomentumOnInterior U D hD hUloc φ hφ δ w hw).2 x hx
    simpa [F, a, H] using h
  have hPfinal : (∫ y, w y * Pker y ∂volume) =
      momentumDivergence F (0,x) -
        inner ℝ (gradient U x.q) (GKEK.gradP (fun z => a z.2) (0,x)) := by
    rw [hPIntegral, hForceFormula]
    ring
  have hderivative : fderiv ℝ a x (linearDrift direction γ x) =
      ∫ y, w y * Dker y ∂volume := by
    simpa [a, Dker, k] using
      localChainAdjointKernelFDerivLocal D hD φ hφ δ w hw x hx
        (linearDrift direction γ x)
  have hcommutator : commutator (fun z => w z.2) direction γ φ δ 0 x =
      ∫ y, w y * Cker y ∂volume := by
    simpa [Cker] using
      localChainAdjointKernelCommutatorConvolution direction γ φ hφ δ D hD w hw x hxD
  have hbaseInt : Integrable (fun y => w y * Dker y - w y * Cker y) volume :=
    hDint.sub hCint
  have hbase : (∫ y, w y * Dker y - w y * Cker y ∂volume) =
      fderiv ℝ a x (linearDrift direction γ x) -
        commutator (fun z => w z.2) direction γ φ δ 0 x := by
    rw [integral_sub hDint hCint, hderivative, hcommutator]
  have hlap : GKEK.lapP (fun z => a z.2) (0,x) =
      ∫ y, w y * Lker y ∂volume := by
    simpa [a, Lker, k] using
      localChainAdjointKernelLapPLocal D hD φ hφ δ w hw x hx
  have hoperator (y : Phase d) :
      phaseLebesgueAdjointFor direction U γ ε (fun y₀ => k (x-y₀)) y =
        Dker y - Cker y + σ * Pker y + γ * ε * Lker y := by
    have hformula := localChainAdjointKernelPhaseLebesgueFormula U γ ε direction
      (fun z => k (x-z)) (hbCD.of_le (by norm_num)) y
    calc
      phaseLebesgueAdjointFor direction U γ ε (fun y₀ => k (x-y₀)) y =
          -(inner ℝ (linearDrift direction γ y)
              (gradient (fun z => k (x-z)) y) - γ * (d : ℝ) * k (x-y)) +
            σ * inner ℝ (gradient U y.q)
              (GKEK.gradP (fun z : ℝ × Phase d => k (x-z.2)) (0,y)) +
            γ * ε * GKEK.lapP (fun z : ℝ × Phase d => k (x-z.2)) (0,y) := by
            simpa [σ, k] using hformula
      _ = Dker y - Cker y + σ * Pker y + γ * ε * Lker y := by
        rw [localChainAdjointKernelDriftIdentity direction γ φ hφ δ x y,
          localChainAdjointKernelLapPReflection k hkCD x y]
  have hσPint : Integrable (fun y => σ * (w y * Pker y)) volume := hPkerInt.const_mul σ
  have hεLint : Integrable (fun y => γ * ε * (w y * Lker y)) volume := hLint.const_mul (γ * ε)
  have hotherInt : Integrable
      (fun y => σ * (w y * Pker y) + γ * ε * (w y * Lker y)) volume :=
    hσPint.add hεLint
  have hsplit :
      (∫ y, w y * phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => k (x-y₀)) y ∂volume) =
        (∫ y, w y * Dker y ∂volume) - (∫ y, w y * Cker y ∂volume) +
          σ * (∫ y, w y * Pker y ∂volume) +
          γ * ε * (∫ y, w y * Lker y ∂volume) := by
    calc
      _ = ∫ y, (w y * Dker y - w y * Cker y) +
          (σ * (w y * Pker y) + γ * ε * (w y * Lker y)) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun y => by
              change w y * phaseLebesgueAdjointFor direction U γ ε
                (fun y₀ => k (x-y₀)) y = _
              rw [hoperator y]
              ring
      _ = (∫ y, w y * Dker y - w y * Cker y ∂volume) +
          ∫ y, σ * (w y * Pker y) + γ * ε * (w y * Lker y) ∂volume :=
            integral_add hbaseInt hotherInt
      _ = _ := by
        rw [integral_sub hDint hCint, integral_add hσPint hεLint,
          integral_const_mul, integral_const_mul]
        ring
  calc
    (∫ y, w y * phaseLebesgueAdjointFor direction U γ ε
      (fun y₀ => phaseMollifier φ δ (x-y₀)) y ∂volume) =
        fderiv ℝ a x (linearDrift direction γ x) -
          commutator (fun z => w z.2) direction γ φ δ 0 x +
          σ * (momentumDivergence F (0,x) -
            inner ℝ (gradient U x.q) (GKEK.gradP (fun z => a z.2) (0,x))) +
          γ * ε * GKEK.lapP (fun z => a z.2) (0,x) := by
      simpa [k, a, hbase, hderivative, hcommutator, hPfinal, hlap] using hsplit
    _ = (if direction = .forward then generator U γ ε else adjOp U γ ε)
          (fun z => a z.2) (0,x) -
          commutator (fun z => w z.2) direction γ φ δ 0 x +
          (if direction = .forward then 1 else -1) * momentumDivergence F (0,x) := by
      cases direction with
      | forward =>
          simp only [σ, inner_gradient_left, ↓reduceIte, one_mul]
          have hformula : generator U γ ε (fun z => a z.2) (0,x) =
              fderiv ℝ a x (linearDrift .forward γ x) -
                inner ℝ (gradient U x.q) (GKEK.gradP (fun z => a z.2) (0,x)) +
                γ * ε * GKEK.lapP (fun z => a z.2) (0,x) := by
            simpa using localChainAdjointKernelPhaseOperatorFormula U γ ε
              .forward a x haDiff
          rw [hformula]
          simp only [inner_gradient_left]
          ring
      | adjoint =>
          simp only [σ, inner_gradient_left, reduceCtorEq, ↓reduceIte, neg_mul, one_mul]
          have hformula : adjOp U γ ε (fun z => a z.2) (0,x) =
              fderiv ℝ a x (linearDrift .adjoint γ x) +
                inner ℝ (gradient U x.q) (GKEK.gradP (fun z => a z.2) (0,x)) +
                γ * ε * GKEK.lapP (fun z => a z.2) (0,x) := by
            simpa using localChainAdjointKernelPhaseOperatorFormula U γ ε
              .adjoint a x haDiff
          rw [hformula]
          simp only [inner_gradient_left]
          ring

end GKEK.Internal.Cauchy

end
