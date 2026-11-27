/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.AdjointKernelTranspose
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

/-!
# Fubini pairing for the mollified adjoint slice
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff ENNReal Laplacian Pointwise

namespace GKEK.Internal.Cauchy

private theorem lionsAdjointSliceKernel_iteratedFDerivTwo {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x v : Phase d) :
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
private theorem lionsAdjointSliceKernel_translateFDeriv {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x y v : Phase d) :
    fderiv ℝ (fun z => g (z-x)) y v = fderiv ℝ g (y-x) v := by
  haveI instCauchyAdjointSliceFirstBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointSliceFirstContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hshift (z : Phase d) : HasFDerivAt (fun w : Phase d => w-x)
      (ContinuousLinearMap.id ℝ (Phase d)) z := by
    simpa using (hasFDerivAt_id z).sub_const x
  have hcomp := (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
    (x := y-x) |>.comp y (hshift y)
  change fderiv ℝ (g ∘ (fun z : Phase d => z-x)) y v = _
  simpa [hshift y] using congrArg (fun L : Phase d →L[ℝ] ℝ => L v) hcomp.fderiv

set_option linter.style.haveILetI false in
private theorem lionsAdjointSliceKernel_translateIteratedFDerivTwo {d : ℕ}
    (g : Phase d → ℝ) (hg : ContDiff ℝ ∞ g) (x y v : Phase d) :
    iteratedFDeriv ℝ 2 (fun z => g (z-x)) y ![v, v] =
      fderiv ℝ (fun z => fderiv ℝ g z v) (y-x) v := by
  haveI instCauchyAdjointSliceTranslateBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyAdjointSliceTranslateContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  have hshift (z : Phase d) : HasFDerivAt (fun w : Phase d => w-x)
      (ContinuousLinearMap.id ℝ (Phase d)) z := by
    simpa using (hasFDerivAt_id z).sub_const x
  have hfirst (z : Phase d) :
      fderiv ℝ (fun w => g (w-x)) z = fderiv ℝ g (z-x) := by
    ext u
    have hcomp := (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := z-x) |>.comp z (hshift z)
    change fderiv ℝ (g ∘ (fun w : Phase d => w-x)) z u = _
    simpa [hshift z] using congrArg (fun L : Phase d →L[ℝ] ℝ => L u) hcomp.fderiv
  have hG : ContDiff ℝ ∞ (fun z : Phase d => fderiv ℝ g z v) :=
    (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hshiftSecond (z : Phase d) :
      fderiv ℝ (fun w => fderiv ℝ g (w-x) v) z v =
        fderiv ℝ (fun w => fderiv ℝ g w v) (z-x) v := by
    have hcomp := (hG.differentiable (by simp)).differentiableAt.hasFDerivAt
      (x := z-x) |>.comp z (hshift z)
    change fderiv ℝ ((fun w : Phase d => fderiv ℝ g w v) ∘
      (fun w : Phase d => w-x)) z v = _
    simpa [hshift z] using congrArg (fun L : Phase d →L[ℝ] ℝ => L v) hcomp.fderiv
  calc
    iteratedFDeriv ℝ 2 (fun z => g (z-x)) y ![v, v] =
        fderiv ℝ (fun z => fderiv ℝ (fun w => g (w-x)) z v) y v := by
          exact lionsAdjointSliceKernel_iteratedFDerivTwo
            (fun z => g (z-x)) (hg.comp (by fun_prop)) y v
    _ = fderiv ℝ (fun z => fderiv ℝ g (z-x) v) y v := by
      have hfun : (fun z : Phase d => fderiv ℝ (fun w => g (w-x)) z v) =
          fun z => fderiv ℝ g (z-x) v := by
        funext z
        exact congrArg (fun L : Phase d →L[ℝ] ℝ => L v) (hfirst z)
      rw [hfun]
    _ = fderiv ℝ (fun z => fderiv ℝ g z v) (y-x) v := hshiftSecond y

private def lionsAdjointSliceKernelExpr {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (x y : Phase d) : ℝ :=
  -(fderiv ℝ (phaseMollifier φ δ) (y-x) (Phase.mk y.p 0)) +
    fderiv ℝ (phaseMollifier φ δ) (y-x)
      (Phase.mk 0 (gradient U y.q + γ • y.p)) +
    γ * (d : ℝ) * phaseMollifier φ δ (y-x) +
    γ * ε * Finset.univ.sum (fun i : Fin d =>
      iteratedFDeriv ℝ 2 (phaseMollifier φ δ) (y-x)
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)])

private theorem lionsAdjointSliceKernel_eq_expr {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x y : Phase d) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z => phaseMollifier φ δ (x-z)) y =
      lionsAdjointSliceKernelExpr U γ ε φ δ x y := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρeven (z : Phase d) : ρ (-z) = ρ z :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.2 z
  have hKernelEven (a : Phase d) : (fun z => ρ (a-z)) = fun z => ρ (z-a) := by
    funext z
    rw [show a-z = -(z-a) by abel]
    exact hρeven (z-a)
  have hKernelCD : ContDiff ℝ ∞ (fun z : Phase d => ρ (x-z)) :=
    hρ.comp (by fun_prop)
  have hKernelCD1 : ContDiff ℝ 1 (fun z : Phase d => ρ (x-z)) :=
    hKernelCD.of_le (by norm_num)
  have hKernelCD2 : ContDiff ℝ 2 (fun z : Phase d => ρ (x-z)) :=
    hKernelCD.of_le (by norm_num)
  let qdir : Phase d := Phase.mk y.p 0
  let pdir : Phase d := Phase.mk 0 (gradient U y.q + γ • y.p)
  have hQkernel :
      inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
        fderiv ℝ ρ (y-x) qdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) hKernelCD1 y y.p 0
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y qdir =
        inner ℝ y.p (GKEK.gradQ (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa [qdir] using hs
    calc
      _ = fderiv ℝ (fun z : Phase d => ρ (x-z)) y qdir := hsplit.symm
      _ = fderiv ℝ (fun z : Phase d => ρ (z-x)) y qdir := by
        exact congrArg (fun f : Phase d → ℝ => fderiv ℝ f y qdir) (hKernelEven x)
      _ = fderiv ℝ ρ (y-x) qdir :=
        lionsAdjointSliceKernel_translateFDeriv ρ hρ x y qdir
  have hPkernel :
      inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) =
        fderiv ℝ ρ (y-x) pdir := by
    have hs := phase_fderiv_eq_inner_gradQ_add_inner_gradP
      (fun z : Phase d => ρ (x-z)) hKernelCD1 y 0 (gradient U y.q + γ • y.p)
    have hsplit : fderiv ℝ (fun z : Phase d => ρ (x-z)) y pdir =
        inner ℝ (gradient U y.q + γ • y.p)
          (GKEK.gradP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y)) := by
      simpa [pdir] using hs
    calc
      _ = fderiv ℝ (fun z : Phase d => ρ (x-z)) y pdir := hsplit.symm
      _ = fderiv ℝ (fun z : Phase d => ρ (z-x)) y pdir := by
        exact congrArg (fun f : Phase d → ℝ => fderiv ℝ f y pdir) (hKernelEven x)
      _ = fderiv ℝ ρ (y-x) pdir :=
        lionsAdjointSliceKernel_translateFDeriv ρ hρ x y pdir
  let eP : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  have hLapKernel :
      GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i] := by
    simpa [eP] using lapP_eq_sum_iteratedFDeriv
      (fun z => ρ (x-z)) hKernelCD2 y
  have hLap :
      GKEK.lapP (fun z : ℝ × Phase d => ρ (x-z.2)) (0,y) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 ρ (y-x) ![eP i, eP i] := by
    rw [hLapKernel]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      iteratedFDeriv ℝ 2 (fun z => ρ (x-z)) y ![eP i, eP i] =
          iteratedFDeriv ℝ 2 (fun z => ρ (z-x)) y ![eP i, eP i] := by
            exact congrArg (fun f : Phase d → ℝ =>
              iteratedFDeriv ℝ 2 f y ![eP i, eP i]) (hKernelEven x)
      _ = fderiv ℝ (fun z => fderiv ℝ ρ z (eP i)) (y-x) (eP i) :=
        lionsAdjointSliceKernel_translateIteratedFDerivTwo ρ hρ x y (eP i)
      _ = iteratedFDeriv ℝ 2 ρ (y-x) ![eP i, eP i] :=
        (lionsAdjointSliceKernel_iteratedFDerivTwo ρ hρ (y-x) (eP i)).symm
  have hSum :
      (∑ i : Fin d, iteratedFDeriv ℝ 2 ρ (y-x) ![eP i, eP i]) =
        Finset.univ.sum (fun i : Fin d =>
          iteratedFDeriv ℝ 2 ρ (y-x)
            ![Phase.mk 0 (EuclideanSpace.single i 1),
              Phase.mk 0 (EuclideanSpace.single i 1)]) := by
    apply Finset.sum_congr rfl
    intro i hi
    rfl
  have hzero : ρ (x-y) = ρ (y-x) := by
    rw [show x-y = -(y-x) by abel]
    exact hρeven (y-x)
  simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, lionsAdjointSliceKernelExpr, ρ,
    qdir, pdir, hQkernel, hPkernel, hLap, hSum, hzero]

private theorem lionsAdjointSliceKernelExpr_measurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (hφ : IsPhaseMollifier φ) :
    Measurable (fun z : Phase d × Phase d =>
      lionsAdjointSliceKernelExpr U γ ε φ δ z.1 z.2) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hDρ : Continuous (fun z => fderiv ℝ ρ z) :=
    hρ.continuous_fderiv (by norm_num)
  have hD₂ρ : Continuous (fun z => iteratedFDeriv ℝ 2 ρ z) :=
    hρ.continuous_iteratedFDeriv (by norm_num)
  have harg : Continuous (fun z : Phase d × Phase d => z.2-z.1) := by fun_prop
  have hDρ' : Measurable (fun z : Phase d × Phase d => fderiv ℝ ρ (z.2-z.1)) :=
    (hDρ.comp harg).measurable
  have hqPhase : Continuous (fun y : Phase d => y.q) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ENNReal) (Pos d) (Pos d))
  have hpPhase : Continuous (fun y : Phase d => y.p) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ENNReal) (Pos d) (Pos d))
  have hq : Continuous (fun z : Phase d × Phase d => z.2.q) :=
    hqPhase.comp continuous_snd
  have hp : Continuous (fun z : Phase d × Phase d => z.2.p) :=
    hpPhase.comp continuous_snd
  have hgrad : Measurable (fun z : Phase d × Phase d => gradient U z.2.q) := by
    change Measurable (fun z : Phase d × Phase d => (InnerProductSpace.toDual ℝ (Pos d)).symm
      (fderiv ℝ U (z.2.q)))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp hq.measurable)
  have hmkQ : Continuous (fun p : Pos d => Phase.mk p 0) := by
    change Continuous (WithLp.toLp 2 ∘ fun p : Pos d => (p, 0))
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
      (continuous_id.prodMk continuous_const)
  have hmkP : Continuous (fun p : Pos d => Phase.mk 0 p) := by
    change Continuous (WithLp.toLp 2 ∘ fun p : Pos d => (0, p))
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
      (continuous_const.prodMk continuous_id)
  have hqdir : Continuous (fun z : Phase d × Phase d => Phase.mk z.2.p 0) :=
    hmkQ.comp hp
  have hpdir : Measurable (fun z : Phase d × Phase d =>
      Phase.mk 0 (gradient U z.2.q + γ • z.2.p)) := by
    have hcoef : Measurable (fun z : Phase d × Phase d =>
        gradient U z.2.q + γ • z.2.p) := hgrad.add (hp.measurable.const_smul γ)
    exact hmkP.measurable.comp hcoef
  have hQterm : Measurable (fun z : Phase d × Phase d =>
      fderiv ℝ ρ (z.2-z.1) (Phase.mk z.2.p 0)) := by
    have hEval : Continuous (fun p : (Phase d →L[ℝ] ℝ) × Phase d => p.1 p.2) :=
      Continuous.clm_apply continuous_fst continuous_snd
    exact hEval.measurable.comp (hDρ'.prodMk hqdir.measurable)
  have hPterm : Measurable (fun z : Phase d × Phase d =>
      fderiv ℝ ρ (z.2-z.1)
        (Phase.mk 0 (gradient U z.2.q + γ • z.2.p))) := by
    have hEval : Continuous (fun p : (Phase d →L[ℝ] ℝ) × Phase d => p.1 p.2) :=
      Continuous.clm_apply continuous_fst continuous_snd
    exact hEval.measurable.comp (hDρ'.prodMk hpdir)
  let eP : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  have hHessianTerm (i : Fin d) : Continuous (fun z : Phase d × Phase d =>
      iteratedFDeriv ℝ 2 ρ (z.2-z.1) ![eP i, eP i]) := by
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => Phase d) ℝ
      ![eP i, eP i]).continuous.comp (hD₂ρ.comp harg)
  have hHessian : Continuous (fun z : Phase d × Phase d =>
      ∑ i : Fin d, iteratedFDeriv ℝ 2 ρ (z.2-z.1) ![eP i, eP i]) := by
    apply continuous_finsetSum
    intro i hi
    exact hHessianTerm i
  have hρ' : Continuous (fun z : Phase d × Phase d => ρ (z.2-z.1)) :=
    hρ.continuous.comp harg
  change Measurable (fun z : Phase d × Phase d =>
    -fderiv ℝ ρ (z.2-z.1) (Phase.mk z.2.p 0) +
      fderiv ℝ ρ (z.2-z.1) (Phase.mk 0 (gradient U z.2.q + γ • z.2.p)) +
      γ * (d : ℝ) * ρ (z.2-z.1) +
      γ * ε * Finset.univ.sum (fun i : Fin d =>
        iteratedFDeriv ℝ 2 ρ (z.2-z.1) ![eP i, eP i]))
  have hrest := (hρ'.measurable.const_mul (γ * (d : ℝ))).add
    (hHessian.measurable.const_mul (γ * ε))
  convert (hQterm.neg.add hPterm).add hrest using 1
  funext z
  dsimp
  ring

private theorem lionsAdjointSliceKernel_eq_zero_of_shift_not_mem
    {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x y : Phase d)
    (hshift : y - x ∉ tsupport (phaseMollifier φ δ)) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y = 0 := by
  have hρzero : phaseMollifier φ δ (y-x) = 0 := by
    have hns : y-x ∉ Function.support (phaseMollifier φ δ) := fun hs =>
      hshift (subset_tsupport _ hs)
    exact Function.notMem_support.mp hns
  have hDzero : fderiv ℝ (phaseMollifier φ δ) (y-x) = 0 :=
    fderiv_of_notMem_tsupport ℝ hshift
  have hD₂zero : iteratedFDeriv ℝ 2 (phaseMollifier φ δ) (y-x) = 0 := by
    have hns : y-x ∉ Function.support (iteratedFDeriv ℝ 2 (phaseMollifier φ δ)) :=
      fun hs => hshift (support_iteratedFDeriv_subset 2 hs)
    exact Function.notMem_support.mp hns
  rw [lionsAdjointSliceKernel_eq_expr U γ ε φ hφ δ x y]
  simp [lionsAdjointSliceKernelExpr, hDzero, hD₂zero, hρzero]

private theorem lionsAdjointSliceKernel_zero_outside_neighborhood
    {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (K N : Set (Phase d))
    (hN : N = K + Metric.closedBall (0 : Phase d) δ.1)
    (x y : Phase d) (hx : x ∈ K) (hy : y ∉ N) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => phaseMollifier φ δ (x-z)) y = 0 := by
  apply lionsAdjointSliceKernel_eq_zero_of_shift_not_mem U γ ε φ hφ δ x y
  intro hshift
  apply hy
  rw [hN]
  apply Set.mem_add.mpr
  refine ⟨x, hx, y-x, ?_, ?_⟩
  · have hball := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1 hshift
    rw [Metric.mem_closedBall, dist_zero_right] at hball ⊢
    exact hball
  · abel

private theorem lionsAdjointSliceKernelExpr_bound_compact {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hLip : LocallyLipschitz U) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ})
    (N : Set (Phase d)) (hN : IsCompact N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, y ∈ N →
      |lionsAdjointSliceKernelExpr U γ ε φ δ x y| ≤ C := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let D₁ : Phase d → Phase d →L[ℝ] ℝ := fderiv ℝ ρ
  let D₂ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => Phase d) ℝ :=
    iteratedFDeriv ℝ 2 ρ
  have hρTest := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hρ : ContDiff ℝ ∞ ρ := by exact hρTest.1.1
  have hρc : HasCompactSupport ρ := hρTest.1.2
  obtain ⟨C₀', hC₀'⟩ := hρ.continuous.bounded_above_of_compact_support hρc
  let C₀ := max C₀' 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  have hρbound (z : Phase d) : ‖ρ z‖ ≤ C₀ := (hC₀' z).trans (le_max_left _ _)
  have hD₁cont : Continuous D₁ := hρ.continuous_fderiv (by norm_num)
  have hD₁c : HasCompactSupport D₁ := hρc.fderiv ℝ
  obtain ⟨C₁', hC₁'⟩ := hD₁cont.bounded_above_of_compact_support hD₁c
  let C₁ := max C₁' 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hD₁bound (z : Phase d) : ‖D₁ z‖ ≤ C₁ := (hC₁' z).trans (le_max_left _ _)
  have hD₂cont : Continuous D₂ := hρ.continuous_iteratedFDeriv (by norm_num)
  have hD₂c : HasCompactSupport D₂ := hρc.iteratedFDeriv 2
  obtain ⟨C₂', hC₂'⟩ := hD₂cont.bounded_above_of_compact_support hD₂c
  let C₂ := max C₂' 0
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have hD₂bound (z : Phase d) : ‖D₂ z‖ ≤ C₂ := (hC₂' z).trans (le_max_left _ _)
  have hpCont : Continuous (fun y : Phase d => y.p) := by
    change Continuous (Prod.snd ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
  obtain ⟨P', hP'⟩ := hN.exists_bound_of_continuousOn hpCont.continuousOn
  let P := max P' 0
  have hP : 0 ≤ P := le_max_right _ _
  have hpbound {y : Phase d} (hy : y ∈ N) : ‖y.p‖ ≤ P :=
    (hP' y hy).trans (le_max_left _ _)
  have hqCont : Continuous (fun y : Phase d => y.q) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
  let Nq : Set (Pos d) := Phase.q '' N
  have hNq : IsCompact Nq := hN.image hqCont
  obtain ⟨Gₙ, hGₙ⟩ := exists_norm_gradient_le_on_compact U Set.univ Nq
    isOpen_univ hNq (Set.subset_univ _) ((locallyLipschitzOn_univ).2 hLip)
  let G : ℝ := Gₙ
  have hG : 0 ≤ G := by exact_mod_cast Gₙ.property
  have hgradbound {y : Phase d} (hy : y ∈ N) : ‖gradient U y.q‖ ≤ G := by
    have h := hGₙ y.q ⟨y, hy, rfl⟩
    exact_mod_cast h
  have hvector {y : Phase d} (hy : y ∈ N) :
      ‖gradient U y.q + γ • y.p‖ ≤ G + |γ| * P := by
    calc
      ‖gradient U y.q + γ • y.p‖ ≤
          ‖gradient U y.q‖ + ‖γ • y.p‖ := norm_add_le _ _
      _ ≤ G + |γ| * P := by
        rw [norm_smul]
        exact add_le_add (hgradbound hy)
          (mul_le_mul_of_nonneg_left (hpbound hy) (abs_nonneg γ))
  have hqterm {x y : Phase d} (hy : y ∈ N) :
      |D₁ (y-x) (Phase.mk y.p 0)| ≤ C₁ * P := by
    calc
      |D₁ (y-x) (Phase.mk y.p 0)| =
          ‖D₁ (y-x) (Phase.mk y.p 0)‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖D₁ (y-x)‖ * ‖Phase.mk y.p 0‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖D₁ (y-x)‖ * ‖y.p‖ := by simp [Phase.mk]
      _ ≤ C₁ * ‖y.p‖ := mul_le_mul_of_nonneg_right (hD₁bound _) (norm_nonneg _)
      _ ≤ C₁ * P := mul_le_mul_of_nonneg_left (hpbound hy) hC₁
  have hpterm {x y : Phase d} (hy : y ∈ N) :
      |D₁ (y-x) (Phase.mk 0 (gradient U y.q + γ • y.p))| ≤
        C₁ * (G + |γ| * P) := by
    calc
      |D₁ (y-x) (Phase.mk 0 (gradient U y.q + γ • y.p))| =
          ‖D₁ (y-x) (Phase.mk 0 (gradient U y.q + γ • y.p))‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ ‖D₁ (y-x)‖ * ‖Phase.mk 0 (gradient U y.q + γ • y.p)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ = ‖D₁ (y-x)‖ * ‖gradient U y.q + γ • y.p‖ := by simp [Phase.mk]
      _ ≤ C₁ * ‖gradient U y.q + γ • y.p‖ :=
        mul_le_mul_of_nonneg_right (hD₁bound _) (norm_nonneg _)
      _ ≤ C₁ * (G + |γ| * P) := mul_le_mul_of_nonneg_left (hvector hy) hC₁
  let eP : Fin d → Phase d := fun i => Phase.mk 0 (EuclideanSpace.single i 1)
  have heP (i : Fin d) : ‖eP i‖ = 1 := by simp [eP, Phase.mk]
  have hHterm (i : Fin d) (z : Phase d) :
      |D₂ z ![eP i, eP i]| ≤ C₂ := by
    rw [← Real.norm_eq_abs]
    calc
      ‖D₂ z ![eP i, eP i]‖ ≤ ‖D₂ z‖ * ∏ j : Fin 2, ‖![eP i, eP i] j‖ :=
        ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖D₂ z‖ := by simp [heP i]
      _ ≤ C₂ := hD₂bound z
  have hHsum (z : Phase d) :
      |∑ i : Fin d, D₂ z ![eP i, eP i]| ≤ (d : ℝ) * C₂ := by
    calc
      |∑ i : Fin d, D₂ z ![eP i, eP i]| ≤
          ∑ i : Fin d, |D₂ z ![eP i, eP i]| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, C₂ := by
        apply Finset.sum_le_sum
        intro i hi
        exact hHterm i z
      _ = (d : ℝ) * C₂ := by simp
  let C := C₁ * P + C₁ * (G + |γ| * P) +
    |γ * (d : ℝ)| * C₀ + |γ * ε| * ((d : ℝ) * C₂)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro x y hy
    let qterm := D₁ (y-x) (Phase.mk y.p 0)
    let pterm := D₁ (y-x) (Phase.mk 0 (gradient U y.q + γ • y.p))
    let zterm := γ * (d : ℝ) * ρ (y-x)
    let lterm := γ * ε * ∑ i : Fin d, D₂ (y-x) ![eP i, eP i]
    have htriangle : |(-qterm + pterm + zterm) + lterm| ≤
        |qterm| + |pterm| + |zterm| + |lterm| := by
      calc
        |(-qterm + pterm + zterm) + lterm| ≤
            |-qterm + pterm + zterm| + |lterm| := abs_add_le _ _
        _ ≤ |-qterm + pterm| + |zterm| + |lterm| := by
          have ht := abs_add_le (-qterm + pterm) zterm
          nlinarith
        _ ≤ |qterm| + |pterm| + |zterm| + |lterm| := by
          have ht := abs_add_le (-qterm) pterm
          simpa [abs_neg] using add_le_add_right ht (|zterm| + |lterm|)
    have hzterm : |zterm| ≤ |γ * (d : ℝ)| * C₀ := by
      dsimp [zterm]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [ρ] using hρbound (y-x)) (abs_nonneg _)
    have hlterm : |lterm| ≤ |γ * ε| * ((d : ℝ) * C₂) := by
      dsimp [lterm]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hHsum (y-x)) (abs_nonneg _)
    dsimp [qterm, pterm, C]
    have hExpr : lionsAdjointSliceKernelExpr U γ ε φ δ x y =
        -qterm + pterm + zterm + lterm := by
      simp [lionsAdjointSliceKernelExpr, D₁, D₂, ρ, eP, qterm, pterm,
        zterm, lterm, add_assoc]
    rw [hExpr]
    nlinarith [htriangle, hqterm (x := x) hy, hpterm (x := x) hy, hzterm, hlterm]

/- The two integrations are exchanged only after compact support and local integrability give an
integrable product kernel. The pointwise transpose then identifies the inner x-pairing. -/

/-- A step in the proof of the mollified equation through the initial time; Fubini transfers the
spatially mollified Lebesgue-adjoint pairing to the adjoint of the mollified test. -/
theorem lionsAdjointMollifier_slicePairing {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (w : Phase d → ℝ) (hw : LocallyIntegrable w volume)
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    (∫ x, ψ x * (∫ y, w y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun y₀ => phaseMollifier φ δ (x-y₀)) y ∂volume) ∂volume) =
      ∫ y, w y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (phaseMollify φ δ ψ) y ∂volume := by
  classical
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  let K : Set (Phase d) := tsupport ψ
  let N : Set (Phase d) := K + Metric.closedBall (0 : Phase d) δ.1
  let Kprod : Set (Phase d × Phase d) := K ×ˢ N
  let kernel : Phase d → Phase d → ℝ := fun x y =>
    GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun y₀ => ρ (x-y₀)) y
  let F : Phase d × Phase d → ℝ := fun z => ψ z.1 * (w z.2 * kernel z.1 z.2)
  let W : Phase d → ℝ := N.indicator w
  let A : Phase d × Phase d → ℝ := Kprod.indicator (fun z => kernel z.1 z.2)
  have hK : IsCompact K := by
    dsimp [K]
    simpa [HasCompactSupport] using hψ.2
  have hN : IsCompact N := by
    change IsCompact (K + Metric.closedBall (0 : Phase d) δ.1)
    exact hK.add (isCompact_closedBall (0 : Phase d) δ.1)
  obtain ⟨C, hC, hkernelBound⟩ :=
    lionsAdjointSliceKernelExpr_bound_compact U γ ε φ hLip hφ δ N hN
  have hKernelMeas : Measurable (fun z : Phase d × Phase d => kernel z.1 z.2) := by
    have hMeas := lionsAdjointSliceKernelExpr_measurable U γ ε φ δ hφ
    have hEq : (fun z : Phase d × Phase d => kernel z.1 z.2) =
        fun z => lionsAdjointSliceKernelExpr U γ ε φ δ z.1 z.2 := by
      funext z
      exact lionsAdjointSliceKernel_eq_expr U γ ε φ hφ δ z.1 z.2
    rw [hEq]
    exact hMeas
  have hψInt : Integrable ψ volume := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hwOn : LocallyIntegrableOn w Set.univ volume :=
    (locallyIntegrableOn_univ).2 hw
  have hwN : IntegrableOn w N volume :=
    hwOn.integrableOn_compact_subset (Set.subset_univ N) hN
  have hW : Integrable W volume := hwN.integrable_indicator hN.measurableSet
  have hBase : Integrable (fun z : Phase d × Phase d => ψ z.1 * W z.2)
      (volume.prod volume) := hψInt.mul_prod hW
  have hAmeas : Measurable A := hKernelMeas.indicator (hK.prod hN).measurableSet
  have hAbound : ∀ z : Phase d × Phase d, ‖A z‖ ≤ C := by
    intro z
    change ‖Kprod.indicator (fun z => kernel z.1 z.2) z‖ ≤ C
    by_cases hz : z ∈ Kprod
    · simp only [Set.indicator_of_mem hz, Real.norm_eq_abs]
      have hbound := hkernelBound z.1 z.2 hz.2
      rw [← lionsAdjointSliceKernel_eq_expr U γ ε φ hφ δ z.1 z.2] at hbound
      exact hbound
    · simpa [Set.indicator_of_notMem hz] using hC
  have hBaseA : Integrable (fun z : Phase d × Phase d => ψ z.1 * W z.2 * A z)
      (volume.prod volume) :=
    hBase.mul_bdd hAmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall hAbound)
  have hFrep : (fun z : Phase d × Phase d => F z) =
      fun z => ψ z.1 * W z.2 * A z := by
    funext z
    by_cases hx : z.1 ∈ K
    · by_cases hy : z.2 ∈ N
      · simp [F, W, A, kernel, Kprod, hx, hy]
        ring
      · have hzero := lionsAdjointSliceKernel_zero_outside_neighborhood
          U γ ε φ hφ δ K N rfl z.1 z.2 hx hy
        have hkzero : kernel z.1 z.2 = 0 := by simpa [kernel, ρ] using hzero
        simp [F, W, A, kernel, Kprod, hx, hy, hkzero]
    · have hψzero : ψ z.1 = 0 := by
        by_contra hne
        exact hx (subset_tsupport ψ (Function.mem_support.mpr hne))
      simp [F, W, A, kernel, Kprod, hx, hψzero]
  have hF : Integrable F (volume.prod volume) := by
    apply hBaseA.congr
    exact Filter.Eventually.of_forall fun z => (congrFun hFrep z).symm
  have hleft (x : Phase d) :
      (∫ y, F (x,y) ∂volume) =
        ψ x * (∫ y, w y * kernel x y ∂volume) := by
    simp [F, integral_const_mul]
  have hright (y : Phase d) :
      (∫ x, F (x,y) ∂volume) =
        w y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (phaseMollify φ δ ψ) y := by
    calc
      (∫ x, F (x,y) ∂volume) =
          ∫ x, w y * (ψ x * kernel x y) ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            simp [F]
            ring
      _ = w y * (∫ x, ψ x * kernel x y ∂volume) := integral_const_mul _ _
      _ = w y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (phaseMollify φ δ ψ) y := by
            rw [lionsAdjointMollifier_transpose_at U γ ε hγ hε hLip
              φ hφ δ ψ hψ y]
  calc
    (∫ x, ψ x * (∫ y, w y * kernel x y ∂volume) ∂volume) =
        ∫ x, ∫ y, F (x,y) ∂volume ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => (hleft x).symm
    _ = ∫ y, ∫ x, F (x,y) ∂volume ∂volume := integral_integral_swap hF
    _ = ∫ y, w y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (phaseMollify φ δ ψ) y ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall hright

end GKEK.Internal.Cauchy

end

