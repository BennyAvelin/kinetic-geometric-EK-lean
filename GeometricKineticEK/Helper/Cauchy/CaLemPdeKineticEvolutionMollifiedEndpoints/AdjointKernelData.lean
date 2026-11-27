/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound

import TauCeti.Analysis.Calculus.Gradient

/-!
# Kernel data for the mollified Lebesgue adjoint
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem mollifiedEndpointsContDiffLaplacianParamMoving
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {d : ℕ}
    (F : A → Pos d → ℝ) (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (p₀ : A → Pos d) (hp₀ : ContDiff ℝ ∞ p₀) :
    ContDiff ℝ ∞ (fun a => Δ (F a) (p₀ a)) := by
  let B : A × Pos d → Pos d → ℝ := fun z p => F z.1 p
  have hB : ContDiff ℝ ∞ (Function.uncurry B) := by
    change ContDiff ℝ ∞ ((Function.uncurry F) ∘
      (fun z : (A × Pos d) × Pos d => (z.1.1, z.2)))
    exact hF.comp (by fun_prop)
  have hBder : ContDiff ℝ ∞ (fun z : A × Pos d => fderiv ℝ (B z) z.2) :=
    hB.fderiv contDiff_snd (by simp)
  let e : Fin d → Pos d := fun i => EuclideanSpace.single i 1
  have hsecond (i : Fin d) : ContDiff ℝ ∞
      (fun a => fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i)) := by
    have hBderEval : ContDiff ℝ ∞
        (fun z : A × Pos d => fderiv ℝ (B z) z.2 (e i)) := by
      exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hBder
    let C : A × Pos d → Pos d → ℝ :=
      fun z p => fderiv ℝ (F z.1) p (e i)
    have hC : ContDiff ℝ ∞ (Function.uncurry C) := by
      change ContDiff ℝ ∞
        ((fun z : A × Pos d => fderiv ℝ (B z) z.2 (e i)) ∘
          fun z : (A × Pos d) × Pos d => (z.1.1, z.2))
      exact hBderEval.comp (by fun_prop)
    have hCder : ContDiff ℝ ∞ (fun z : A × Pos d => fderiv ℝ (C z) z.2) :=
      hC.fderiv contDiff_snd (by simp)
    have hj : ContDiff ℝ ∞ (fun a : A => (a, p₀ a)) :=
      contDiff_id.prodMk hp₀
    have hEval : ContDiff ℝ ∞
        (fun a : A => fderiv ℝ (C (a, p₀ a)) (p₀ a)) := by
      simpa [Function.comp_def] using hCder.comp hj
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hEval
  have hsum : ContDiff ℝ ∞ (fun a =>
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i)) := by
    simpa using (ContDiff.sum (s := Finset.univ) (fun i hi => hsecond i))
  have hformula (a : A) : Δ (F a) (p₀ a) =
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (F a) (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hFa : ContDiff ℝ ∞ (F a) := by
      have h := hF.comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ (fun p : Pos d => (a, p)))
      simpa [Function.comp_def] using h
    have hfd : DifferentiableAt ℝ (fderiv ℝ (F a)) (p₀ a) :=
      (contDiff_infty_iff_fderiv.mp hFa).2.differentiable (by simp) (p₀ a)
    let eᵢ := EuclideanSpace.single i (1 : ℝ)
    have happ := fderiv_clm_apply (c := fun p : Pos d => fderiv ℝ (F a) p)
      (u := fun _ : Pos d => eᵢ) hfd (differentiableAt_const eᵢ)
    have heval := congrArg (fun L : Pos d →L[ℝ] ℝ => L eᵢ) happ
    have hsecond' : fderiv ℝ (fun p => fderiv ℝ (F a) p eᵢ) (p₀ a) eᵢ =
        fderiv ℝ (fderiv ℝ (F a)) (p₀ a) eᵢ eᵢ := by simpa using heval
    change fderiv ℝ (fderiv ℝ (F a)) (p₀ a) eᵢ eᵢ = _
    rw [hsecond']
  have hEq : (fun a => Δ (F a) (p₀ a)) = fun a =>
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i) := by
    funext a
    exact hformula a
  rw [hEq]
  exact hsum

private theorem mollifiedEndpointsAdjointKernelFamilyContDiffWithForce {d : ℕ}
    (direction : KineticOperatorDirection) (γ ε : ℝ) (k : Phase d → ℝ)
    (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
      match direction with
      | .forward =>
          -inner ℝ a.1.1.p
              (gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
            inner ℝ (a.1.2 + γ • a.1.1.p)
              (gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
            γ * (d : ℝ) * k (a.2 - a.1.1) +
            γ * ε * lapP (fun z => k (a.2 - z.2)) (0, a.1.1)
      | .adjoint =>
          inner ℝ a.1.1.p
              (gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) -
            inner ℝ (a.1.2 - γ • a.1.1.p)
              (gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
            γ * (d : ℝ) * k (a.2 - a.1.1) +
            γ * ε * lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
  let Fq : (Phase d × Pos d) × Phase d → Pos d → ℝ := fun a q =>
    k (a.2 - Phase.mk q a.1.1.p)
  let Fp : (Phase d × Pos d) × Phase d → Pos d → ℝ := fun a p =>
    k (a.2 - Phase.mk a.1.1.q p)
  let phaseEquiv := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let qMap : Phase d →L[ℝ] Pos d :=
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp phaseEquiv.toContinuousLinearMap
  let pMap : Phase d →L[ℝ] Pos d :=
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp phaseEquiv.toContinuousLinearMap
  have hmkq : ContDiff ℝ ∞
      (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
        Phase.mk a.2 (pMap a.1.1.1)) := by
    let phasePair : Pos d × Pos d →L[ℝ] Phase d :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm :
        Pos d × Pos d →L[ℝ] Phase d)
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      phasePair (a.2, pMap a.1.1.1))
    exact phasePair.contDiff.comp (by fun_prop)
  have hmkp : ContDiff ℝ ∞
      (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
        Phase.mk (qMap a.1.1.1) a.2) := by
    let phasePair : Pos d × Pos d →L[ℝ] Phase d :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm :
        Pos d × Pos d →L[ℝ] Phase d)
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      phasePair (qMap a.1.1.1, a.2))
    exact phasePair.contDiff.comp (by fun_prop)
  have hFq : ContDiff ℝ ∞ (Function.uncurry Fq) := by
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      k (a.1.2 - Phase.mk a.2 (pMap a.1.1.1)))
    have hx : ContDiff ℝ ∞
        (fun a : ((Phase d × Pos d) × Phase d) × Pos d => a.1.2) := by fun_prop
    exact hk.comp (hx.sub hmkq)
  have hFp : ContDiff ℝ ∞ (Function.uncurry Fp) := by
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      k (a.1.2 - Phase.mk (qMap a.1.1.1) a.2))
    have hx : ContDiff ℝ ∞
        (fun a : ((Phase d × Pos d) × Phase d) × Pos d => a.1.2) := by fun_prop
    exact hk.comp (hx.sub hmkp)
  have hqParam : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => qMap a.1.1) :=
    qMap.contDiff.comp (by fun_prop)
  have hpParam : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => pMap a.1.1) :=
    pMap.contDiff.comp (by fun_prop)
  have hFqder : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => fderiv ℝ (Fq a) a.1.1.q) := by
    have h := hFq.fderiv hqParam (by simp)
    simpa [qMap, phaseEquiv, Phase.q] using h
  have hFpder : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => fderiv ℝ (Fp a) a.1.1.p) := by
    have h := hFp.fderiv hpParam (by simp)
    simpa [pMap, phaseEquiv, Phase.p] using h
  have hgradQ : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold gradQ
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (Fq a) a.1.1.q))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hFqder
  have hgradP : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold gradP
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (Fp a) a.1.1.p))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hFpder
  have hp₀ : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => pMap a.1.1) := hpParam
  have hlap : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    change ContDiff ℝ ∞ (fun a => Δ (Fp a) a.1.1.p)
    exact mollifiedEndpointsContDiffLaplacianParamMoving Fp hFp _ hp₀
  have hkx : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => k (a.2 - a.1.1)) := by fun_prop
  have hQ : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
      inner ℝ a.1.1.p (gradQ (fun z => k (a.2 - z.2)) (0, a.1.1))) :=
    contDiff_inner.comp (hpParam.prodMk hgradQ)
  have hPplus : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (gradP (fun z => k (a.2 - z.2)) (0, a.1.1))) := by
    have hc : ContDiff ℝ ∞
        (fun a : (Phase d × Pos d) × Phase d => a.1.2 + γ • pMap a.1.1) := by
      fun_prop
    exact contDiff_inner.comp (hc.prodMk hgradP)
  have hPminus : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
      inner ℝ (a.1.2 - γ • a.1.1.p)
        (gradP (fun z => k (a.2 - z.2)) (0, a.1.1))) := by
    have hc : ContDiff ℝ ∞
        (fun a : (Phase d × Pos d) × Phase d => a.1.2 - γ • pMap a.1.1) := by
      fun_prop
    exact contDiff_inner.comp (hc.prodMk hgradP)
  have hdiv : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => γ * (d : ℝ) * k (a.2 - a.1.1)) :=
    ContDiff.const_smul (γ * (d : ℝ)) hkx
  have hdiff : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => γ * ε * lapP
        (fun z => k (a.2 - z.2)) (0, a.1.1)) :=
    ContDiff.const_smul (γ * ε) hlap
  cases direction with
  | forward =>
      simpa only [smul_eq_mul, add_assoc] using hQ.neg.add (hPplus.add (hdiv.add hdiff))
  | adjoint =>
      simpa [sub_eq_add_neg, smul_eq_mul, add_assoc] using
        hQ.add (hPminus.neg.add (hdiv.add hdiff))

private theorem mollifiedEndpointsAdjointKernelZeroOutsideSupport {d : ℕ}
    (direction : KineticOperatorDirection) (U : Pos d → ℝ) (γ ε : ℝ)
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (x y : Phase d)
    (hxy : x - y ∉ tsupport k) :
    phaseLebesgueAdjointFor direction U γ ε (fun z => k (x - z)) y = 0 := by
  let ψ : Phase d → ℝ := fun z => k (x-z)
  have hψ : ContDiff ℝ ∞ ψ := hk.comp (by fun_prop)
  have hψmem : (fun z : Phase d => x-z) ⁻¹' (tsupport k)ᶜ ∈ 𝓝 y := by
    apply ((isClosed_tsupport k).isOpen_compl.preimage (by fun_prop)).mem_nhds
    simpa only [Set.mem_preimage, Set.mem_compl_iff] using hxy
  have hψzero : ψ =ᶠ[𝓝 y] 0 := by
    filter_upwards [hψmem] with z hz
    have hs : x-z ∉ Function.support k := fun hs => hz (subset_closure hs)
    have hv : k (x-z) = 0 := by
      by_contra hne
      exact hs (Function.mem_support.mpr hne)
    exact hv
  have hderiv : fderiv ℝ ψ y = 0 := by
    have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hψzero
    simpa using h
  have hqdot : inner ℝ y.p
      (gradQ (fun z => ψ z.2) (0,y)) = 0 := by
    have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP ψ
      (hψ.of_le (by norm_num)) y y.p 0
    rw [hderiv] at h
    simpa using h.symm
  let v : Pos d := gradP (fun z => ψ z.2) (0,y)
  have hpdot : inner ℝ v v = 0 := by
    have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP ψ
      (hψ.of_le (by norm_num)) y 0 v
    rw [hderiv] at h
    simpa [v] using h.symm
  have hgradp : gradP (fun z => k (x-z.2)) (0,y) = 0 := by
    simpa [v, ψ] using hpdot
  have hiter : iteratedFDeriv ℝ 2 ψ y =
      iteratedFDeriv ℝ 2 (fun _ : Phase d => (0 : ℝ)) y :=
    (Filter.EventuallyEq.iteratedFDeriv ℝ hψzero 2).self_of_nhds
  have hlap : lapP (fun z => k (x-z.2)) (0,y) = 0 := by
    rw [lapP_eq_sum_iteratedFDeriv ψ (hψ.of_le (by norm_num)) y, hiter]
    simp
  have hvalue : k (x - y) = 0 := by
    by_contra hne
    exact hxy (subset_closure (Function.mem_support.mpr hne))
  have hqdot' : inner ℝ y.p
      (gradQ (fun z => k (x-z.2)) (0,y)) = 0 := by
    simpa [ψ] using hqdot
  cases direction with
  | forward =>
      rw [phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, hgradp, hvalue, hlap]
      simp [hqdot']
  | adjoint =>
      rw [phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointOfAdjOp, hgradp, hvalue, hlap]
      simp [hqdot']

/-- The mollified endpoints step in the proof of Lemma (ca:lem:pde-kinetic-evolution);
measurability, continuity, support, and local uniform bounds for the mollified Lebesgue-adjoint
kernel (used in the endpoint argument). -/
theorem mollifiedEndpointsAdjointKernelData {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (direction : KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    let k : Phase d × Phase d → ℝ := fun z =>
      phaseLebesgueAdjointFor direction U γ ε
        (fun y => phaseMollifier φ δ (z.1 - y)) z.2
    Measurable k ∧ (∀ y, Continuous (fun x => k (x,y))) ∧
      (∀ x y, δ.1 < dist x y → k (x,y) = 0) ∧
      ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ), ∀ y, ‖k (x,y)‖ ≤ C := by
  have _hγ_guard : 0 < γ := hγ
  have _hε_guard : 0 < ε := hε
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ := by
    exact (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hρsupport := (phaseMollifier_isPhaseTest_and_support φ hφ δ).2.1
  let J : (Phase d × Pos d) × Phase d → ℝ := fun a =>
    match direction with
    | .forward =>
        -inner ℝ a.1.1.p (gradQ (fun z => ρ (a.2 - z.2)) (0, a.1.1)) +
          inner ℝ (a.1.2 + γ • a.1.1.p)
            (gradP (fun z => ρ (a.2 - z.2)) (0, a.1.1)) +
          γ * (d : ℝ) * ρ (a.2 - a.1.1) +
          γ * ε * lapP (fun z => ρ (a.2 - z.2)) (0, a.1.1)
    | .adjoint =>
        inner ℝ a.1.1.p (gradQ (fun z => ρ (a.2 - z.2)) (0, a.1.1)) -
          inner ℝ (a.1.2 - γ • a.1.1.p)
            (gradP (fun z => ρ (a.2 - z.2)) (0, a.1.1)) +
          γ * (d : ℝ) * ρ (a.2 - a.1.1) +
          γ * ε * lapP (fun z => ρ (a.2 - z.2)) (0, a.1.1)
  have hJ : ContDiff ℝ ∞ J := by
    simpa [J] using
      (mollifiedEndpointsAdjointKernelFamilyContDiffWithForce direction γ ε ρ hρ)
  have hgrad : Measurable (fun y : Phase d => gradient U y.q) :=
    (TauCeti.measurable_gradient U).comp
      (show Measurable (fun y : Phase d => y.q) from by
        have hq : Continuous (Phase.q : Phase d → Pos d) := by
          change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
          fun_prop
        exact hq.measurable)
  have hargs : Measurable (fun z : Phase d × Phase d =>
      ((z.2, gradient U z.2.q), z.1)) :=
    (measurable_snd.prodMk (hgrad.comp measurable_snd)).prodMk measurable_fst
  have hmeasJ : Measurable (fun z : Phase d × Phase d =>
      J ((z.2, gradient U z.2.q), z.1)) :=
    hJ.continuous.measurable.comp hargs
  have heqJ (z : Phase d × Phase d) :
      J ((z.2, gradient U z.2.q), z.1) =
        phaseLebesgueAdjointFor direction U γ ε (fun y => ρ (z.1-y)) z.2 := by
    cases direction <;>
      simp [J, phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjoint, GKEK.spatialLebesgueAdjointOfAdjOp]
  have hkeq : (fun z : Phase d × Phase d =>
      phaseLebesgueAdjointFor direction U γ ε (fun y => ρ (z.1-y)) z.2) =
      fun z => J ((z.2, gradient U z.2.q), z.1) := by
    funext z
    exact (heqJ z).symm
  dsimp
  constructor
  · rw [hkeq]
    exact hmeasJ
  constructor
  · intro y
    have hcont : Continuous (fun x : Phase d => J ((y, gradient U y.q), x)) :=
      hJ.continuous.comp (continuous_const.prodMk continuous_const |>.prodMk continuous_id)
    have hrewrite : (fun x : Phase d =>
        phaseLebesgueAdjointFor direction U γ ε (fun y0 => ρ (x-y0)) y) =
        fun x => J ((y, gradient U y.q), x) := by
      funext x
      exact (heqJ (x,y)).symm
    rw [hrewrite]
    exact hcont
  constructor
  · intro x y hdist
    have hnot : x-y ∉ tsupport ρ := by
      intro hmem
      have hball := hρsupport hmem
      have hnorm : ‖x-y‖ ≤ δ.1 := by
        have hnorm' := Metric.mem_closedBall.mp hball
        simpa only [dist_zero_right] using hnorm'
      have hdist' : dist x y = ‖x-y‖ := by
        rw [dist_eq_norm, norm_sub_rev]
      linarith
    exact mollifiedEndpointsAdjointKernelZeroOutsideSupport direction U γ ε ρ hρ x y hnot
  · intro n
    let Ky : Set (Phase d) := Metric.closedBall 0 ((n : ℝ) + δ.1)
    let Kq : Set (Pos d) := Phase.q '' Ky
    have hKy : IsCompact Ky := isCompact_closedBall _ _
    have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      fun_prop
    have hKq : IsCompact Kq := hKy.image hqcont
    obtain ⟨Cg, hCg⟩ := exists_norm_gradient_le_on_compact U Set.univ Kq
      isOpen_univ hKq (by intro q hq; trivial) hLip.locallyLipschitzOn
    let S : Set ((Phase d × Pos d) × Phase d) :=
      (Ky ×ˢ Metric.closedBall 0 (Cg : ℝ)) ×ˢ Metric.closedBall 0 (n : ℝ)
    have hS : IsCompact S := by
      dsimp [S]
      exact (hKy.prod (isCompact_closedBall (0 : Pos d) (Cg : ℝ))).prod
        (isCompact_closedBall (0 : Phase d) (n : ℝ))
    have hbounded : BddAbove ((fun a : (Phase d × Pos d) × Phase d => ‖J a‖) '' S) :=
      (hS.image (continuous_norm.comp hJ.continuous)).bddAbove
    obtain ⟨C₀, hC₀⟩ := hbounded
    let C : ℝ := max C₀ 0
    refine ⟨C, le_max_right _ _, ?_⟩
    intro x hx y
    by_cases hfar : δ.1 < dist x y
    · have hz := mollifiedEndpointsAdjointKernelZeroOutsideSupport
        direction U γ ε ρ hρ x y (by
          intro hmem
          have hball := hρsupport hmem
          have hnorm : ‖x-y‖ ≤ δ.1 := by
            have hnorm' := Metric.mem_closedBall.mp hball
            simpa only [dist_zero_right] using hnorm'
          have hdist' : dist x y = ‖x-y‖ := by
            rw [dist_eq_norm, norm_sub_rev]
          linarith)
      rw [hz]
      simp [C]
    · have hdist : dist x y ≤ δ.1 := le_of_not_gt hfar
      have hy : y ∈ Ky := by
        apply Metric.mem_closedBall.mpr
        have hxnorm : dist x 0 ≤ n := Metric.mem_closedBall.mp hx
        calc
          dist y 0 ≤ dist y x + dist x 0 := dist_triangle y x 0
          _ = dist x y + dist x 0 := by rw [dist_comm]
          _ ≤ δ.1 + n := add_le_add hdist hxnorm
          _ = (n : ℝ) + δ.1 := by ring
      have hgradBound : ‖gradient U y.q‖ ≤ Cg := by
        apply hCg y.q ⟨y, hy, rfl⟩
      have hgradBall : gradient U y.q ∈ Metric.closedBall (0 : Pos d) (Cg : ℝ) := by
        apply Metric.mem_closedBall.mpr
        simpa only [dist_zero_right] using hgradBound
      have hmemS : ((y, gradient U y.q), x) ∈ S := by
        exact ⟨⟨hy, hgradBall⟩, hx⟩
      have hJbound : ‖J ((y, gradient U y.q), x)‖ ≤ C₀ :=
        mem_upperBounds.mp hC₀ _ ⟨((y, gradient U y.q), x), hmemS, rfl⟩
      have hkeq' : phaseLebesgueAdjointFor direction U γ ε
          (fun y0 => ρ (x-y0)) y = J ((y, gradient U y.q), x) :=
        (heqJ (x,y)).symm
      calc
        ‖phaseLebesgueAdjointFor direction U γ ε
            (fun y0 => ρ (x-y0)) y‖ = ‖J ((y, gradient U y.q), x)‖ :=
              congrArg norm hkeq'
        _ ≤ C₀ := hJbound
        _ ≤ C := le_max_left _ _

end GKEK.Internal.Cauchy

end
