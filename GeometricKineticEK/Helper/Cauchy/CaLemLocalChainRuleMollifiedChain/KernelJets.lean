/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.CompactForceBound
public import Mathlib.Analysis.Calculus.ParametricIntegral

import TauCeti.Analysis.Calculus.Gradient

/-!
# Smoothness and compact jet bounds for the mollified adjoint kernel
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private instance instLocalChainPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (Phase d) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).continuousSMul

private theorem localChainParamIteratedFDerivContinuous {A E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : A × E → ℝ} (hF : ContDiff ℝ ∞ F) (k : ℕ) :
    Continuous (fun z : A × E =>
      iteratedFDeriv ℝ k (fun x : E => F (z.1, x)) z.2) := by
  let inc : E →L[ℝ] A × E := ContinuousLinearMap.inr ℝ A E
  have hder : Continuous (fun z : A × E => iteratedFDeriv ℝ k F z) :=
    hF.continuous_iteratedFDeriv (by simp)
  have hcomp : Continuous (fun z : A × E =>
      (iteratedFDeriv ℝ k F z).compContinuousLinearMap (fun _ => inc)) :=
    (ContinuousMultilinearMap.compContinuousLinearMapL (fun _ => inc)).continuous.comp hder
  have heq (z : A × E) :
      iteratedFDeriv ℝ k (fun x : E => F (z.1, x)) z.2 =
        (iteratedFDeriv ℝ k F (z.1, z.2)).compContinuousLinearMap (fun _ => inc) := by
    have hshift : (fun x : E => F (z.1, x)) =
        (fun w : A × E => F ((z.1, 0) + w)) ∘ inc := by
      funext x
      simp [inc, ContinuousLinearMap.inr_apply]
    rw [hshift]
    have hshiftCont : ContDiff ℝ ∞ (fun w : A × E => F ((z.1, 0) + w)) :=
      hF.comp (by fun_prop)
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right inc hshiftCont z.2
      (i := k) (by simp)]
    rw [iteratedFDeriv_comp_add_left]
    congr 1
    simp [inc]
  exact hcomp.congr fun z => (heq z).symm

private theorem localChainParamIteratedFDerivBound {A E : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : A × E → ℝ} (hF : ContDiff ℝ ∞ F) (S : Set A) (T : Set E)
    (hS : IsCompact S) (hT : IsCompact T) (k : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ a ∈ S, ∀ x ∈ T,
      ‖iteratedFDeriv ℝ k (fun y : E => F (a, y)) x‖ ≤ c := by
  have hcont := localChainParamIteratedFDerivContinuous hF k
  have hcompact : IsCompact (S ×ˢ T) := hS.prod hT
  obtain ⟨c, hc⟩ := hcompact.bddAbove_image (f := fun z : A × E =>
      ‖iteratedFDeriv ℝ k (fun y : E => F (z.1, y)) z.2‖)
    (continuous_norm.comp hcont).continuousOn
  refine ⟨max c 0, le_max_right _ _, ?_⟩
  intro a ha x hx
  have hval : ‖iteratedFDeriv ℝ k (fun y : E => F (a, y)) x‖ ∈
      (fun z : A × E => ‖iteratedFDeriv ℝ k (fun y : E => F (z.1, y)) z.2‖) ''
        (S ×ˢ T) := ⟨(a, x), ⟨ha, hx⟩, rfl⟩
  exact (hc hval).trans (le_max_left _ _)

private theorem localChainStronglyMeasurableParamFDeriv
    {A E F : Type*} [MeasurableSpace A] [TopologicalSpace A] [OpensMeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [OpensMeasurableSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : A × E → F) (hg : StronglyMeasurable g)
    (hDiff : ∀ a, Differentiable ℝ (fun x : E => g (a, x))) :
    StronglyMeasurable (fun z : A × E =>
      fderiv ℝ (fun x : E => g (z.1, x)) z.2) := by
  classical
  let b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E := Module.finBasis ℝ E
  let coord : Fin (Module.finrank ℝ E) → E →L[ℝ] ℝ :=
    fun i => (ContinuousLinearMap.proj i).comp b.equivFunL.toContinuousLinearMap
  let step : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let quotient : ℕ → Fin (Module.finrank ℝ E) → A × E → F :=
    fun n i z => (step n)⁻¹ • (g (z.1, z.2 + step n • b i) - g z)
  let approx : ℕ → A × E → E →L[ℝ] F :=
    fun n z => ∑ i, (coord i).smulRight (quotient n i z)
  have hshift (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      Measurable (fun z : A × E => (z.1, z.2 + step n • b i)) := by
    exact measurable_fst.prodMk ((continuous_snd.add continuous_const).measurable)
  have hquotient (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      StronglyMeasurable (fun z : A × E => quotient n i z) := by
    have hshifted : StronglyMeasurable
        (fun z : A × E => g (z.1, z.2 + step n • b i)) :=
      hg.comp_measurable (hshift n i)
    change StronglyMeasurable
      ((step n)⁻¹ • (fun z : A × E => g (z.1, z.2 + step n • b i) - g z))
    exact (hshifted.sub hg).const_smul _
  have hterm (n : ℕ) (i : Fin (Module.finrank ℝ E)) :
      StronglyMeasurable (fun z : A × E => (coord i).smulRight (quotient n i z)) :=
    (ContinuousLinearMap.smulRightL ℝ E F (coord i)).continuous
      |>.comp_stronglyMeasurable (hquotient n i)
  have happrox (n : ℕ) : StronglyMeasurable (approx n) := by
    change StronglyMeasurable (fun z => ∑ i ∈ Finset.univ,
      (coord i).smulRight (quotient n i z))
    exact Finset.stronglyMeasurable_fun_sum Finset.univ (fun i hi => hterm n i)
  have hstep : Tendsto step atTop (nhdsWithin (0 : ℝ) {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
    filter_upwards with n
    change step n ≠ 0
    simp only [step]
    positivity
  have hquotient_tendsto (z : A × E) (i : Fin (Module.finrank ℝ E)) :
      Tendsto (fun n => quotient n i z) atTop
        (𝓝 (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i))) := by
    have hline : HasLineDerivAt ℝ (fun x : E => g (z.1, x))
        (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)) z.2 (b i) := by
      have hfd : HasFDerivAt (fun x : E => g (z.1, x))
          (fderiv ℝ (fun x : E => g (z.1, x)) z.2) z.2 :=
        (hDiff z.1 z.2).hasFDerivAt
      exact hfd.hasLineDerivAt (b i)
    have hslope := hline.tendsto_slope_zero.comp hstep
    apply hslope.congr
    intro n
    simp [quotient, step]
  have hsum_tendsto (z : A × E) (s : Finset (Fin (Module.finrank ℝ E))) :
      Tendsto (fun n => ∑ i ∈ s, (coord i).smulRight (quotient n i z)) atTop
        (𝓝 (∑ i ∈ s, (coord i).smulRight
          (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)))) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        have hmap : Tendsto (fun y : F => (coord i).smulRight y)
            (𝓝 (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)))
            (𝓝 ((coord i).smulRight
              (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)))) := by
          exact (ContinuousLinearMap.smulRightL ℝ E F (coord i)).continuous.tendsto _
        exact (hmap.comp (hquotient_tendsto z i)).add ih
  have hsum_repr (z : A × E) :
      ∑ i, (coord i).smulRight (fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i)) =
        fderiv ℝ (fun x : E => g (z.1, x)) z.2 := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [sum_apply, ContinuousLinearMap.smulRight_apply]
    calc
      ∑ i, coord i x • fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i) =
          ∑ i, (b.repr x i) • fderiv ℝ (fun x : E => g (z.1, x)) z.2 (b i) := by
            congr 1
      _ = fderiv ℝ (fun x : E => g (z.1, x)) z.2
          (∑ i, (b.repr x i) • b i) := by
            symm
            calc
              _ = ∑ i, fderiv ℝ (fun x : E => g (z.1, x)) z.2
                  ((b.repr x i) • b i) :=
                    map_sum (fderiv ℝ (fun x : E => g (z.1, x)) z.2)
                      (fun i => (b.repr x i) • b i) Finset.univ
              _ = _ := by simp
      _ = fderiv ℝ (fun x : E => g (z.1, x)) z.2 x := by rw [b.sum_repr]
  have happrox_tendsto (z : A × E) :
      Tendsto (fun n => approx n z) atTop
        (𝓝 (fderiv ℝ (fun x : E => g (z.1, x)) z.2)) := by
    have hsum := hsum_tendsto z Finset.univ
    simpa [approx, hsum_repr z] using hsum
  apply stronglyMeasurable_of_tendsto atTop happrox
  apply tendsto_pi_nhds.mpr
  exact happrox_tendsto

private theorem localChainStronglyMeasurablePhaseSliceJets
    {A : Type*} [MeasurableSpace A] [TopologicalSpace A] [OpensMeasurableSpace A] {d : ℕ}
    (D : A × Phase d → ℝ) (hD : Measurable D) (k : ℕ)
    (hSmooth : ∀ a, ContDiff ℝ k (fun x : Phase d => D (a, x))) :
    StronglyMeasurable (fun z : A × Phase d =>
      iteratedFDeriv ℝ k (fun x : Phase d => D (z.1, x)) z.2) := by
  induction k with
  | zero =>
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        (continuousMultilinearCurryFin0 ℝ (Phase d) ℝ).symm.continuous.comp_stronglyMeasurable
          hD.stronglyMeasurable
  | succ k ih =>
      have hJet : StronglyMeasurable
          (fun z : A × Phase d =>
            iteratedFDeriv ℝ k (fun x : Phase d => D (z.1, x)) z.2) := by
        apply ih
        intro a
        exact (hSmooth a).of_le (by exact_mod_cast Nat.le_succ k)
      have hJetDiff (a : A) : Differentiable ℝ
          (fun x : Phase d => iteratedFDeriv ℝ k
            (fun y : Phase d => D (a, y)) x) :=
        (hSmooth a).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
      have hFDeriv := localChainStronglyMeasurableParamFDeriv
        (fun z : A × Phase d => iteratedFDeriv ℝ k
          (fun x : Phase d => D (z.1, x)) z.2) hJet hJetDiff
      simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
        Continuous.comp_stronglyMeasurable
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => Phase d) ℝ).symm.continuous
          hFDeriv

private theorem localChainContDiffLaplacianParamMoving {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {d : ℕ}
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
        (fun z : A × Pos d => fderiv ℝ (B z) z.2 (e i)) :=
      (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hBder
    let C : A × Pos d → Pos d → ℝ := fun z p => fderiv ℝ (F z.1) p (e i)
    have hC : ContDiff ℝ ∞ (Function.uncurry C) := by
      change ContDiff ℝ ∞
        ((fun z : A × Pos d => fderiv ℝ (B z) z.2 (e i)) ∘
          fun z : (A × Pos d) × Pos d => (z.1.1, z.2))
      exact hBderEval.comp (by fun_prop)
    have hCder : ContDiff ℝ ∞ (fun z : A × Pos d => fderiv ℝ (C z) z.2) :=
      hC.fderiv contDiff_snd (by simp)
    have hj : ContDiff ℝ ∞ (fun a : A => (a, p₀ a)) := contDiff_id.prodMk hp₀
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

private theorem localChainAdjointKernelFamilyContDiff {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (γ ε : ℝ)
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
      match direction with
      | .forward =>
          -inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
            inner ℝ (a.1.2 + γ • a.1.1.p)
              (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
            γ * (d : ℝ) * k (a.2 - a.1.1) +
            γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)
      | .adjoint =>
          inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) -
            inner ℝ (a.1.2 - γ • a.1.1.p)
              (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
            γ * (d : ℝ) * k (a.2 - a.1.1) +
            γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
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
    simpa [qMap, phaseEquiv, GKEK.Phase.q] using h
  have hFpder : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => fderiv ℝ (Fp a) a.1.1.p) := by
    have h := hFp.fderiv hpParam (by simp)
    simpa [pMap, phaseEquiv, GKEK.Phase.p] using h
  have hgradQ : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold GKEK.gradQ
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (Fq a) a.1.1.q))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hFqder
  have hgradP : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold GKEK.gradP
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (Fp a) a.1.1.p))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hFpder
  have hp₀ : ContDiff ℝ ∞
      (fun a : ((Phase d × Pos d) × Phase d) => pMap a.1.1) := hpParam
  have hlap : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    change ContDiff ℝ ∞ (fun a => Δ (Fp a) a.1.1.p)
    exact localChainContDiffLaplacianParamMoving Fp hFp _ hp₀
  have hkx : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => k (a.2 - a.1.1)) := by fun_prop
  cases direction with
  | forward =>
      have h1 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1))) :=
        contDiff_inner.comp (hpParam.prodMk hgradQ)
      have h2 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          inner ℝ (a.1.2 + γ • a.1.1.p)
            (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1))) := by
        have hc : ContDiff ℝ ∞
            (fun a : (Phase d × Pos d) × Phase d => a.1.2 + γ • pMap a.1.1) := by
          fun_prop
        exact contDiff_inner.comp (hc.prodMk hgradP)
      have h3 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          γ * (d : ℝ) * k (a.2 - a.1.1)) :=
        ContDiff.const_smul (γ * (d : ℝ)) hkx
      have h4 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) :=
        ContDiff.const_smul (γ * ε) hlap
      simpa only [smul_eq_mul, add_assoc] using h1.neg.add (h2.add (h3.add h4))
  | adjoint =>
      have h1 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1))) :=
        contDiff_inner.comp (hpParam.prodMk hgradQ)
      have h2 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          inner ℝ (a.1.2 - γ • a.1.1.p)
            (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1))) := by
        have hc : ContDiff ℝ ∞
            (fun a : (Phase d × Pos d) × Phase d => a.1.2 - γ • pMap a.1.1) := by
          fun_prop
        exact contDiff_inner.comp (hc.prodMk hgradP)
      have h3 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          γ * (d : ℝ) * k (a.2 - a.1.1)) :=
        ContDiff.const_smul (γ * (d : ℝ)) hkx
      have h4 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
          γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) :=
        ContDiff.const_smul (γ * ε) hlap
      simpa only [smul_eq_mul, sub_eq_add_neg, add_assoc] using
        h1.add (h2.neg.add (h3.add h4))

set_option maxHeartbeats 400000 in
-- The nested Taylor-integral theorem and measurable jet argument are applied at every order.
private theorem localChainParamIntegralContDiffOn {d : ℕ}
    (P O : Set (Phase d)) (hO : IsOpen O)
    (f : Phase d → ℝ) (hf : Integrable f volume)
    (hfMeas : Measurable f)
    (hfP : ∀ y, f y ≠ 0 → y ∈ P)
    (F : Phase d → Phase d → ℝ)
    (hF : Measurable (fun z : Phase d × Phase d => F z.1 z.2))
    (hSmooth : ∀ y, ContDiff ℝ ∞ (fun x => F y x))
    (B : ℕ → ℝ) (hBnonneg : ∀ i, 0 ≤ B i)
    (hJets : ∀ i : ℕ, ∀ y ∈ P, ∀ x ∈ O,
      ‖iteratedFDeriv ℝ i (fun z => F y z) x‖ ≤ B i) :
    ContDiffOn ℝ ∞ (fun x => ∫ y, f y * F y x ∂volume) O ∧
      ∀ i : ℕ, 0 ≤ B i ∧ ∀ x ∈ O,
        ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y * F y z ∂volume) x‖ ≤
          B i * ∫ y, ‖f y‖ ∂volume := by
  let G : Phase d → Phase d → ℝ := fun x y => f y * F y x
  let p : Phase d → Phase d → FormalMultilinearSeries ℝ (Phase d) ℝ :=
    fun x y => ftaylorSeries ℝ (fun z => f y • F y z) x
  have hTaylorY (y : Phase d) :
      HasFTaylorSeriesUpTo (∞ : ℕ∞ω) (G · y) (p · y) := by
    have hfun : ContDiff ℝ ∞ (fun z => f y • F y z) := (hSmooth y).const_smul (f y)
    rcases hfun with ⟨series, hseries⟩
    have hseriesEq : series = ftaylorSeries ℝ (fun z => f y • F y z) := by
      funext z i
      rw [hseries.eq_iteratedFDeriv (by simp) z]
      rfl
    have hseries' : HasFTaylorSeriesUpTo (∞ : ℕ∞ω)
        (fun z => f y • F y z) (ftaylorSeries ℝ (fun z => f y • F y z)) := by
      rw [← hseriesEq]
      exact hseries
    simpa [G, p, smul_eq_mul] using hseries'
  have hDmeas : Measurable (fun z : Phase d × Phase d => f z.1 * F z.1 z.2) := by
    exact (hfMeas.comp measurable_fst).mul hF
  have hSmoothD (y : Phase d) : ContDiff ℝ ∞
      (fun x : Phase d => f y * F y x) := by
    simpa only [smul_eq_mul] using (hSmooth y).const_smul (f y)
  have hJet : ∀ i : ℕ, StronglyMeasurable (fun z : Phase d × Phase d =>
      iteratedFDeriv ℝ i (fun x => f z.1 * F z.1 x) z.2) := by
    intro i
    have hj := localChainStronglyMeasurablePhaseSliceJets
      (fun z : Phase d × Phase d => f z.1 * F z.1 z.2) hDmeas i
      (fun y => (hSmoothD y).of_le (by simp))
    simpa only [Function.comp_def] using hj
  have hMeas : ∀ x : Phase d, ∀ i : ℕ, AEStronglyMeasurable (p x · i) volume := by
    intro x i
    have hsection : StronglyMeasurable (fun y : Phase d =>
        iteratedFDeriv ℝ i (fun z => f y * F y z) x) := by
      have hmap : Measurable (fun y : Phase d => (y, x)) :=
        measurable_id.prodMk measurable_const
      have hcomp := (hJet i).comp_measurable hmap
      exact hcomp
    have hpEq : (p x · i) = fun y : Phase d =>
        iteratedFDeriv ℝ i (fun z => f y * F y z) x := by
      funext y
      change iteratedFDeriv ℝ i (fun z => f y • F y z) x = _
      rfl
    exact hsection.aestronglyMeasurable.congr
      (ae_of_all _ fun y => (congrFun hpEq y).symm)
  have hBound (i : ℕ) (x : Phase d) (hx : x ∈ O) (y : Phase d) :
      ‖p x y i‖ ≤ B i * ‖f y‖ := by
    by_cases hfy : f y = 0
    · simp [p, hfy]
    · have hyP := hfP y hfy
      have htx : ContDiffAt ℝ i (fun z => F y z) x :=
        (hSmooth y).contDiffAt.of_le (by simp)
      have hEq : p x y i = f y • iteratedFDeriv ℝ i (fun z => F y z) x := by
        change iteratedFDeriv ℝ i (fun z => f y • F y z) x = _
        rw [iteratedFDeriv_const_smul_apply' htx]
      rw [hEq, norm_smul, Real.norm_eq_abs]
      calc
        |f y| * ‖iteratedFDeriv ℝ i (fun z => F y z) x‖ ≤ |f y| * B i :=
          mul_le_mul_of_nonneg_left (hJets i y hyP x hx) (abs_nonneg _)
        _ = B i * ‖f y‖ := by rw [Real.norm_eq_abs]; ring
  have hBoundInt (i : ℕ) : Integrable (fun y : Phase d => B i * ‖f y‖) volume := by
    simpa [mul_comm] using hf.norm.const_mul (B i)
  have hTaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (μ := volume) (s := O) (n := (∞ : ℕ∞ω)) hO
    (fun x hx i hi => hMeas x i)
    (Eventually.of_forall fun y x hx i hi => hBound i x hx y)
    (fun i hi => hBoundInt i)
    (Eventually.of_forall fun y => (hTaylorY y).hasFTaylorSeriesUpToOn O)
  have hTaylorInt (x : Phase d) (hx : x ∈ O) (i : ℕ) :
      Integrable (fun y => p x y i) volume := by
    apply Integrable.mono' (hBoundInt i) (hMeas x i)
    filter_upwards [] with y
    exact hBound i x hx y
  refine ⟨hTaylor.contDiffOn, ?_⟩
  intro i
  refine ⟨hBnonneg i, ?_⟩
  intro x hx
  have himax : (i : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by
    exact_mod_cast (ENat.natCast_lt_top i).le
  have huniq : UniqueDiffOn ℝ O := by
    intro z hz
    exact uniqueDiffWithinAt_of_mem_nhds (hO.mem_nhds hz)
  have hseries := hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn
    himax huniq hx
  rw [iteratedFDerivWithin_of_isOpen i hO hx] at hseries
  calc
    ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y * F y z ∂volume) x‖ =
        ‖∫ y, p x y i ∂volume‖ := by rw [← hseries]
    _ ≤ ∫ y, ‖p x y i‖ ∂volume := norm_integral_le_integral_norm _
    _ ≤ ∫ y, B i * ‖f y‖ ∂volume :=
      integral_mono_ae (hTaylorInt x hx i).norm (hBoundInt i)
        (Eventually.of_forall fun y => hBound i x hx y)
    _ = B i * ∫ y, ‖f y‖ ∂volume := by rw [integral_const_mul]

private theorem localChainCompactSubsetNatBall {d : ℕ} (K : Set (Phase d))
    (hK : IsCompact K) : ∃ n : ℕ, K ⊆ Metric.ball 0 (n : ℝ) := by
  obtain ⟨M, hM⟩ := (hK.image continuous_norm).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max M 0)
  refine ⟨n, ?_⟩
  intro x hx
  have hxM : ‖x‖ ≤ M := hM ⟨x, hx, rfl⟩
  have hxn : ‖x‖ < (n : ℝ) := lt_of_le_of_lt
    (le_trans hxM (le_max_left _ _)) hn
  simpa [Metric.mem_ball] using hxn

private theorem localChainParamIntegralContDiffJets {d : ℕ}
    (P : Set (Phase d)) (_hP : IsCompact P)
    (f : Phase d → ℝ) (hf : Integrable f volume)
    (hfMeas : Measurable f)
    (hfP : ∀ y, f y ≠ 0 → y ∈ P)
    (F : Phase d → Phase d → ℝ)
    (hF : Measurable (fun z : Phase d × Phase d => F z.1 z.2))
    (hSmooth : ∀ y, ContDiff ℝ ∞ (fun x => F y x))
    (hJets : ∀ C : Set (Phase d), IsCompact C → ∀ i : ℕ,
      ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ P, ∀ x ∈ C,
        ‖iteratedFDeriv ℝ i (fun z => F y z) x‖ ≤ c) :
    ContDiff ℝ ∞ (fun x => ∫ y, f y * F y x ∂volume) ∧
      ∀ C : Set (Phase d), IsCompact C → ∀ i : ℕ,
        ∃ c : ℝ, 0 ≤ c ∧ ∀ x ∈ C,
          ‖iteratedFDeriv ℝ i (fun z => ∫ y, f y * F y z ∂volume) x‖ ≤
            c * ∫ y, ‖f y‖ ∂volume := by
  have hSmoothAt : ContDiff ℝ ∞ (fun x : Phase d => ∫ y, f y * F y x ∂volume) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    rw [contDiffAt_infty]
    intro i
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    have hx : x ∈ Metric.ball (0 : Phase d) (n : ℝ) := by
      simpa [Metric.mem_ball] using hn
    let K := Metric.closedBall (0 : Phase d) (n : ℝ)
    have hK : IsCompact K := by simpa [K] using isCompact_closedBall (0 : Phase d) (n : ℝ)
    let B : ℕ → ℝ := fun j => Classical.choose (hJets K hK j)
    have hBnonneg (j : ℕ) : 0 ≤ B j := (Classical.choose_spec (hJets K hK j)).1
    have hbound (j : ℕ) (y : Phase d) (hy : y ∈ P) (z : Phase d)
        (hz : z ∈ Metric.ball 0 (n : ℝ)) :
        ‖iteratedFDeriv ℝ j (fun w => F y w) z‖ ≤ B j :=
      (Classical.choose_spec (hJets K hK j)).2 y hy z (Metric.ball_subset_closedBall hz)
    have hlocal := localChainParamIntegralContDiffOn P (Metric.ball 0 (n : ℝ))
      Metric.isOpen_ball f hf hfMeas hfP F hF hSmooth B hBnonneg hbound
    exact (hlocal.1.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).of_le (by simp)
  refine ⟨hSmoothAt, ?_⟩
  intro C hC i
  obtain ⟨n, hn⟩ := localChainCompactSubsetNatBall C hC
  let K := Metric.closedBall (0 : Phase d) (n : ℝ)
  have hK : IsCompact K := by simpa [K] using isCompact_closedBall (0 : Phase d) (n : ℝ)
  let B : ℕ → ℝ := fun j => Classical.choose (hJets K hK j)
  have hBnonneg (j : ℕ) : 0 ≤ B j := (Classical.choose_spec (hJets K hK j)).1
  have hbound (j : ℕ) (y : Phase d) (hy : y ∈ P) (z : Phase d)
      (hz : z ∈ Metric.ball 0 (n : ℝ)) :
      ‖iteratedFDeriv ℝ j (fun w => F y w) z‖ ≤ B j :=
    (Classical.choose_spec (hJets K hK j)).2 y hy z (Metric.ball_subset_closedBall hz)
  have hlocal := localChainParamIntegralContDiffOn P (Metric.ball 0 (n : ℝ))
    Metric.isOpen_ball f hf hfMeas hfP F hF hSmooth B hBnonneg hbound
  refine ⟨B i, hBnonneg i, ?_⟩
  intro x hx
  exact (hlocal.2 i).2 x (hn hx)

set_option maxHeartbeats 400000 in
-- All-orders Taylor bounds are instantiated for three integrands and then combined on compacta.
/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule); smoothness and compact
jet bounds for the phase-mollified solution and its adjoint kernel term. -/
theorem localChainAdjointKernelJets {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (_hγ : 0 < γ) (_hε : 0 < ε) (hULip : LocallyLipschitz U)
    (direction : GKEK.KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (P : Set (Phase d)) (hP : IsCompact P)
    (f g : ℝ × Phase d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hfP : ∀ t, Function.support (fun y => f (t, y)) ⊆ P)
    (hgP : ∀ t, Function.support (fun y => g (t, y)) ⊆ P)
    (hfi : ∀ t, Integrable (fun y => f (t, y)) volume)
    (hgi : ∀ t, Integrable (fun y => g (t, y)) volume) :
    let A := fun z : ℝ × Phase d => spacetimePhaseMollify φ δ f z.1 z.2
    let H := fun z : ℝ × Phase d => spacetimePhaseMollify φ δ g z.1 z.2 +
      ∫ y, f (z.1, y) * phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => phaseMollifier φ δ (z.2 - y₀)) y ∂volume
    Measurable A ∧ Measurable H ∧
      (∀ t, ContDiff ℝ ∞ (fun x => A (t, x)) ∧
        ContDiff ℝ ∞ (fun x => H (t, x))) ∧
      ∀ (C : Set (Phase d)), IsCompact C → ∀ k : ℕ, ∃ c : ℝ, 0 ≤ c ∧
        ∀ t, ∀ x ∈ C,
          ‖iteratedFDeriv ℝ k (fun y => A (t, y)) x‖ +
              ‖iteratedFDeriv ℝ k (fun y => H (t, y)) x‖ ≤
            c * ((∫ y, ‖f (t, y)‖ ∂volume) +
              (∫ y, ‖g (t, y)‖ ∂volume)) := by
  classical
  let κ : Phase d → ℝ := phaseMollifier φ δ
  have hκ : ContDiff ℝ ∞ κ := by
    change ContDiff ℝ ∞ (((δ.1⁻¹) ^ (2 * d)) •
      fun y : Phase d => φ ((δ.1⁻¹) • y))
    have hscale : ContDiff ℝ ∞ (fun y : Phase d => (δ.1⁻¹) • y) :=
      contDiff_id.const_smul (δ.1⁻¹)
    exact ContDiff.const_smul
      ((((δ.1⁻¹) ^ (2 * d) : ℝ))) (hφ.1.1.comp hscale)
  let convKernel : Phase d → Phase d → ℝ := fun y x => κ (x - y)
  have hConvFull : ContDiff ℝ ∞ (fun z : Phase d × Phase d => convKernel z.1 z.2) := by
    exact hκ.comp (by fun_prop)
  have hConvMeas : Measurable (fun z : Phase d × Phase d => convKernel z.1 z.2) :=
    hκ.continuous.measurable.comp (by fun_prop)
  have hConvSmooth (y : Phase d) : ContDiff ℝ ∞ (fun x => convKernel y x) := by
    exact hκ.comp (by fun_prop)
  have hConvJets (K : Set (Phase d)) (hK : IsCompact K) (i : ℕ) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ P, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ i (fun z => convKernel y z) x‖ ≤ c := by
    simpa only [convKernel] using
      (localChainParamIteratedFDerivBound hConvFull P K hP hK i)
  let J : (Phase d × Pos d) × Phase d → ℝ := fun a =>
    match direction with
    | .forward =>
        -inner ℝ a.1.1.p
            (GKEK.gradQ (fun z => κ (a.2 - z.2)) (0, a.1.1)) +
          inner ℝ (a.1.2 + γ • a.1.1.p)
            (GKEK.gradP (fun z => κ (a.2 - z.2)) (0, a.1.1)) +
          γ * (d : ℝ) * κ (a.2 - a.1.1) +
          γ * ε * GKEK.lapP (fun z => κ (a.2 - z.2)) (0, a.1.1)
    | .adjoint =>
        inner ℝ a.1.1.p
            (GKEK.gradQ (fun z => κ (a.2 - z.2)) (0, a.1.1)) -
          inner ℝ (a.1.2 - γ • a.1.1.p)
            (GKEK.gradP (fun z => κ (a.2 - z.2)) (0, a.1.1)) +
          γ * (d : ℝ) * κ (a.2 - a.1.1) +
          γ * ε * GKEK.lapP (fun z => κ (a.2 - z.2)) (0, a.1.1)
  have hJ : ContDiff ℝ ∞ J := by
    simpa [J] using localChainAdjointKernelFamilyContDiff direction γ ε κ hκ
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hgradMeas : Measurable (fun y : Phase d => gradient U y.q) :=
    (TauCeti.measurable_gradient U).comp hqcont.measurable
  let adjKernel : Phase d → Phase d → ℝ := fun y x =>
    J ((y, gradient U y.q), x)
  have hAdjMeas : Measurable (fun z : Phase d × Phase d => adjKernel z.1 z.2) := by
    apply hJ.continuous.measurable.comp
    exact (measurable_fst.prodMk (hgradMeas.comp measurable_fst)).prodMk measurable_snd
  have hAdjSmooth (y : Phase d) : ContDiff ℝ ∞ (fun x => adjKernel y x) := by
    change ContDiff ℝ ∞ (J ∘ fun x : Phase d => ((y, gradient U y.q), x))
    exact hJ.comp (contDiff_const.prodMk contDiff_id)
  have hAdjPoint (y x : Phase d) :
      adjKernel y x = phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => κ (x - y₀)) y := by
    cases direction <;>
      simp [adjKernel, J, GKEK.phaseLebesgueAdjointFor,
        GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint,
        GKEK.spatialLebesgueAdjointOfAdjOp]
  have hQcompact : IsCompact (Phase.q '' P) := hP.image hqcont
  have hLipU : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    hULip.locallyLipschitzOn (s := Set.univ)
  obtain ⟨Cg, hCg⟩ := exists_norm_gradient_le_on_compact U Set.univ
    (Phase.q '' P) isOpen_univ hQcompact (by intro q hq; trivial) hLipU
  let CgR : ℝ := Cg
  have hCgNonneg : 0 ≤ CgR := Cg.2
  have hgradBound (y : Phase d) (hy : y ∈ P) : ‖gradient U y.q‖ ≤ CgR := by
    have h := hCg y.q ⟨y, hy, rfl⟩
    exact_mod_cast h
  have hAdjJets (K : Set (Phase d)) (hK : IsCompact K) (i : ℕ) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ y ∈ P, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ i (fun z => adjKernel y z) x‖ ≤ c := by
    let S : Set (Phase d × Pos d) := P ×ˢ Metric.closedBall 0 CgR
    have hS : IsCompact S := hP.prod (isCompact_closedBall (0 : Pos d) CgR)
    obtain ⟨c, hc, hbound⟩ := localChainParamIteratedFDerivBound hJ S K hS hK i
    refine ⟨c, hc, ?_⟩
    intro y hy x hx
    have hball : gradient U y.q ∈ Metric.closedBall 0 CgR := by
      apply Metric.mem_closedBall.mpr
      simpa only [dist_zero_right] using hgradBound y hy
    exact hbound (y, gradient U y.q) ⟨hy, hball⟩ x hx
  have hfSliceMeas (t : ℝ) : Measurable (fun y : Phase d => f (t, y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  have hgSliceMeas (t : ℝ) : Measurable (fun y : Phase d => g (t, y)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hfSliceP (t : ℝ) : ∀ y, f (t, y) ≠ 0 → y ∈ P := by
    intro y hy
    exact hfP t (Function.mem_support.mpr hy)
  have hgSliceP (t : ℝ) : ∀ y, g (t, y) ≠ 0 → y ∈ P := by
    intro y hy
    exact hgP t (Function.mem_support.mpr hy)
  have hConvIntegralSmooth (w : ℝ × Phase d → ℝ) (hw : Measurable w)
      (hwP : ∀ t, Function.support (fun y => w (t, y)) ⊆ P)
      (hwi : ∀ t, Integrable (fun y => w (t, y)) volume) (t : ℝ) :
      ContDiff ℝ ∞ (fun x => ∫ y, w (t, y) * convKernel y x ∂volume) := by
    have hwm : Measurable (fun y : Phase d => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    have hwSupport : ∀ y, w (t, y) ≠ 0 → y ∈ P := by
      intro y hy
      exact hwP t (Function.mem_support.mpr hy)
    exact (localChainParamIntegralContDiffJets P hP (fun y => w (t, y))
      (hwi t) hwm hwSupport convKernel hConvMeas hConvSmooth hConvJets).1
  have hAdjIntegralSmooth (w : ℝ × Phase d → ℝ) (hw : Measurable w)
      (hwP : ∀ t, Function.support (fun y => w (t, y)) ⊆ P)
      (hwi : ∀ t, Integrable (fun y => w (t, y)) volume) (t : ℝ) :
      ContDiff ℝ ∞ (fun x => ∫ y, w (t, y) * adjKernel y x ∂volume) := by
    have hwm : Measurable (fun y : Phase d => w (t, y)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    have hwSupport : ∀ y, w (t, y) ≠ 0 → y ∈ P := by
      intro y hy
      exact hwP t (Function.mem_support.mpr hy)
    exact (localChainParamIntegralContDiffJets P hP (fun y => w (t, y))
      (hwi t) hwm hwSupport adjKernel hAdjMeas hAdjSmooth hAdjJets).1
  let A : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ f z.1 z.2
  let H : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ g z.1 z.2 +
    ∫ y, f (z.1, y) * phaseLebesgueAdjointFor direction U γ ε
      (fun y₀ => phaseMollifier φ δ (z.2 - y₀)) y ∂volume
  have hAdjActualMeas : Measurable (fun z : (ℝ × Phase d) × Phase d =>
      f (z.1.1, z.2) * phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => κ (z.1.2 - y₀)) z.2) := by
    have harg : Measurable (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hkarg : Measurable (fun z : (ℝ × Phase d) × Phase d =>
        (z.2, z.1.2)) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hkernel : Measurable (fun z : (ℝ × Phase d) × Phase d =>
        phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => κ (z.1.2 - y₀)) z.2) := by
      have hEq : (fun z : (ℝ × Phase d) × Phase d =>
          phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => κ (z.1.2 - y₀)) z.2) =
          fun z => adjKernel z.2 z.1.2 := by
        funext z
        exact (hAdjPoint z.2 z.1.2).symm
      simpa only [hEq, Function.comp_def] using hAdjMeas.comp hkarg
    exact (hf.comp harg).mul hkernel
  have hConvActualMeas : Measurable (fun z : (ℝ × Phase d) × Phase d =>
      f (z.1.1, z.2) * κ (z.1.2 - z.2)) := by
    have harg : Measurable (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hkarg : Measurable (fun z : (ℝ × Phase d) × Phase d =>
        (z.2, z.1.2)) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    exact (hf.comp harg).mul (by
      simpa only [Function.comp_def, convKernel] using hConvMeas.comp hkarg)
  have hConvActualStrong : StronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => f (z.1.1, z.2) * κ (z.1.2 - z.2)) :=
    hConvActualMeas.stronglyMeasurable
  have hAdjActualStrong : StronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d =>
        f (z.1.1, z.2) * phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => κ (z.1.2 - y₀)) z.2) := hAdjActualMeas.stronglyMeasurable
  have hAmeas : Measurable A := by
    have hm := (hConvActualStrong.integral_prod_right'
      (ν := (volume : Measure (Phase d)))).measurable
    simpa [A, spacetimePhaseMollify, phaseMollify, κ] using hm
  have hAdjIntegralMeas : Measurable (fun z : ℝ × Phase d =>
      ∫ y, f (z.1, y) * phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => κ (z.2 - y₀)) y ∂volume) := by
    exact (hAdjActualStrong.integral_prod_right'
      (ν := (volume : Measure (Phase d)))).measurable
  have hGConvMeas : Measurable (fun z : ℝ × Phase d =>
      ∫ y, g (z.1, y) * κ (z.2 - y) ∂volume) := by
    have harg : Measurable (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have hkarg : Measurable (fun z : (ℝ × Phase d) × Phase d =>
        (z.2, z.1.2)) := measurable_snd.prodMk (measurable_snd.comp measurable_fst)
    have hmeas : Measurable (fun z : (ℝ × Phase d) × Phase d =>
        g (z.1.1, z.2) * κ (z.1.2 - z.2)) :=
      (hg.comp harg).mul (by
        simpa only [Function.comp_def, convKernel] using hConvMeas.comp hkarg)
    exact (hmeas.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (Phase d)))).measurable
  have hHmeas : Measurable H := by
    have hsum : Measurable (fun z : ℝ × Phase d =>
        (∫ y, g (z.1, y) * κ (z.2 - y) ∂volume) +
          ∫ y, f (z.1, y) * phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => κ (z.2 - y₀)) y ∂volume) := hGConvMeas.add hAdjIntegralMeas
    simpa [H, spacetimePhaseMollify, phaseMollify, κ] using hsum
  have hAsection (t : ℝ) :
      (fun x => A (t, x)) = fun x => ∫ y, f (t, y) * convKernel y x ∂volume := by
    funext x
    rfl
  have hGsection (t : ℝ) :
      (fun x => spacetimePhaseMollify φ δ g t x) =
        fun x => ∫ y, g (t, y) * convKernel y x ∂volume := by
    funext x
    rfl
  have hAdjSection (t : ℝ) :
      (fun x => ∫ y, f (t, y) * phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => κ (x - y₀)) y ∂volume) =
        fun x => ∫ y, f (t, y) * adjKernel y x ∂volume := by
    funext x
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hAdjPoint]
  have hHsection (t : ℝ) :
      (fun x => H (t, x)) =
        (fun x => ∫ y, g (t, y) * convKernel y x ∂volume) +
          (fun x => ∫ y, f (t, y) * adjKernel y x ∂volume) := by
    funext x
    change spacetimePhaseMollify φ δ g t x +
        (∫ y, f (t, y) * phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => κ (x - y₀)) y ∂volume) =
      (∫ y, g (t, y) * convKernel y x ∂volume) +
        (∫ y, f (t, y) * adjKernel y x ∂volume)
    rw [← congrFun (hGsection t) x, ← congrFun (hAdjSection t) x]
  have hSmooth : ∀ t, ContDiff ℝ ∞ (fun x => A (t, x)) ∧
      ContDiff ℝ ∞ (fun x => H (t, x)) := by
    intro t
    refine ⟨?_, ?_⟩
    · rw [hAsection t]
      exact hConvIntegralSmooth f hf hfP hfi t
    · rw [hHsection t]
      exact (hConvIntegralSmooth g hg hgP hgi t).add
        (hAdjIntegralSmooth f hf hfP hfi t)
  refine ⟨hAmeas, hHmeas, hSmooth, ?_⟩
  intro C hC k
  obtain ⟨n, hn⟩ := localChainCompactSubsetNatBall C hC
  let K : Set (Phase d) := Metric.closedBall 0 (n : ℝ)
  have hK : IsCompact K := by
    simpa [K] using isCompact_closedBall (0 : Phase d) (n : ℝ)
  have hCK : C ⊆ K := fun x hx => Metric.ball_subset_closedBall (hn hx)
  let BC : ℕ → ℝ := fun i => Classical.choose (hConvJets K hK i)
  have hBCnonneg (i : ℕ) : 0 ≤ BC i := (Classical.choose_spec (hConvJets K hK i)).1
  have hBCbound (i : ℕ) (y : Phase d) (hy : y ∈ P) (x : Phase d)
      (hx : x ∈ Metric.ball 0 (n : ℝ)) :
      ‖iteratedFDeriv ℝ i (fun z => convKernel y z) x‖ ≤ BC i :=
    (Classical.choose_spec (hConvJets K hK i)).2 y hy x
      (Metric.ball_subset_closedBall hx)
  let BJ : ℕ → ℝ := fun i => Classical.choose (hAdjJets K hK i)
  have hBJnonneg (i : ℕ) : 0 ≤ BJ i := (Classical.choose_spec (hAdjJets K hK i)).1
  have hBJbound (i : ℕ) (y : Phase d) (hy : y ∈ P) (x : Phase d)
      (hx : x ∈ Metric.ball 0 (n : ℝ)) :
      ‖iteratedFDeriv ℝ i (fun z => adjKernel y z) x‖ ≤ BJ i :=
    (Classical.choose_spec (hAdjJets K hK i)).2 y hy x
      (Metric.ball_subset_closedBall hx)
  have hLocalConv (w : ℝ × Phase d → ℝ) (hw : Measurable w)
      (hwP : ∀ t, Function.support (fun y => w (t, y)) ⊆ P)
      (hwi : ∀ t, Integrable (fun y => w (t, y)) volume) (t : ℝ) :=
    localChainParamIntegralContDiffOn P (Metric.ball 0 (n : ℝ))
      Metric.isOpen_ball (fun y => w (t, y)) (hwi t)
      (hw.comp (measurable_const.prodMk measurable_id))
      (fun y hy => hwP t (Function.mem_support.mpr hy)) convKernel hConvMeas
      hConvSmooth BC hBCnonneg hBCbound
  have hLocalAdj (w : ℝ × Phase d → ℝ) (hw : Measurable w)
      (hwP : ∀ t, Function.support (fun y => w (t, y)) ⊆ P)
      (hwi : ∀ t, Integrable (fun y => w (t, y)) volume) (t : ℝ) :=
    localChainParamIntegralContDiffOn P (Metric.ball 0 (n : ℝ))
      Metric.isOpen_ball (fun y => w (t, y)) (hwi t)
      (hw.comp (measurable_const.prodMk measurable_id))
      (fun y hy => hwP t (Function.mem_support.mpr hy)) adjKernel hAdjMeas
      hAdjSmooth BJ hBJnonneg hBJbound
  have hLocalF := hLocalConv f hf hfP hfi
  have hLocalG := hLocalConv g hg hgP hgi
  have hLocalAdjF := hLocalAdj f hf hfP hfi
  let b : ℝ := BC k + BJ k
  have hbNonneg : 0 ≤ b := add_nonneg (hBCnonneg k) (hBJnonneg k)
  have hBClt : BC k ≤ b := le_add_of_nonneg_right (hBJnonneg k)
  have hBJlt : BJ k ≤ b := by
    dsimp [b]
    linarith [hBCnonneg k]
  refine ⟨2 * b, by positivity, ?_⟩
  intro t x hx
  have hxBall : x ∈ Metric.ball 0 (n : ℝ) := hn hx
  let Lf : ℝ := ∫ y, ‖f (t, y)‖ ∂volume
  let Lg : ℝ := ∫ y, ‖g (t, y)‖ ∂volume
  have hLf : 0 ≤ Lf := by
    dsimp [Lf]
    exact integral_nonneg fun y => abs_nonneg _
  have hLg : 0 ≤ Lg := by
    dsimp [Lg]
    exact integral_nonneg fun y => abs_nonneg _
  have hAderiv : ‖iteratedFDeriv ℝ k (fun y => A (t, y)) x‖ ≤ b * (Lf + Lg) := by
    rw [hAsection t]
    have hbound := (hLocalF t).2 k |>.2 x hxBall
    change ‖iteratedFDeriv ℝ k
        (fun z => ∫ y, f (t, y) * convKernel y z ∂volume) x‖ ≤ _
    calc
      _ ≤ BC k * Lf := by simpa [Lf] using hbound
      _ ≤ b * Lf := mul_le_mul_of_nonneg_right hBClt hLf
      _ ≤ b * (Lf + Lg) := mul_le_mul_of_nonneg_left (by linarith) hbNonneg
  have hGderiv : ‖iteratedFDeriv ℝ k
        (fun y => ∫ y₀, g (t, y₀) * convKernel y₀ y ∂volume) x‖ ≤
      BC k * Lg := by
    have hbound := (hLocalG t).2 k |>.2 x hxBall
    simpa only [Lg] using hbound
  have hAdjderiv : ‖iteratedFDeriv ℝ k
        (fun y => ∫ y₀, f (t, y₀) * adjKernel y₀ y ∂volume) x‖ ≤
      BJ k * Lf := by
    have hbound := (hLocalAdjF t).2 k |>.2 x hxBall
    simpa only [Lf] using hbound
  have hHderiv :
      ‖iteratedFDeriv ℝ k (fun y => H (t, y)) x‖ ≤ b * (Lf + Lg) := by
    rw [hHsection t]
    have hGcd : ContDiffAt ℝ k
        (fun y => ∫ y₀, g (t, y₀) * convKernel y₀ y ∂volume) x :=
      (hConvIntegralSmooth g hg hgP hgi t).contDiffAt.of_le (by simp)
    have hAdjcd : ContDiffAt ℝ k
        (fun y => ∫ y₀, f (t, y₀) * adjKernel y₀ y ∂volume) x :=
      (hAdjIntegralSmooth f hf hfP hfi t).contDiffAt.of_le (by simp)
    have hsum : iteratedFDeriv ℝ k
        ((fun y => ∫ y₀, g (t, y₀) * convKernel y₀ y ∂volume) +
          fun y => ∫ y₀, f (t, y₀) * adjKernel y₀ y ∂volume) x =
        iteratedFDeriv ℝ k
            (fun y => ∫ y₀, g (t, y₀) * convKernel y₀ y ∂volume) x +
          iteratedFDeriv ℝ k
            (fun y => ∫ y₀, f (t, y₀) * adjKernel y₀ y ∂volume) x :=
      iteratedFDeriv_add_apply hGcd hAdjcd
    rw [hsum]
    calc
      _ ≤ ‖iteratedFDeriv ℝ k
          (fun y => ∫ y₀, g (t, y₀) * convKernel y₀ y ∂volume) x‖ +
          ‖iteratedFDeriv ℝ k
            (fun y => ∫ y₀, f (t, y₀) * adjKernel y₀ y ∂volume) x‖ := norm_add_le _ _
      _ ≤ BC k * Lg + BJ k * Lf := add_le_add hGderiv hAdjderiv
      _ ≤ b * Lg + b * Lf := add_le_add
        (mul_le_mul_of_nonneg_right hBClt hLg)
        (mul_le_mul_of_nonneg_right hBJlt hLf)
      _ = b * (Lf + Lg) := by ring
  calc
    _ ≤ b * (Lf + Lg) + b * (Lf + Lg) := add_le_add hAderiv hHderiv
    _ = (2 * b) * (Lf + Lg) := by ring

end GKEK.Internal.Cauchy

end
