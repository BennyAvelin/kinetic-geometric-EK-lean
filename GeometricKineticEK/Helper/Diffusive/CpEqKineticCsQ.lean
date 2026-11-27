/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsModelIntegrals
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacityProfileMassLowerBounds
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsIdentities
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsPairings
public import GeometricKineticEK.Helper.Diffusive.CpEqKineticCsRemainderSupport
public import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
public import TauCeti.Topology.EMetricSpace.Lipschitz

/-! # Model capacity lower bound for the kinetic Cauchy--Schwarz estimate

This file proves the profile-based lower bound needed to normalize the adjoint pairing in equation
(cp:eq:kinetic-cs-Q). -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace GKEK.Internal.Diffusive

private instance instDiffusiveCpEqKineticCsQPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instDiffusiveCpEqKineticCsQPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem kineticCsQGradientHessianSymmetric {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (hLip : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ) :
    ∀ᵐ x : GKEK.Phase d ∂volume,
      ∀ i j : Fin (Module.finrank ℝ (GKEK.Phase d)),
        inner ℝ (fderiv ℝ (gradient u) x
          (stdOrthonormalBasis ℝ (GKEK.Phase d) i))
          (stdOrthonormalBasis ℝ (GKEK.Phase d) j) =
        inner ℝ (fderiv ℝ (gradient u) x
          (stdOrthonormalBasis ℝ (GKEK.Phase d) j))
          (stdOrthonormalBasis ℝ (GKEK.Phase d) i) := by
  classical
  let E := GKEK.Phase d
  let b := stdOrthonormalBasis ℝ E
  let Ω : TopologicalSpace.Opens E := ⟨Set.univ, isOpen_univ⟩
  obtain ⟨C, hC⟩ := hLip
  have hgradLip : LocallyLipschitz (gradient u) := by
    have hfdLLOn : LocallyLipschitzOn Set.univ (fderiv ℝ u) :=
      LipschitzOnWith.locallyLipschitzOn hC
    have hfdLip : LocallyLipschitz (fderiv ℝ u) :=
      locallyLipschitzOn_univ.mp hfdLLOn
    have hcomp : LocallyLipschitz
        ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ u) :=
      (InnerProductSpace.toDual ℝ E).symm.lipschitzWith.locallyLipschitz.comp hfdLip
    simpa [TauCeti.gradient_eq_toDual_symm_comp_fderiv] using hcomp
  have huWeak : TauCeti.HasWeakFDerivOn volume Ω u (fderiv ℝ u) :=
    hu.contDiffOn.hasWeakFDerivOn_fderiv
  have hgradWeak : TauCeti.HasWeakFDerivOn volume Ω (gradient u)
      (fderiv ℝ (gradient u)) := hgradLip.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hpair (i j : Fin (Module.finrank ℝ E)) :
      (fun x => inner ℝ (fderiv ℝ (gradient u) x (b j)) (b i)) =ᵐ[volume]
        fun x => inner ℝ (fderiv ℝ (gradient u) x (b i)) (b j) := by
    have hfirstI : TauCeti.HasWeakLineDerivOn volume Ω u
        (fun x => fderiv ℝ u x (b i)) (b i) := huWeak.hasWeakLineDerivOn (b i)
    have hfirstJ : TauCeti.HasWeakLineDerivOn volume Ω u
        (fun x => fderiv ℝ u x (b j)) (b j) := huWeak.hasWeakLineDerivOn (b j)
    have hgradI : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x => inner ℝ (gradient u x) (b i))
        (fun x => inner ℝ (fderiv ℝ (gradient u) x (b j)) (b i)) (b j) := by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_comm] using
        (hgradWeak.clm_comp (innerSL ℝ (b i))).hasWeakLineDerivOn (b j)
    have hgradI' : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x => fderiv ℝ u x (b i))
        (fun x => inner ℝ (fderiv ℝ (gradient u) x (b j)) (b i)) (b j) := by
      have hval : (fun x => inner ℝ (gradient u x) (b i)) =
          (fun x => fderiv ℝ u x (b i)) := by
        funext x
        rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
      exact hgradI.congr_ae (Filter.Eventually.of_forall fun x => congrFun hval x)
    have hcomm := TauCeti.HasWeakLineDerivOn.comm hfirstI hgradI' hfirstJ
    have hgradJ : TauCeti.HasWeakLineDerivOn volume Ω
        (fun x => inner ℝ (gradient u x) (b j))
        (fun x => inner ℝ (fderiv ℝ (gradient u) x (b i)) (b j)) (b i) := by
      simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        real_inner_comm] using
        (hgradWeak.clm_comp (innerSL ℝ (b j))).hasWeakLineDerivOn (b i)
    have hvalJ : (fun x => inner ℝ (gradient u x) (b j)) =
        (fun x => fderiv ℝ u x (b j)) := by
      funext x
      rw [← InnerProductSpace.toDual_apply_apply, toDual_gradient]
    have hgradJ' := hgradJ.congr_ae
      (Filter.Eventually.of_forall fun x => congrFun hvalJ x)
    simpa [Ω, Measure.restrict_univ] using hcomm.ae_eq hgradJ'
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hpair i j] with x hx i j
  exact (hx i j).symm

private theorem kineticCsQGradientHessianAdjoint {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (hLip : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ) :
    ∀ᵐ x : GKEK.Phase d ∂volume,
      (fderiv ℝ (gradient u) x).adjoint = fderiv ℝ (gradient u) x := by
  let E := GKEK.Phase d
  let b := stdOrthonormalBasis ℝ E
  filter_upwards [kineticCsQGradientHessianSymmetric u hu hLip] with x hx
  refine (ContinuousLinearMap.coe_injective ?_).symm
  rw [← ContinuousLinearMap.adjoint_toLinearMap]
  refine (LinearMap.eq_adjoint_iff_basis b.toBasis b.toBasis _ _).2 fun i j => ?_
  simpa only [ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis] using
    (hx i j).trans (real_inner_comm _ _).symm

private def kineticCsQAdjointLinear {d : ℕ} (γ : ℝ) :
    GKEK.Phase d →L[ℝ] GKEK.Phase d := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let q := -(WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
  let p := WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) +
    γ • WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  exact e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.prod q p)

private theorem kineticCsQAdjointLinear_apply {d : ℕ} (γ : ℝ)
    (x : GKEK.Phase d) :
    kineticCsQAdjointLinear γ x =
      GKEK.Phase.mk (-x.p) (x.q + γ • x.p) := by
  simp [kineticCsQAdjointLinear, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem kineticCsQAdjointTrace {d : ℕ} (γ : ℝ)
    (L : GKEK.Phase d →L[ℝ] GKEK.Phase d)
    (hL : L.adjoint = L) :
    (LinearMap.trace ℝ (GKEK.Phase d))
        ((kineticCsQAdjointLinear γ).comp L).toLinearMap =
      γ * ∑ i : Fin d,
        inner ℝ (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
          (L (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) := by
  classical
  let b₀ := EuclideanSpace.basisFun (Fin d) ℝ
  let b := b₀.prod b₀
  let eq (i : Fin d) := GKEK.Phase.mk (EuclideanSpace.single i 1) 0
  let ep (i : Fin d) := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hbq (i : Fin d) : b (Sum.inl i) = eq i := by
    simp [b, eq, b₀, GKEK.Phase.mk]
  have hbp (i : Fin d) : b (Sum.inr i) = ep i := by
    simp [b, ep, b₀, GKEK.Phase.mk]
  have hcross (i : Fin d) :
      inner ℝ (eq i) (L (ep i)) = inner ℝ (ep i) (L (eq i)) := by
    calc
      inner ℝ (eq i) (L (ep i)) = inner ℝ (L (ep i)) (eq i) :=
        real_inner_comm _ _
      _ = inner ℝ (L.adjoint (ep i)) (eq i) := by rw [hL]
      _ = inner ℝ (ep i) (L (eq i)) := L.adjoint_inner_left _ _
  have hqterm (i : Fin d) :
      inner ℝ (eq i) ((kineticCsQAdjointLinear γ).comp L (eq i)) =
        -inner ℝ (ep i) (L (eq i)) := by
    simp [ContinuousLinearMap.comp_apply, kineticCsQAdjointLinear_apply,
      GKEK.Phase.mk, eq, ep, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.prod_inner_apply, inner_neg_right]
  have hpterm (i : Fin d) :
      inner ℝ (ep i) ((kineticCsQAdjointLinear γ).comp L (ep i)) =
        inner ℝ (eq i) (L (ep i)) +
          γ * inner ℝ (ep i) (L (ep i)) := by
    simp [ContinuousLinearMap.comp_apply, kineticCsQAdjointLinear_apply,
      GKEK.Phase.mk, eq, ep, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.prod_inner_apply, inner_add_right, inner_smul_right]
  calc
    (LinearMap.trace ℝ (GKEK.Phase d))
        ((kineticCsQAdjointLinear γ).comp L).toLinearMap =
        ∑ k : Fin d ⊕ Fin d,
          inner ℝ (b k) ((kineticCsQAdjointLinear γ).comp L (b k)) :=
      LinearMap.trace_eq_sum_inner _ b
    _ = ∑ i : Fin d,
          inner ℝ (eq i) ((kineticCsQAdjointLinear γ).comp L (eq i)) +
        ∑ i : Fin d,
          inner ℝ (ep i) ((kineticCsQAdjointLinear γ).comp L (ep i)) := by
      simp only [Fintype.sum_sum_type, hbq, hbp]
    _ = γ * ∑ i : Fin d, inner ℝ (ep i) (L (ep i)) := by
      simp_rw [hqterm, hpterm]
      have hcancel :
          (∑ i : Fin d, -inner ℝ (ep i) (L (eq i))) +
            ∑ i : Fin d, inner ℝ (eq i) (L (ep i)) = 0 := by
        have hsumCross :
            (∑ i : Fin d, inner ℝ (eq i) (L (ep i))) =
              ∑ i : Fin d, inner ℝ (ep i) (L (eq i)) :=
          Finset.sum_congr rfl fun i _ => hcross i
        calc
          (∑ i : Fin d, -inner ℝ (ep i) (L (eq i))) +
              ∑ i : Fin d, inner ℝ (eq i) (L (ep i)) =
              (∑ i : Fin d, -inner ℝ (ep i) (L (eq i))) +
                ∑ i : Fin d, inner ℝ (ep i) (L (eq i)) := by
                  rw [hsumCross]
          _ = 0 := by rw [Finset.sum_neg_distrib]; ring
      calc
        (∑ i : Fin d, -inner ℝ (ep i) (L (eq i))) +
            ∑ i : Fin d,
              (inner ℝ (eq i) (L (ep i)) +
                γ * inner ℝ (ep i) (L (ep i))) =
            ((∑ i : Fin d, -inner ℝ (ep i) (L (eq i))) +
              ∑ i : Fin d, inner ℝ (eq i) (L (ep i))) +
              ∑ i : Fin d, γ * inner ℝ (ep i) (L (ep i)) := by
                rw [Finset.sum_add_distrib]
                ac_rfl
        _ = ∑ i : Fin d, γ * inner ℝ (ep i) (L (ep i)) := by rw [hcancel]; simp
        _ = γ * ∑ i : Fin d, inner ℝ (ep i) (L (ep i)) := by rw [Finset.mul_sum]
    _ = γ * ∑ i : Fin d,
          inner ℝ (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
            (L (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) := by
      rfl

private theorem kineticCsQMomentumPartialAsGradientInner {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u) (i : Fin d) :
    GKEK.phaseMomentumPartial u i = fun x =>
      inner ℝ (gradient u x) (GKEK.Internal.Diffusive.kineticCsPhasePDirection i) := by
  funext x
  let J : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let slice : GKEK.Pos d → ℝ := fun p => u (GKEK.Phase.mk x.q p)
  have hmk : (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) =
      fun p => GKEK.Phase.mk x.q 0 + J p := by
    funext p
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    simp [J, GKEK.Phase.mk]
  have hJ : HasFDerivAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) J x.p := by
    rw [hmk]
    exact J.hasFDerivAt.const_add (GKEK.Phase.mk x.q 0)
  have hmkx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hcomp : HasFDerivAt slice ((fderiv ℝ u x).comp J) x.p := by
    have h := (hu.differentiable (by norm_num) x).hasFDerivAt.comp x.p
      (by simpa [hmkx] using hJ)
    simpa [slice, Function.comp_def] using h
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ slice x.p (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  have hgrad : InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x) =
      fderiv ℝ u x := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  rw [← InnerProductSpace.toDual_apply_apply, hgrad]
  rfl

private theorem kineticCsQMomentumPartialEqFDeriv {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial u i x =
      fderiv ℝ u x (GKEK.Internal.Diffusive.kineticCsPhasePDirection i) := by
  let J : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
  let slice : GKEK.Pos d → ℝ := fun p => u (GKEK.Phase.mk x.q p)
  have hmk : (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) =
      fun p => GKEK.Phase.mk x.q 0 + J p := by
    funext p
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    simp [J, GKEK.Phase.mk]
  have hJ : HasFDerivAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) J x.p := by
    rw [hmk]
    exact J.hasFDerivAt.const_add (GKEK.Phase.mk x.q 0)
  have hmkx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hcomp : HasFDerivAt slice ((fderiv ℝ u x).comp J) x.p := by
    have h := (hu.differentiable (by norm_num) x).hasFDerivAt.comp x.p
      (by simpa [hmkx] using hJ)
    simpa [slice, Function.comp_def] using h
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ slice x.p (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv]
  rfl

private def kineticCsQPhaseQDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk (EuclideanSpace.single i 1) 0

private theorem kineticCsQPositionPartialEqFDeriv {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (i : Fin d) (x : GKEK.Phase d) :
    fderiv ℝ (fun q => u (GKEK.Phase.mk q x.p)) x.q
      (EuclideanSpace.single i 1) =
      fderiv ℝ u x (kineticCsQPhaseQDirection i) := by
  let J : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
  let slice : GKEK.Pos d → ℝ := fun q => u (GKEK.Phase.mk q x.p)
  have hmk : (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) =
      fun q => GKEK.Phase.mk 0 x.p + J q := by
    funext q
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    simp [J, GKEK.Phase.mk]
  have hJ : HasFDerivAt (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)
      J x.q := by
    rw [hmk]
    exact J.hasFDerivAt.const_add (GKEK.Phase.mk 0 x.p)
  have hmkx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hcomp : HasFDerivAt slice ((fderiv ℝ u x).comp J) x.q := by
    have h := (hu.differentiable (by norm_num) x).hasFDerivAt.comp x.q
      (by simpa [hmkx] using hJ)
    simpa [slice, Function.comp_def] using h
  rw [hcomp.fderiv]
  rfl

private theorem kineticCsQGradQEqPhaseGradientQ {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u) (x : GKEK.Phase d) :
    GKEK.gradQ (fun z => u z.2) (0, x) = (gradient u x).q := by
  let slice : GKEK.Pos d → ℝ := fun q => u (GKEK.Phase.mk q x.p)
  have hdual : InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.q) =
      fderiv ℝ slice x.q := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  ext i
  have hcoord : (gradient slice x.q) i =
      fderiv ℝ slice x.q (EuclideanSpace.single i 1) := by
    have h := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hdual
    calc
      (gradient slice x.q) i =
          InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.q)
            (EuclideanSpace.single i 1) := by
          change (WithLp.ofLp (gradient slice x.q)) i =
            inner ℝ (gradient slice x.q) (EuclideanSpace.single i 1)
          rw [EuclideanSpace.inner_single_right]
          simp
      _ = fderiv ℝ slice x.q (EuclideanSpace.single i 1) := h
  have hgrad : InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x) =
      fderiv ℝ u x := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  have hqcoord : fderiv ℝ u x (kineticCsQPhaseQDirection i) =
      (gradient u x).q i := by
    calc
      fderiv ℝ u x (kineticCsQPhaseQDirection i) =
          InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x)
            (kineticCsQPhaseQDirection i) := by rw [hgrad]
      _ = (gradient u x).q i := by
        change inner ℝ (gradient u x)
          (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) =
          (gradient u x).q i
        rw [WithLp.prod_inner_apply]
        simp only [GKEK.Phase.mk, WithLp.ofLp_toLp, GKEK.Phase.q]
        rw [EuclideanSpace.inner_single_right, inner_zero_right]
        simp
  calc
    (gradient slice x.q) i = fderiv ℝ slice x.q (EuclideanSpace.single i 1) := hcoord
    _ = fderiv ℝ u x (kineticCsQPhaseQDirection i) :=
      kineticCsQPositionPartialEqFDeriv u hu i x
    _ = (gradient u x).q i := hqcoord

private theorem kineticCsQGradPEqPhaseGradientP {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => u z.2) (0, x) = (gradient u x).p := by
  let slice : GKEK.Pos d → ℝ := fun p => u (GKEK.Phase.mk x.q p)
  have hdual : InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.p) =
      fderiv ℝ slice x.p := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  ext i
  have hcoord : (gradient slice x.p) i =
      fderiv ℝ slice x.p (EuclideanSpace.single i 1) := by
    have h := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hdual
    calc
      (gradient slice x.p) i =
          InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient slice x.p)
            (EuclideanSpace.single i 1) := by
          change (WithLp.ofLp (gradient slice x.p)) i =
            inner ℝ (gradient slice x.p) (EuclideanSpace.single i 1)
          rw [EuclideanSpace.inner_single_right]
          simp
      _ = fderiv ℝ slice x.p (EuclideanSpace.single i 1) := h
  have hgrad : InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x) =
      fderiv ℝ u x := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  have hpcoord : fderiv ℝ u x
      (GKEK.Internal.Diffusive.kineticCsPhasePDirection i) =
        (gradient u x).p i := by
    calc
      fderiv ℝ u x (GKEK.Internal.Diffusive.kineticCsPhasePDirection i) =
          InnerProductSpace.toDual ℝ (GKEK.Phase d) (gradient u x)
            (GKEK.Internal.Diffusive.kineticCsPhasePDirection i) := by rw [hgrad]
      _ = (gradient u x).p i := by
        change inner ℝ (gradient u x)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
          (gradient u x).p i
        rw [WithLp.prod_inner_apply]
        simp only [GKEK.Phase.mk, WithLp.ofLp_toLp, GKEK.Phase.p]
        rw [inner_zero_right, EuclideanSpace.inner_single_right]
        simp
  calc
    (gradient slice x.p) i = fderiv ℝ slice x.p (EuclideanSpace.single i 1) := hcoord
    _ = GKEK.phaseMomentumPartial u i x := rfl
    _ = fderiv ℝ u x (GKEK.Internal.Diffusive.kineticCsPhasePDirection i) :=
      kineticCsQMomentumPartialEqFDeriv u hu i x
    _ = (gradient u x).p i := hpcoord

private theorem kineticCsQMomentumTraceDiagonal {d : ℕ}
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (H : Fin d → GKEK.Phase d → GKEK.Pos d)
    (hHcoord : ∀ i x j, H i x j =
      fderiv ℝ (GKEK.phaseMomentumPartial u i) x
        (GKEK.Phase.mk 0 (EuclideanSpace.single j 1)))
    (x : GKEK.Phase d) (hgrad : DifferentiableAt ℝ (gradient u) x)
    (i : Fin d) :
    H i x i = inner ℝ (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
      (fderiv ℝ (gradient u) x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) := by
  let e : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hpartial : GKEK.phaseMomentumPartial u i = fun y => inner ℝ e (gradient u y) := by
    simpa only [e, GKEK.Internal.Diffusive.kineticCsPhasePDirection, real_inner_comm] using
      kineticCsQMomentumPartialAsGradientInner u hu i
  have hcomp : HasFDerivAt (fun y => inner ℝ e (gradient u y))
      ((innerSL ℝ e).comp (fderiv ℝ (gradient u) x)) x := by
    have h := (innerSL ℝ e).hasFDerivAt.comp x hgrad.hasFDerivAt
    simpa only [Function.comp_def, innerSL_apply_apply] using h
  calc
    H i x i = fderiv ℝ (GKEK.phaseMomentumPartial u i) x e := by
      simpa [e] using hHcoord i x i
    _ = fderiv ℝ (fun y => inner ℝ e (gradient u y)) x e := by rw [hpartial]
    _ = inner ℝ e (fderiv ℝ (gradient u) x e) := by
      rw [hcomp.fderiv]
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]

private theorem kineticCsQHamLocallyLipschitz {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) :
    LocallyLipschitz (GKEK.ham U) := by
  let q : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let p : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hUq : LocallyLipschitz (fun x : GKEK.Phase d => U x.q) := by
    have hq : LocallyLipschitz (fun x : GKEK.Phase d => x.q) := by
      change LocallyLipschitz (fun x => q x)
      exact q.lipschitzWith.locallyLipschitz
    simpa only [Function.comp_def] using hUlip.comp hq
  have hnorm : ContDiff ℝ 1 (fun x : GKEK.Phase d => ‖p x‖ ^ 2) := by
    simpa only [Function.comp_def] using (contDiff_norm_sq ℝ).comp p.contDiff
  have hkinetic : LocallyLipschitz (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    have h := (hnorm.div_const (2 : ℝ)).locallyLipschitz
    simpa [p, GKEK.Phase.p] using h
  have hham : GKEK.ham U =
      (fun x : GKEK.Phase d => U x.q) + fun x => ‖x.p‖ ^ 2 / 2 := by
    funext x
    simp [GKEK.ham]
  rw [hham]
  exact hUq.add hkinetic

private theorem kineticCsQHamFDerivAt {d : ℕ}
    (U : GKEK.Pos d → ℝ) (x : GKEK.Phase d)
    (hU : DifferentiableAt ℝ U x.q) :
    HasFDerivAt (GKEK.ham U)
      ((fderiv ℝ U x.q).comp (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) +
        (innerSL ℝ x.p).comp (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))) x := by
  let q : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let p : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let V : GKEK.Phase d → ℝ := fun y => U (q y)
  let W : GKEK.Phase d → ℝ := fun y => ‖p y‖ ^ 2 / 2
  have hV : HasFDerivAt V ((fderiv ℝ U x.q).comp q) x := by
    have h := hU.hasFDerivAt.comp x q.hasFDerivAt
    convert h using 1
    rfl
  have hW : HasFDerivAt W ((innerSL ℝ x.p).comp p) x := by
    have hnorm := (hasStrictFDerivAt_norm_sq (p x)).hasFDerivAt.comp x p.hasFDerivAt
    have hp : p x = x.p := by simp [p, GKEK.Phase.p]
    rw [hp] at hnorm
    have hnorm' : HasFDerivAt (fun y : GKEK.Phase d => ‖p y‖ ^ 2)
        (((2 : ℕ) • innerSL ℝ x.p) ∘SL p) x := by
      convert hnorm using 1
      rfl
    have hhalf : W = fun y => (1 / 2 : ℝ) • ‖p y‖ ^ 2 := by
      funext y
      simp [W, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hhalf]
    have hscaled := hnorm'.const_smul (1 / 2 : ℝ)
    convert hscaled using 1
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    ring
  have hEq : GKEK.ham U = V + W := by
    funext y
    simp [GKEK.ham, V, W, q, p, GKEK.Phase.q, GKEK.Phase.p]
  rw [hEq]
  exact hV.add hW

private theorem kineticCsQGibbsDensityFDerivAt {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d)
    (hU : DifferentiableAt ℝ U x.q) :
    HasFDerivAt (GKEK.gibbsDensity U ε)
      ((GKEK.gibbsDensity U ε x * (-1 / ε)) •
        ((fderiv ℝ U x.q).comp (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) +
          (innerSL ℝ x.p).comp (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))) x := by
  have hham := kineticCsQHamFDerivAt U x hU
  have hneg : HasDerivAt (fun r : ℝ => -r / ε) (-1 / ε) (GKEK.ham U x) := by
    simpa using (hasDerivAt_id (GKEK.ham U x)).neg.div_const ε
  have hout : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (Real.exp (-GKEK.ham U x / ε) * (-1 / ε)) (GKEK.ham U x) := by
    have h := (Real.hasDerivAt_exp (-GKEK.ham U x / ε)).comp
      (GKEK.ham U x) hneg
    simpa [Function.comp_def, mul_comm] using h
  have h := hout.hasFDerivAt.comp x hham
  convert h using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul, GKEK.gibbsDensity]
    ring

set_option maxHeartbeats 400000 in
-- The coordinatewise Hessian symmetry and finite-dimensional trace expansions exceed the default
-- heartbeat budget when assembled into the weighted divergence identity.
private theorem kineticCsQAdjointCurrentFormula {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ) (hu : ContDiff ℝ 1 u)
    (hLip : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ)
    (H : Fin d → GKEK.Phase d → GKEK.Pos d)
    (hHcoord : ∀ i x j, H i x j =
      fderiv ℝ (GKEK.phaseMomentumPartial u i) x
        (GKEK.Phase.mk 0 (EuclideanSpace.single j 1))) :
    ∀ᵐ x ∂volume,
      ε * GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v •
          GKEK.Phase.mk (-(gradient u v).p)
            ((gradient u v).q + γ • (gradient u v).p)) x =
      GKEK.gibbsDensity U ε x *
        (-inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) +
          γ * ε * ∑ i : Fin d, H i x i) := by
  classical
  let E := GKEK.Phase d
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).prod
    (EuclideanSpace.basisFun (Fin d) ℝ)
  let ρ := GKEK.gibbsDensity U ε
  let T : GKEK.Phase d →L[ℝ] GKEK.Phase d :=
    kineticCsQAdjointLinear (d := d) γ
  let F : GKEK.Phase d → GKEK.Phase d := fun y => ρ y • T (gradient u y)
  obtain ⟨C, hC⟩ := hLip
  have hLip' : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ := ⟨C, hC⟩
  have hgradLip : LocallyLipschitz (gradient u) := by
    have hfdLip : LocallyLipschitz (fderiv ℝ u) :=
      locallyLipschitzOn_univ.mp hC.locallyLipschitzOn
    have hRiesz : LocallyLipschitz ((InnerProductSpace.toDual ℝ E).symm) :=
      (InnerProductSpace.toDual ℝ E).symm.lipschitzWith.locallyLipschitz
    have h := hRiesz.comp hfdLip
    simpa [TauCeti.gradient_eq_toDual_symm_comp_fderiv] using h
  have hhamLip : LocallyLipschitz (GKEK.ham U) :=
    kineticCsQHamLocallyLipschitz U hUlip
  have hhamAE : ∀ᵐ x : E ∂volume, DifferentiableAt ℝ (GKEK.ham U) x := by
    filter_upwards [hhamLip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  have hgradAE : ∀ᵐ x : E ∂volume, DifferentiableAt ℝ (gradient u) x := by
    filter_upwards [hgradLip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  filter_upwards [hhamAE, hgradAE,
    kineticCsQGradientHessianAdjoint u hu hLip'] with x hhamDiff hgradDiff hsym
  let qInc : GKEK.Pos d →L[ℝ] E :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
  have hmkQ : (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) =
      fun q => GKEK.Phase.mk 0 x.p + qInc q := by
    funext q
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ
      (GKEK.Pos d) (GKEK.Pos d)).injective
    change WithLp.ofLp (GKEK.Phase.mk q x.p) =
      WithLp.ofLp (GKEK.Phase.mk 0 x.p + qInc q)
    rw [WithLp.ofLp_add]
    simp [qInc, GKEK.Phase.mk]
  have hqInc : HasFDerivAt (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)
      qInc x.q := by
    rw [hmkQ]
    exact qInc.hasFDerivAt.const_add (GKEK.Phase.mk 0 x.p)
  have hsliceHam : DifferentiableAt ℝ
      (fun q : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk q x.p)) x.q := by
    have hmkx : GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    have h := hhamDiff.hasFDerivAt.comp x.q (by simpa [hmkx] using hqInc)
    exact h.differentiableAt
  have hsliceEq : (fun q : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk q x.p)) =
      fun q => U q + ‖x.p‖ ^ 2 / 2 := by
    funext q
    simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hUdiff : DifferentiableAt ℝ U x.q := by
    have hplus : DifferentiableAt ℝ (fun q : GKEK.Pos d => U q + ‖x.p‖ ^ 2 / 2) x.q := by
      simpa only [← hsliceEq] using hsliceHam
    have hsub := hplus.sub_const (‖x.p‖ ^ 2 / 2)
    simpa only [add_sub_cancel_right] using hsub
  have hρ : HasFDerivAt ρ
      ((ρ x * (-1 / ε)) •
        ((fderiv ℝ U x.q).comp
            (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) +
          (innerSL ℝ x.p).comp
            (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))) x :=
    kineticCsQGibbsDensityFDerivAt U ε x hUdiff
  have hgradF : HasFDerivAt (fun y : E => T (gradient u y))
      (T.comp (fderiv ℝ (gradient u) x)) x := by
    have h := T.hasFDerivAt.comp x hgradDiff.hasFDerivAt
    simpa only [Function.comp_def] using h
  have hF : HasFDerivAt F
      (ρ x • (T.comp (fderiv ℝ (gradient u) x)) +
        (fderiv ℝ ρ x).smulRight (T (gradient u x))) x := by
    have h := hρ.smul hgradF
    change HasFDerivAt (ρ • fun y : GKEK.Phase d => T (gradient u y))
      (ρ x • (T.comp (fderiv ℝ (gradient u) x)) +
        (fderiv ℝ ρ x).smulRight (T (gradient u x))) x
    rw [hρ.fderiv]
    exact h
  have hdivTrace :
      GKEK.Internal.Assembly.weakPhaseDivergence F x =
        (LinearMap.trace ℝ E) (fderiv ℝ F x).toLinearMap := by
    change (∑ i,
      inner ℝ ((stdOrthonormalBasis ℝ E) i)
        (fderiv ℝ F x ((stdOrthonormalBasis ℝ E) i))) = _
    exact (LinearMap.trace_eq_sum_inner (fderiv ℝ F x).toLinearMap
      (stdOrthonormalBasis ℝ E)).symm
  have hRankOne :
      (∑ k : Fin d ⊕ Fin d,
        (fderiv ℝ ρ x) (b k) * inner ℝ (b k) (T (gradient u x))) =
        fderiv ℝ ρ x (T (gradient u x)) := by
    calc
      _ = (fderiv ℝ ρ x)
          (∑ k : Fin d ⊕ Fin d,
            inner ℝ (b k) (T (gradient u x)) • b k) := by
          symm
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp [map_smul, mul_comm]
      _ = fderiv ℝ ρ x (T (gradient u x)) := by rw [b.sum_repr']
  have htraceProduct :
      (LinearMap.trace ℝ E) (fderiv ℝ F x).toLinearMap =
        (fderiv ℝ ρ x) (T (gradient u x)) +
          ρ x * (LinearMap.trace ℝ E)
            ((T.comp (fderiv ℝ (gradient u) x)).toLinearMap) := by
    calc
      _ = ∑ k : Fin d ⊕ Fin d,
          inner ℝ (b k) (fderiv ℝ F x (b k)) :=
        LinearMap.trace_eq_sum_inner _ b
      _ = (∑ k : Fin d ⊕ Fin d,
          (fderiv ℝ ρ x) (b k) * inner ℝ (b k) (T (gradient u x))) +
          ∑ k : Fin d ⊕ Fin d,
            ρ x * inner ℝ (b k)
              ((T.comp (fderiv ℝ (gradient u) x)) (b k)) := by
        simp_rw [hF.fderiv]
        simp only [add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
          inner_add_right, inner_smul_right]
        rw [Finset.sum_add_distrib]
        ac_rfl
      _ = fderiv ℝ ρ x (T (gradient u x)) +
          ρ x * (LinearMap.trace ℝ E)
            ((T.comp (fderiv ℝ (gradient u) x)).toLinearMap) := by
        rw [hRankOne, ← Finset.mul_sum]
        exact congrArg (fun t : ℝ => fderiv ℝ ρ x (T (gradient u x)) + ρ x * t)
          (LinearMap.trace_eq_sum_inner
            ((T.comp (fderiv ℝ (gradient u) x)).toLinearMap) b).symm
  have htraceHessian :
      (LinearMap.trace ℝ E)
        ((T.comp (fderiv ℝ (gradient u) x)).toLinearMap) =
          γ * ∑ i : Fin d, H i x i := by
    rw [kineticCsQAdjointTrace γ (fderiv ℝ (gradient u) x) hsym]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    exact (kineticCsQMomentumTraceDiagonal u hu H hHcoord x hgradDiff i).symm
  have hhamDeriv := kineticCsQHamFDerivAt U x hUdiff
  have hρDeriv : fderiv ℝ ρ x =
      (ρ x * (-1 / ε)) • fderiv ℝ (GKEK.ham U) x := by
    rw [hρ.fderiv, hhamDeriv.fderiv]
  have hρEval :
      ε * fderiv ℝ ρ x (T (gradient u x)) =
        -ρ x * fderiv ℝ (GKEK.ham U) x (T (gradient u x)) := by
    have hscale : ε * (ρ x * (-1 / ε)) = -ρ x := by
      field_simp [ne_of_gt hε]
    rw [hρDeriv, smul_apply]
    change ε • ((ρ x * (-1 / ε)) •
      fderiv ℝ (GKEK.ham U) x (T (gradient u x))) = _
    rw [smul_smul, hscale, smul_eq_mul]
  have hgradU : InnerProductSpace.toDual ℝ (GKEK.Pos d) (gradient U x.q) =
      fderiv ℝ U x.q := by
    simp [TauCeti.gradient_eq_toDual_symm_comp_fderiv]
  have hUApply (v : GKEK.Pos d) :
      fderiv ℝ U x.q v = inner ℝ (gradient U x.q) v := by
    rw [← hgradU, InnerProductSpace.toDual_apply_apply]
  have hhamEval :
      -fderiv ℝ (GKEK.ham U) x (T (gradient u x)) =
        -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) := by
    rw [hhamDeriv.fderiv, kineticCsQAdjointLinear_apply]
    change -((fderiv ℝ U x.q) (-(gradient u x).p) +
        inner ℝ x.p ((gradient u x).q + γ • (gradient u x).p)) = _
    rw [hUApply, kineticCsQGradQEqPhaseGradientQ u hu x,
      kineticCsQGradPEqPhaseGradientP u hu x]
    rw [inner_neg_right, inner_add_right, real_inner_smul_right,
      inner_sub_left, real_inner_smul_left]
    ring
  have hformula : ε * GKEK.Internal.Assembly.weakPhaseDivergence F x =
      ρ x * (-inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
        inner ℝ (gradient U x.q - γ • x.p)
          (GKEK.gradP (fun z => u z.2) (0, x)) +
        γ * ε * ∑ i : Fin d, H i x i) := by
    rw [hdivTrace, htraceProduct]
    calc
      ε * (fderiv ℝ ρ x (T (gradient u x)) +
          ρ x * (LinearMap.trace ℝ E)
            ((T.comp (fderiv ℝ (gradient u) x)).toLinearMap)) =
        ε * fderiv ℝ ρ x (T (gradient u x)) +
          ε * ρ x * (LinearMap.trace ℝ E)
            ((T.comp (fderiv ℝ (gradient u) x)).toLinearMap) := by ring
      _ = ρ x * (-fderiv ℝ (GKEK.ham U) x (T (gradient u x))) +
          ε * ρ x * (γ * ∑ i : Fin d, H i x i) := by
            rw [hρEval, htraceHessian]
            ring
      _ = ρ x * (-inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) +
          γ * ε * ∑ i : Fin d, H i x i) := by rw [hhamEval]; ring
  have hF_eq : F = fun v => ρ v •
      GKEK.Phase.mk (-(gradient u v).p)
        ((gradient u v).q + γ • (gradient u v).p) := by
    funext v
    change ρ v • kineticCsQAdjointLinear γ (gradient u v) = _
    rw [kineticCsQAdjointLinear_apply]
  rw [← hF_eq]
  exact hformula

/-! The following product rule is used for the compact lifting error. Its weak derivative
representative is supplied by `kineticCsRemainderSupport`; local Lipschitz regularity identifies
that representative with the classical derivative almost everywhere. -/

private theorem kineticCsQWeightedErrorCurrentFormula {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (w : GKEK.Phase d → GKEK.Phase d) (hWlip : LocallyLipschitz w)
    (D : GKEK.Phase d → GKEK.Phase d →L[ℝ] GKEK.Phase d)
    (hD : TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ w D) :
    ∀ᵐ x ∂volume,
      GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v • kineticCsQAdjointLinear γ (w v)) x =
      fderiv ℝ (GKEK.gibbsDensity U ε) x (kineticCsQAdjointLinear γ (w x)) +
        GKEK.gibbsDensity U ε x *
          (LinearMap.trace ℝ (GKEK.Phase d))
            ((kineticCsQAdjointLinear γ).comp (D x)).toLinearMap := by
  classical
  let E := GKEK.Phase d
  let Ω : TopologicalSpace.Opens E := ⟨Set.univ, isOpen_univ⟩
  let ρ : E → ℝ := GKEK.gibbsDensity U ε
  let T : E →L[ℝ] E := kineticCsQAdjointLinear γ
  have hhamLip : LocallyLipschitz (GKEK.ham U) :=
    kineticCsQHamLocallyLipschitz U hUlip
  have hρLip : LocallyLipschitz ρ := by
    have hexp : LocallyLipschitz (fun t : ℝ => Real.exp (-t / ε)) :=
      ContDiff.locallyLipschitz (𝕂 := ℝ)
        (Real.contDiff_exp.comp (contDiff_id.neg.div_const ε))
    have hEq : ρ = fun x => Real.exp (-GKEK.ham U x / ε) := by
      funext x
      rfl
    rw [hEq]
    exact hexp.comp hhamLip
  have hClass : TauCeti.HasWeakFDerivOn volume Ω w (fderiv ℝ w) :=
    hWlip.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  have hDae : D =ᵐ[volume] fderiv ℝ w := by
    simpa [Ω] using hD.ae_eq hClass
  have hhamAE : ∀ᵐ x : E ∂volume, DifferentiableAt ℝ (GKEK.ham U) x := by
    filter_upwards [hhamLip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  have hWAΕ : ∀ᵐ x : E ∂volume, DifferentiableAt ℝ w x := by
    filter_upwards [hWlip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  filter_upwards [hhamAE, hWAΕ, hDae] with x hhamDiff hwDiff hDxf
  have hUdiff : DifferentiableAt ℝ U x.q := by
    have hmkx : GKEK.Phase.mk x.q x.p = x := by
      change WithLp.toLp 2 (WithLp.ofLp x) = x
      exact WithLp.toLp_ofLp 2 x
    let qInc : GKEK.Pos d →L[ℝ] E :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))
    have hmkQ : (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) =
        fun q => GKEK.Phase.mk 0 x.p + qInc q := by
      funext q
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).injective
      change WithLp.ofLp (GKEK.Phase.mk q x.p) =
        WithLp.ofLp (GKEK.Phase.mk 0 x.p + qInc q)
      rw [WithLp.ofLp_add]
      simp [qInc, GKEK.Phase.mk]
    have hqInc : HasFDerivAt (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p)
        qInc x.q := by
      rw [hmkQ]
      exact qInc.hasFDerivAt.const_add (GKEK.Phase.mk 0 x.p)
    have hsliceHam : DifferentiableAt ℝ
        (fun q : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk q x.p)) x.q := by
      have h := hhamDiff.hasFDerivAt.comp x.q (by simpa [hmkx] using hqInc)
      exact h.differentiableAt
    have hsliceEq : (fun q : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk q x.p)) =
        fun q => U q + ‖x.p‖ ^ 2 / 2 := by
      funext q
      simp [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    have hplus : DifferentiableAt ℝ
        (fun q : GKEK.Pos d => U q + ‖x.p‖ ^ 2 / 2) x.q := by
      simpa only [← hsliceEq] using hsliceHam
    have hsub := hplus.sub_const (‖x.p‖ ^ 2 / 2)
    simpa only [add_sub_cancel_right] using hsub
  have hρDeriv := kineticCsQGibbsDensityFDerivAt U ε x hUdiff
  have hρDeriv' : HasFDerivAt ρ (fderiv ℝ ρ x) x := by
    have hρ : HasFDerivAt ρ
        ((ρ x * (-1 / ε)) •
          ((fderiv ℝ U x.q).comp
              (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) +
            (innerSL ℝ x.p).comp
              (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)))) x := by
      simpa only [ρ] using hρDeriv
    rw [hρ.fderiv]
    exact hρ
  have hwFDeriv := T.hasFDerivAt.comp x hwDiff.hasFDerivAt
  have hF : HasFDerivAt (fun y : E => ρ y • T (w y))
      (ρ x • (T.comp (fderiv ℝ w x)) +
        (fderiv ℝ ρ x).smulRight (T (w x))) x := by
    have h := hρDeriv'.smul hwFDeriv
    change HasFDerivAt (ρ • fun y : E => T (w y))
      (ρ x • (T.comp (fderiv ℝ w x)) +
        (fderiv ℝ ρ x).smulRight (T (w x))) x at h
    change HasFDerivAt (ρ • fun y : E => T (w y))
      (ρ x • (T.comp (fderiv ℝ w x)) +
        (fderiv ℝ ρ x).smulRight (T (w x))) x
    exact h
  have hdivTrace :
      GKEK.Internal.Assembly.weakPhaseDivergence (fun v => ρ v • T (w v)) x =
        (LinearMap.trace ℝ E) (fderiv ℝ (fun v : E => ρ v • T (w v)) x).toLinearMap := by
    change (∑ i,
      inner ℝ ((stdOrthonormalBasis ℝ E) i)
        (fderiv ℝ (fun v : E => ρ v • T (w v)) x
          ((stdOrthonormalBasis ℝ E) i))) = _
    exact (LinearMap.trace_eq_sum_inner
      (fderiv ℝ (fun v : E => ρ v • T (w v)) x).toLinearMap
      (stdOrthonormalBasis ℝ E)).symm
  have hRankOne :
      (∑ k : Fin (Module.finrank ℝ E),
        (fderiv ℝ ρ x ((stdOrthonormalBasis ℝ E) k)) *
          inner ℝ ((stdOrthonormalBasis ℝ E) k) (T (w x))) =
        fderiv ℝ ρ x (T (w x)) := by
    calc
      _ = fderiv ℝ ρ x
          (∑ k : Fin (Module.finrank ℝ E),
            inner ℝ ((stdOrthonormalBasis ℝ E) k) (T (w x)) •
              (stdOrthonormalBasis ℝ E) k) := by
          symm
          rw [map_sum]
          apply Finset.sum_congr rfl
          intro k hk
          simp [map_smul, mul_comm]
      _ = fderiv ℝ ρ x (T (w x)) := by
        rw [(stdOrthonormalBasis ℝ E).sum_repr']
  have htraceProduct :
      (LinearMap.trace ℝ E)
        (fderiv ℝ (fun v : E => ρ v • T (w v)) x).toLinearMap =
          fderiv ℝ ρ x (T (w x)) +
            ρ x * (LinearMap.trace ℝ E)
              ((T.comp (fderiv ℝ w x)).toLinearMap) := by
    calc
      _ = ∑ k : Fin (Module.finrank ℝ E),
          inner ℝ ((stdOrthonormalBasis ℝ E) k)
            (fderiv ℝ (fun v : E => ρ v • T (w v)) x
              ((stdOrthonormalBasis ℝ E) k)) :=
        LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)
      _ = (∑ k : Fin (Module.finrank ℝ E),
            (fderiv ℝ ρ x ((stdOrthonormalBasis ℝ E) k)) *
              inner ℝ ((stdOrthonormalBasis ℝ E) k) (T (w x))) +
          ∑ k : Fin (Module.finrank ℝ E),
            ρ x * inner ℝ ((stdOrthonormalBasis ℝ E) k)
              ((T.comp (fderiv ℝ w x)) ((stdOrthonormalBasis ℝ E) k)) := by
        simp_rw [hF.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.smulRight_apply, inner_add_right, inner_smul_right]
        rw [Finset.sum_add_distrib]
        ac_rfl
      _ = fderiv ℝ ρ x (T (w x)) +
          ρ x * (LinearMap.trace ℝ E)
            ((T.comp (fderiv ℝ w x)).toLinearMap) := by
        rw [hRankOne, ← Finset.mul_sum]
        exact congrArg (fun t : ℝ => fderiv ℝ ρ x (T (w x)) + ρ x * t)
          (LinearMap.trace_eq_sum_inner
            ((T.comp (fderiv ℝ w x)).toLinearMap)
            (stdOrthonormalBasis ℝ E)).symm
  rw [hdivTrace, htraceProduct, hDxf]

private theorem kineticCsQLocallyLipschitzMulReal {α : Type*} [PseudoEMetricSpace α]
    {f g : α → ℝ} (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x * g x) := by
  have hmul : LocallyLipschitz (fun p : ℝ × ℝ => p.1 * p.2) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_fst.mul contDiff_snd)
  exact hmul.comp (hf.prodMk hg)

private theorem kineticCsQLocallyLipschitzSmul {α E : Type*} [PseudoEMetricSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ContinuousSMul ℝ E]
    {f : α → ℝ} {g : α → E}
    (hf : LocallyLipschitz f) (hg : LocallyLipschitz g) :
    LocallyLipschitz (fun x => f x • g x) := by
  have hsmul : LocallyLipschitz (fun p : ℝ × E => p.1 • p.2) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_fst.smul contDiff_snd)
  exact hsmul.comp (hf.prodMk hg)

private theorem kineticCsQCutoffClampLipschitz (θ : KineticProfileCutoff) :
    ∃ K : ℝ≥0, LipschitzWith K
      (fun t : ℝ => θ.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) t)) := by
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith
    (θ.smooth.mono Set.Icc_subset_Ici_self) (by simp)
    (convex_Icc (0 : ℝ) 2) isCompact_Icc
  refine ⟨K * 1, ?_⟩
  have h1 : LipschitzWith K ((Icc (0 : ℝ) 2).domRestrict θ.toFun) :=
    lipschitzOnWith_iff_restrict.1 hK
  exact h1.comp (LipschitzWith.projIcc (by norm_num))

private theorem kineticCsQCutoffClampEq (θ : KineticProfileCutoff) {t : ℝ}
    (ht : 0 ≤ t) :
    θ.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) t) = θ.toFun t := by
  by_cases h2 : t ≤ 2
  · rw [Set.projIcc_of_mem _ ⟨ht, h2⟩]
  · rw [Set.projIcc_of_right_le _ (le_of_lt (not_le.1 h2))]
    rw [θ.zero _ le_rfl, θ.zero t (le_of_lt (not_le.1 h2))]

private noncomputable def kineticCsQIntegrand (θ : KineticProfileCutoff)
    (g : ℝ → ℝ) (δ ε : ℝ) : ℝ → ℝ :=
  fun s => θ.toFun (g s / δ) * Real.exp (-g s / ε)

private theorem kineticCsQIntegrandLocallyLipschitz (θ : KineticProfileCutoff)
    {g : ℝ → ℝ} (hg : LocallyLipschitz g) (hg0 : ∀ s, 0 ≤ g s)
    {δ : ℝ} (hδ : 0 < δ) (ε : ℝ) :
    LocallyLipschitz (kineticCsQIntegrand θ g δ ε) := by
  obtain ⟨K, hK⟩ := kineticCsQCutoffClampLipschitz θ
  have hdiv : LocallyLipschitz (fun t : ℝ => t / δ) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.div_const δ)
  have hneg : LocallyLipschitz (fun t : ℝ => -t / ε) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.neg.div_const ε)
  have h1 : LocallyLipschitz
      (fun s => θ.toFun (Set.projIcc (0 : ℝ) 2 (by norm_num) (g s / δ))) :=
    hK.locallyLipschitz.comp (hdiv.comp hg)
  have h2 : LocallyLipschitz (fun s => Real.exp (-g s / ε)) :=
    (ContDiff.locallyLipschitz (𝕂 := ℝ) Real.contDiff_exp).comp (hneg.comp hg)
  have h3 := kineticCsQLocallyLipschitzMulReal h1 h2
  convert h3 using 2 with s
  simp only [kineticCsQIntegrand]
  rw [kineticCsQCutoffClampEq θ (div_nonneg (hg0 s) hδ.le)]

private theorem kineticCsQIntegrandZero (θ : KineticProfileCutoff)
    {g : ℝ → ℝ} {δ ε : ℝ} (hδ : 0 < δ) {s : ℝ}
    (hs : 2 * δ ≤ g s) : kineticCsQIntegrand θ g δ ε s = 0 := by
  simp only [kineticCsQIntegrand]
  rw [θ.zero _ ((le_div_iff₀ hδ).2 hs), zero_mul]

private theorem kineticCsQLocallyLipschitzOfEventuallyEq
    {α β : Type*} [PseudoEMetricSpace α] [PseudoEMetricSpace β] {f : α → β}
    (h : ∀ x, ∃ g : α → β, LocallyLipschitz g ∧ f =ᶠ[𝓝 x] g) : LocallyLipschitz f := by
  intro x
  obtain ⟨g, hg, hfg⟩ := h x
  obtain ⟨K, t, ht, hK⟩ := hg x
  refine ⟨K, t ∩ {y | f y = g y}, inter_mem ht hfg, ?_⟩
  intro a ha b hb
  rw [ha.2, hb.2]
  exact hK ha.1 hb.1

private theorem kineticCsQProfileDerivativeLocallyLipschitz {φ : ℝ → ℝ}
    (hφ : LocallyLipschitz φ) {a b : ℝ} (hab : a < b) (L : ℝ)
    (hza : ∀ᶠ s in 𝓝 a, φ s = 0) (hzb : ∀ᶠ s in 𝓝 b, φ s = 0) :
    LocallyLipschitz (fun s => if s ∈ Ioo a b then -(φ s) / L else 0) := by
  have hneg' : LocallyLipschitz (fun t : ℝ => -t / L) :=
    ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_id.neg.div_const L)
  have hneg : LocallyLipschitz (fun s => -(φ s) / L) := hneg'.comp hφ
  refine kineticCsQLocallyLipschitzOfEventuallyEq fun x => ?_
  by_cases hx : x ∈ Ioo a b
  · refine ⟨_, hneg, ?_⟩
    filter_upwards [isOpen_Ioo.mem_nhds hx] with s hs
    simp only [hs, ↓reduceIte]
  · refine ⟨fun _ => 0, (LipschitzWith.const 0).locallyLipschitz, ?_⟩
    have hx' : x ≤ a ∨ b ≤ x := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hx
      exact hx
    have hz : ∀ᶠ s in 𝓝 x, φ s = 0 ∨ s ∉ Ioo a b := by
      rcases hx' with h | h
      · rcases h.lt_or_eq with h | h
        · filter_upwards [Iio_mem_nhds h] with s hs
          exact Or.inr fun h' => (not_lt.2 hs.le) h'.1
        · subst h
          filter_upwards [hza] with s hs
          exact Or.inl hs
      · rcases h.lt_or_eq with h | h
        · filter_upwards [Ioi_mem_nhds h] with s hs
          exact Or.inr fun h' => (not_lt.2 hs.le) h'.2
        · subst h
          filter_upwards [hzb] with s hs
          exact Or.inl hs
    filter_upwards [hz] with s hs
    rcases hs with hs | hs
    · by_cases hsI : s ∈ Ioo a b
      · simp only [hsI, ↓reduceIte, hs, neg_zero, zero_div]
      · simp only [hsI, ↓reduceIte]
    · simp only [hs, ↓reduceIte]

private theorem kineticCsQDerivZeroOfConstLeft {f : ℝ → ℝ} {s c : ℝ}
    (h : ∀ t ≤ s, f t = c) : deriv f s = 0 := by
  by_cases hd : DifferentiableAt ℝ f s
  · have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Iic s)
    have h0 : HasDerivWithinAt f 0 (Iic s) s :=
      (hasDerivWithinAt_const s (Iic s) c).congr (fun t ht => h t ht) (h s le_rfl)
    exact (uniqueDiffWithinAt_Iic s).eq_deriv _ h1 h0
  · exact deriv_zero_of_not_differentiableAt hd

private theorem kineticCsQDerivZeroOfConstRight {f : ℝ → ℝ} {s c : ℝ}
    (h : ∀ t, s ≤ t → f t = c) : deriv f s = 0 := by
  by_cases hd : DifferentiableAt ℝ f s
  · have h1 := hd.hasDerivAt.hasDerivWithinAt (s := Ici s)
    have h0 : HasDerivWithinAt f 0 (Ici s) s :=
      (hasDerivWithinAt_const s (Ici s) c).congr (fun t ht => h t ht) (h s le_rfl)
    exact (uniqueDiffWithinAt_Ici s).eq_deriv _ h1 h0
  · exact deriv_zero_of_not_differentiableAt hd

private theorem kineticCsQPrimitiveDerivative {φ : ℝ → ℝ} (hφ : Continuous φ)
    {a b : ℝ} (hab : a < b) (L : ℝ) :
    let f : ℝ → ℝ := fun s =>
      if s ∈ Ioo a b then (∫ t in s..b, φ t) / L else if s ≤ a then 1 else 0
    ∀ s, deriv f s = if s ∈ Ioo a b then -(φ s) / L else 0 := by
  intro f s
  by_cases hs : s ∈ Ioo a b
  · simp only [hs, ↓reduceIte]
    have hev : f =ᶠ[𝓝 s] fun t => (∫ u in t..b, φ u) / L := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      simp only [f, ht, ↓reduceIte]
    have hd : HasDerivAt (fun t => ∫ u in t..b, φ u) (-φ s) s :=
      intervalIntegral.integral_hasDerivAt_left (hφ.intervalIntegrable _ _)
        (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
    exact ((hd.div_const L).congr_of_eventuallyEq hev).deriv
  · simp only [hs, ↓reduceIte]
    have hs' : s ≤ a ∨ b ≤ s := by
      rw [mem_Ioo, not_and_or, not_lt, not_lt] at hs
      exact hs
    rcases hs' with h | h
    · refine kineticCsQDerivZeroOfConstLeft (c := 1) fun t ht => ?_
      have h1 : t ∉ Ioo a b := fun h' => (not_lt.2 (ht.trans h)) h'.1
      simp only [f, h1, ht.trans h, ↓reduceIte]
    · refine kineticCsQDerivZeroOfConstRight (c := 0) fun t ht => ?_
      have h1 : t ∉ Ioo a b := fun h' => (not_lt.2 (h.trans ht)) h'.2
      have h2 : ¬ t ≤ a := not_le.2 (hab.trans_le (h.trans ht))
      simp only [f, h1, h2, ↓reduceIte]

private theorem kineticCsQFieldEqS_mul {d : ℕ} (z n : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (fLong : ℝ → ℝ)
    (hchi : ∀ y, chi y ≠ 0 → y ∈ Y)
    (hf : ∀ s, s ∉ I → deriv fLong s = 0) :
    kineticCsField z P I Y chi fLong n = fun v =>
      (chi (WithLp.ofLp (P.symm (v - z))).2 *
        deriv fLong (WithLp.ofLp (P.symm (v - z))).1) • n := by
  funext v
  unfold kineticCsField
  by_cases hv : v ∈ (fun c => z + P c) '' (WithLp.toLp 2 '' (I ×ˢ Y))
  · simp only [hv, ↓reduceIte]
  · simp only [hv, ↓reduceIte]
    symm
    rw [smul_eq_zero]
    left
    by_contra hne
    have h1 : chi (WithLp.ofLp (P.symm (v - z))).2 ≠ 0 := left_ne_zero_of_mul hne
    have h2 : deriv fLong (WithLp.ofLp (P.symm (v - z))).1 ≠ 0 := right_ne_zero_of_mul hne
    have hsI : (WithLp.ofLp (P.symm (v - z))).1 ∈ I := by
      by_contra h
      exact h2 (hf _ h)
    apply hv
    refine ⟨P.symm (v - z), ⟨WithLp.ofLp (P.symm (v - z)),
      ⟨hsI, hchi _ h1⟩, ?_⟩, ?_⟩
    · simp
    · simp

private theorem kineticCsQChartCoordinatesLocallyLipschitz {d : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) :
    LocallyLipschitz (fun v : GKEK.Phase d =>
      (WithLp.ofLp (P.symm (v - z))).1) ∧
    LocallyLipschitz (fun v : GKEK.Phase d =>
      (WithLp.ofLp (P.symm (v - z))).2) := by
  have h0 : LipschitzWith 1 (fun v : GKEK.Phase d => v - z) := by
    refine LipschitzWith.of_dist_le_mul fun v w => ?_
    simp
  have h1 : LipschitzWith _ (fun v : GKEK.Phase d => P.symm (v - z)) :=
    (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)).lipschitzWith.comp h0
  have h2 : LipschitzWith 1 (fun c : GKEK.Chart (2 * d - 1) => WithLp.ofLp c) :=
    WithLp.prod_lipschitzWith_ofLp 2 ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))
  exact ⟨(LipschitzWith.prod_fst.comp (h2.comp h1)).locallyLipschitz,
    (LipschitzWith.prod_snd.comp (h2.comp h1)).locallyLipschitz⟩

private theorem kineticCsQFieldLocallyLipschitz {d : ℕ} (z n : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (chi : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (theta : KineticProfileCutoff)
    (g : ℝ → ℝ) (delta : ℝ → ℝ) (ε sMinus sPlus rtilde : ℝ)
    (hg : LocallyLipschitz g) (hg0 : ∀ s, 0 ≤ g s)
    (hI : I = Ioo sMinus sPlus) (hlt : sMinus < sPlus)
    (hgm : g sMinus = 4 * rtilde) (hgp : g sPlus = 4 * rtilde)
    (hδ : 0 < delta ε) (hδr : delta ε < rtilde)
    (hchi : ContDiff ℝ ∞ chi ∧ tsupport chi ⊆ Y) :
    LocallyLipschitz (kineticCsField z P I Y chi
      (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2 n) := by
  have hzero : ∀ {e : ℝ}, g e = 4 * rtilde →
      ∀ᶠ s in 𝓝 e, kineticCsQIntegrand theta g (delta ε) ε s = 0 := by
    intro e he
    have hc : ∀ᶠ s in 𝓝 e, 2 * delta ε < g s := by
      refine hg.continuous.continuousAt.eventually (lt_mem_nhds ?_)
      rw [he]
      linarith
    filter_upwards [hc] with s hs
    exact kineticCsQIntegrandZero theta hδ hs.le
  have hlt' : sMinus < sPlus := hlt
  let phi : ℝ → ℝ := kineticCsQIntegrand theta g (delta ε) ε
  let L : ℝ := ∫ s in Ioo sMinus sPlus, phi s
  have hphiLip : LocallyLipschitz phi := by
    dsimp [phi]
    exact kineticCsQIntegrandLocallyLipschitz theta hg hg0 hδ ε
  have hphiCont : Continuous phi := hphiLip.continuous
  have hder := kineticCsQPrimitiveDerivative hphiCont hlt' L
  have hfdef : (kineticCsProfileTerms theta g delta (Ioo sMinus sPlus)
      sMinus sPlus ε).2.2 = fun s =>
        if s ∈ Ioo sMinus sPlus then (∫ t in s..sPlus, phi t) / L
        else if s ≤ sMinus then 1 else 0 := by
    classical
    funext s
    simp only [kineticCsProfileTerms, phi, L, kineticCsQIntegrand]
  have hw := kineticCsQProfileDerivativeLocallyLipschitz hphiLip hlt' L
    (hzero hgm) (hzero hgp)
  have hcoord := kineticCsQChartCoordinatesLocallyLipschitz z P
  let c : GKEK.Phase d → ℝ := fun v =>
    chi (WithLp.ofLp (P.symm (v - z))).2 *
      (if (WithLp.ofLp (P.symm (v - z))).1 ∈ Ioo sMinus sPlus then
        -(phi (WithLp.ofLp (P.symm (v - z))).1) / L else 0)
  have hcLip : LocallyLipschitz c := by
    exact kineticCsQLocallyLipschitzMulReal
      ((ContDiff.locallyLipschitz (𝕂 := ℝ) (hchi.1.of_le (by norm_num))).comp hcoord.2)
      (hw.comp hcoord.1)
  have hfderivFormula : ∀ s,
      deriv (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2 s =
        if s ∈ Ioo sMinus sPlus then -phi s / L else 0 := by
    rw [hI]
    rw [hfdef]
    exact hder
  have hfzero : ∀ s, s ∉ I →
      deriv (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2 s = 0 := by
    intro s hs
    have hs' : s ∉ Ioo sMinus sPlus := by simpa [hI] using hs
    rw [hfderivFormula s]
    simp [hs']
  have hchiY : ∀ y, chi y ≠ 0 → y ∈ Y := by
    intro y hy
    exact hchi.2 (subset_tsupport _ hy)
  have hfield := kineticCsQFieldEqS_mul z n P I Y chi _ hchiY hfzero
  have hderiv' : ∀ s,
      deriv (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2 s =
        if s ∈ Ioo sMinus sPlus then -phi s / L else 0 := by
    simpa only [hI] using hfderivFormula
  rw [hfield]
  have hcEq : c = fun v =>
      chi (WithLp.ofLp (P.symm (v - z))).2 *
        deriv (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2
          (WithLp.ofLp (P.symm (v - z))).1 := by
    funext v
    simp only [c, hderiv']
  have hcField : (fun v =>
      (chi (WithLp.ofLp (P.symm (v - z))).2 *
        deriv (kineticCsProfileTerms theta g delta I sMinus sPlus ε).2.2
          (WithLp.ofLp (P.symm (v - z))).1) • n) = fun v => c v • n := by
    funext v
    rw [← congrFun hcEq v]
  rw [hcField]
  exact (ContDiff.locallyLipschitz (𝕂 := ℝ)
    (contDiff_fst.smul contDiff_snd)).comp (hcLip.prodMk (LipschitzWith.const n).locallyLipschitz)

private theorem kineticCsQLocallyLipschitzFDerivBound {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (hf : LocallyLipschitz f) {K : Set E} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖fderiv ℝ f x‖ ≤ C := by
  let Ω : TopologicalSpace.Opens E := ⟨Set.univ, isOpen_univ⟩
  obtain ⟨δ, hδ, -⟩ := hK.exists_cthickening_subset_open isOpen_univ
    (by intro x hx; trivial)
  let Kext : Set E := Metric.cthickening δ K
  have hKext : IsCompact Kext := hK.cthickening
  have hLipOn : LocallyLipschitzOn Kext f :=
    hf.locallyLipschitzOn.mono (subset_univ _)
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hKext hLipOn
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hxint : x ∈ interior Kext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨x, hx, by simp [hδ]⟩
  have hLipInterior : LipschitzOnWith C f (interior Kext) := hC.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hxint) hLipInterior
  exact hderiv

private theorem kineticCsQGibbsDensityFDerivHamAt {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d)
    (hham : DifferentiableAt ℝ (GKEK.ham U) x) :
    HasFDerivAt (GKEK.gibbsDensity U ε)
      ((GKEK.gibbsDensity U ε x * (-1 / ε)) • fderiv ℝ (GKEK.ham U) x) x := by
  have hneg : HasDerivAt (fun r : ℝ => -r / ε) (-1 / ε) (GKEK.ham U x) := by
    simpa using (hasDerivAt_id (GKEK.ham U x)).neg.div_const ε
  have houter : HasDerivAt (fun r : ℝ => Real.exp (-r / ε))
      (Real.exp (-GKEK.ham U x / ε) * (-1 / ε)) (GKEK.ham U x) := by
    have h := (Real.hasDerivAt_exp (-GKEK.ham U x / ε)).comp
      (GKEK.ham U x) hneg
    simpa [Function.comp_def, mul_comm] using h
  have h := houter.hasFDerivAt.comp x hham.hasFDerivAt
  convert h using 1
  · rfl
  · ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      smul_apply, smul_eq_mul]
    simp [GKEK.gibbsDensity, div_eq_mul_inv, mul_comm, mul_assoc]

private theorem kineticCsQTraceNormBound {d : ℕ}
    (L : GKEK.Phase d →L[ℝ] GKEK.Phase d) :
    |(LinearMap.trace ℝ (GKEK.Phase d)) L.toLinearMap| ≤
      (Module.finrank ℝ (GKEK.Phase d) : ℝ) * ‖L‖ := by
  let b := stdOrthonormalBasis ℝ (GKEK.Phase d)
  rw [LinearMap.trace_eq_sum_inner L.toLinearMap b]
  calc
    |∑ i, inner ℝ (b i) (L (b i))| ≤ ∑ i, |inner ℝ (b i) (L (b i))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ (GKEK.Phase d)), ‖L‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hinner := abs_real_inner_le_norm (b i) (L (b i))
      have hL := L.le_opNorm (b i)
      calc
        |inner ℝ (b i) (L (b i))| ≤ ‖b i‖ * ‖L (b i)‖ := hinner
        _ ≤ ‖b i‖ * (‖L‖ * ‖b i‖) := by
          exact mul_le_mul_of_nonneg_left hL (norm_nonneg _)
        _ = ‖L‖ := by simp [b.orthonormal.norm_eq_one i]
    _ = (Module.finrank ℝ (GKEK.Phase d) : ℝ) * ‖L‖ := by simp

private theorem kineticCsQWeakGradientCoordLocallyIntegrable {d : ℕ}
    {u : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G) (i : Fin d) :
    LocallyIntegrableOn (fun x => G x i) Set.univ volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKU hK
  have hKmem : MemLp G 2 (volume.restrict K) := hG.2.2.2.1 K hK hKU
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  let instDiffusiveCpEqKineticCsQFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  have hKcoord : MemLp (fun x => G x i) 2 (volume.restrict K) := by
    change MemLp (fun x => EuclideanSpace.proj (𝕜 := ℝ) i (G x)) 2 _
    exact hKmem.continuousLinearMap_comp (EuclideanSpace.proj (𝕜 := ℝ) i)
  exact hKcoord.integrable (by norm_num)

private theorem kineticCsQWeakGradientMulTestIntegrable {d : ℕ}
    {u : GKEK.Phase d → ℝ} {G : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G) (i : Fin d)
    (a : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    Integrable (fun x => G x i * a x) volume := by
  have hGloc := kineticCsQWeakGradientCoordLocallyIntegrable hG i
  have hloc : LocallyIntegrableOn (fun x => G x i * a x) Set.univ volume :=
    hGloc.mul_continuousOn ha.1.continuous.continuousOn isOpen_univ.isLocallyClosed
  have hprodK : IntegrableOn (fun x => G x i * a x) (tsupport a) volume :=
    hloc.integrableOn_compact_subset (subset_univ _) ha.2
  have hsupp : Function.support (fun x => G x i * a x) ⊆ tsupport a := by
    intro x hx
    apply subset_tsupport a
    apply Function.mem_support.mpr
    intro hax
    apply hx
    simp [hax]
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hprodK

private theorem kineticCsQWeakMomentumGradientsAgree {d : ℕ}
    {u : GKEK.Phase d → ℝ} {G H : GKEK.Phase d → GKEK.Pos d}
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ u G)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ u H) :
    G =ᵐ[volume] H := by
  have hcoord (i : Fin d) : ∀ᵐ x ∂volume, G x i = H x i := by
    have hGcoord := kineticCsQWeakGradientCoordLocallyIntegrable
      (u := u) hG i
    have hHcoord := kineticCsQWeakGradientCoordLocallyIntegrable
      (u := u) hH i
    have hloc : LocallyIntegrableOn (fun x => G x i - H x i) Set.univ volume :=
      hGcoord.sub hHcoord
    have hzero := hG.1.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
      intro a ha hcompact haU
      let haTest : GKEK.IsPhaseTest a := ⟨ha, hcompact⟩
      have hGtest := hG.2.2.2.2 a haTest (subset_univ _) i
      have hHtest := hH.2.2.2.2 a haTest (subset_univ _) i
      have hGint := kineticCsQWeakGradientMulTestIntegrable hG i a haTest
      have hHint := kineticCsQWeakGradientMulTestIntegrable hH i a haTest
      have hpair : ∫ x, G x i * a x ∂volume = ∫ x, H x i * a x ∂volume := by
        have hGtest' : ∫ x, u x * GKEK.phaseMomentumPartial a i x ∂volume =
            -∫ x, G x i * a x ∂volume := by simpa using hGtest
        have hHtest' : ∫ x, u x * GKEK.phaseMomentumPartial a i x ∂volume =
            -∫ x, H x i * a x ∂volume := by simpa using hHtest
        linarith
      have hset : ∫ x in Set.univ, (G x i - H x i) * a x ∂volume = 0 := by
        have hfun : (fun x => (G x i - H x i) * a x) =
            (fun x => G x i * a x - H x i * a x) := by
          funext x
          ring
        rw [hfun, integral_sub hGint.integrableOn hHint.integrableOn]
        have hpair' : ∫ x in Set.univ, G x i * a x ∂volume =
            ∫ x in Set.univ, H x i * a x ∂volume := by
          simpa only [Measure.restrict_univ] using hpair
        linarith
      have hwhole : ∫ x, a x * (G x i - H x i) ∂volume = 0 := by
        simpa [Measure.restrict_univ, mul_comm] using hset
      simpa [smul_eq_mul, mul_comm] using hwhole)
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp (hx (Set.mem_univ x))
  have hAll := ae_all_iff.2 hcoord
  filter_upwards [hAll] with x hx
  ext i
  exact hx i

private theorem kineticCsQExponentialPolynomialTendsto (s c : ℝ) (hc : 0 < c) :
    Tendsto (fun ε : ℝ => ε ^ (-s) * Real.exp (-c / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s c hc).comp
    tendsto_inv_nhdsGT_zero
  have heq : (fun ε : ℝ => ε ^ (-s) * Real.exp (-c / ε)) =
      fun ε => (ε⁻¹) ^ s * Real.exp (-c * ε⁻¹) := by
    funext ε
    rw [Real.rpow_neg_eq_inv_rpow]
    simp only [div_eq_mul_inv]
  rw [heq]
  change Tendsto (fun ε : ℝ => (ε⁻¹) ^ s * Real.exp (-c * ε⁻¹))
    (𝓝[>] (0 : ℝ)) (𝓝 0)
  exact hbase

private theorem kineticCsQCapacityAdjointPairingAsDivergence {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (qa qb : GKEK.Pos d)
    (hStanding : GKEK.Standing U qa qb) (lam : ℝ)
    (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hAB : Disjoint A B) (etaA etaB : Measure (GKEK.Phase d))
    (hSource : GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
      (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) etaA etaB)
    (u : GKEK.Phase d → ℝ) (huCompact : HasCompactSupport u)
    (hu : ContDiff ℝ 1 u)
    (hLip : ∃ C, LipschitzOnWith C (fderiv ℝ u) Set.univ)
    (hBoundary : ∃ OA OB : Set (GKEK.Phase d), IsOpen OA ∧ IsOpen OB ∧
      A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
      (∀ x ∈ OA, u x = 1) ∧ (∀ x ∈ OB, u x = 0)) :
    ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A etaA) =
      -ε * ∫ x, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x *
        GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => GKEK.gibbsDensity U ε v •
            GKEK.Phase.mk (-(gradient u v).p)
              ((gradient u v).q + γ • (gradient u v).p)) x ∂volume := by
  classical
  let h : GKEK.Phase d → ℝ :=
    GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  obtain ⟨_, _, _, _, _, _, hLiftPairing⟩ :=
    GKEK.Internal.Diffusive.kineticCsIdentities U γ ε hγ hε qa qb hStanding
      lam hLevel A B hA hB hAB etaA etaB hSource
  obtain ⟨Hcap, hHcap, _hIntCap, hCapPair⟩ :=
    hLiftPairing u huCompact hu hLip hBoundary
  obtain ⟨H, hH, _, _, hHcoord⟩ :=
    GKEK.Internal.Diffusive.kineticCsC1LipLiftMomentumDerivatives u huCompact hu hLip
  have hAgree (i : Fin d) : Hcap i =ᵐ[volume] H i :=
    kineticCsQWeakMomentumGradientsAgree (hHcap i) (hH i)
  have hGibbsAbs : GKEK.gibbs U ε ≪ volume := by
    change volume.withDensity _ ≪ volume
    exact withDensity_absolutelyContinuous volume _
  have hAgreeGibbs (i : Fin d) : Hcap i =ᵐ[GKEK.gibbs U ε] H i :=
    (hAgree i).filter_mono hGibbsAbs.ae_le
  have hCapPair' : ENNReal.toReal
      (GKEK.Internal.Assembly.sourceCapacityMass A etaA) =
      ∫ x, h x * (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
        inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => u z.2) (0, x)) +
        γ * ε * ∑ i : Fin d, H i x i)) ∂GKEK.gibbs U ε := by
    calc
      _ = ∫ x, h x * (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) +
          γ * ε * ∑ i : Fin d, Hcap i x i)) ∂GKEK.gibbs U ε := hCapPair
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_all_iff.2 hAgreeGibbs] with x hx
        have hsum : ∑ i : Fin d, (Hcap i x) i = ∑ i : Fin d, (H i x) i := by
          apply Finset.sum_congr rfl
          intro i hi
          exact congrArg (fun v : GKEK.Pos d => v i) (hx i)
        rw [hsum]
  have hCurrentFormula := kineticCsQAdjointCurrentFormula U hUlip γ ε hε u hu hLip H hHcoord
  have hCurrentFormula' : ∀ᵐ x ∂volume,
      ε * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => ρ v • GKEK.Phase.mk (-(gradient u v).p)
            ((gradient u v).q + γ • (gradient u v).p)) x =
        ρ x * (-inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
          inner ℝ (gradient U x.q - γ • x.p)
            (GKEK.gradP (fun z => u z.2) (0, x)) +
          γ * ε * ∑ i : Fin d, H i x i) := by
    simpa [ρ] using hCurrentFormula
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hUlip.continuous.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hρcont : Continuous ρ := by
    change Continuous (fun x : GKEK.Phase d => Real.exp
      (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact Real.continuous_exp.comp
      (hUq.add ((continuous_pow 2).comp hp |>.div_const 2) |>.neg.div_const ε)
  have hρmeas : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) volume := by
    exact (ENNReal.continuous_ofReal.comp hρcont).measurable.aemeasurable
  have hρtop : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  let φ : GKEK.Phase d → ℝ := fun x =>
    h x * (-( -inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
      inner ℝ (gradient U x.q - γ • x.p) (GKEK.gradP (fun z => u z.2) (0, x)) +
      γ * ε * ∑ i : Fin d, H i x i))
  have hDensityIntegral :
      ∫ x, φ x ∂GKEK.gibbs U ε = ∫ x, ρ x * φ x ∂volume := by
    calc
      ∫ x, φ x ∂GKEK.gibbs U ε =
          ∫ x, (ENNReal.ofReal (ρ x)).toReal • φ x ∂volume := by
            simpa [GKEK.gibbs, GKEK.gibbsDensity, ρ] using
              (integral_withDensity_eq_integral_toReal_smul₀ hρmeas hρtop φ)
      _ = ∫ x, ρ x * φ x ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hρpos : 0 < ρ x := by simp [ρ, GKEK.gibbsDensity, Real.exp_pos]
        rw [ENNReal.toReal_ofReal (le_of_lt hρpos)]
        simp only [smul_eq_mul]
  have hVolumeFormula :
      (fun x => ρ x * φ x) =ᵐ[volume] fun x =>
        h x * (-(ε * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => ρ v • GKEK.Phase.mk (-(gradient u v).p)
            ((gradient u v).q + γ • (gradient u v).p)) x)) := by
    filter_upwards [hCurrentFormula'] with x hx
    calc
      ρ x * φ x = h x * (-(ρ x *
          (-inner ℝ x.p (GKEK.gradQ (fun z => u z.2) (0, x)) +
            inner ℝ (gradient U x.q - γ • x.p)
              (GKEK.gradP (fun z => u z.2) (0, x)) +
            γ * ε * ∑ i : Fin d, H i x i))) := by
          dsimp [φ]
          ring
      _ = h x * (-(ε * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => ρ v • GKEK.Phase.mk (-(gradient u v).p)
            ((gradient u v).q + γ • (gradient u v).p)) x)) := by rw [← hx]
  calc
    _ = ∫ x, φ x ∂GKEK.gibbs U ε := hCapPair'
    _ = ∫ x, ρ x * φ x ∂volume := hDensityIntegral
    _ = ∫ x, h x * (-(ε * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => ρ v • GKEK.Phase.mk (-(gradient u v).p)
            ((gradient u v).q + γ • (gradient u v).p)) x)) ∂volume := by
        exact integral_congr_ae hVolumeFormula
    _ = -ε * ∫ x, h x * GKEK.Internal.Assembly.weakPhaseDivergence
          (fun v => ρ v • GKEK.Phase.mk (-(gradient u v).p)
            ((gradient u v).q + γ • (gradient u v).p)) x ∂volume := by
        have hfun : (fun x => h x * (-(ε *
            GKEK.Internal.Assembly.weakPhaseDivergence
              (fun v => ρ v • GKEK.Phase.mk (-(gradient u v).p)
                ((gradient u v).q + γ • (gradient u v).p)) x))) =
            fun x => (-ε) * (h x * GKEK.Internal.Assembly.weakPhaseDivergence
              (fun v => ρ v • GKEK.Phase.mk (-(gradient u v).p)
                ((gradient u v).q + γ • (gradient u v).p)) x) := by
          funext x
          ring
        rw [hfun, integral_const_mul]

private theorem kineticCsQWeightedErrorPointwiseBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (γ ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (Hstar rtilde : ℝ)
    (K : Set (GKEK.Phase d))
    (B : ℝ) (hB : 0 ≤ B)
    (hBbound : ∀ x ∈ K, ‖fderiv ℝ (GKEK.ham U) x‖ ≤ B)
    (w : GKEK.Phase d → GKEK.Phase d) (hWlip : LocallyLipschitz w)
    (D : GKEK.Phase d → GKEK.Phase d →L[ℝ] GKEK.Phase d)
    (hD : TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ w D)
    (hSupport : tsupport w ⊆ K ∩ {x | Hstar + rtilde / 4 ≤ GKEK.ham U x})
    (C N : ℝ) (hC : 0 < C)
    (hPoly : ∀ᵐ x ∂volume, ‖w x‖ + ‖D x‖ ≤ C * ε ^ (-N)) :
    let C₁ : ℝ := (C + 1) * (‖kineticCsQAdjointLinear (d := d) γ‖ + 1) *
      (B + Module.finrank ℝ (GKEK.Phase d) + 1)
    0 < C₁ ∧ ∀ᵐ x ∂volume,
      |ε * GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v • kineticCsQAdjointLinear γ (w v)) x| ≤
        C₁ * ε ^ (-N) * Real.exp (-(Hstar + rtilde / 4) / ε) := by
  classical
  let E := GKEK.Phase d
  let T : E →L[ℝ] E := kineticCsQAdjointLinear γ
  let ρ : E → ℝ := GKEK.gibbsDensity U ε
  let F : E → E := fun x => ρ x • T (w x)
  have hhamLip : LocallyLipschitz (GKEK.ham U) :=
    kineticCsQHamLocallyLipschitz U hUlip
  have hFSupport : Function.support F ⊆ tsupport w := by
    intro x hx
    by_contra hnot
    have hwx : w x = 0 := by
      by_contra hne
      have hsupp : Function.support w ⊆ tsupport w := subset_tsupport _
      exact hnot (hsupp (Function.mem_support.mpr hne))
    exact hx (by simp [F, hwx])
  have hFtsupport : tsupport F ⊆ tsupport w :=
    closure_minimal hFSupport (isClosed_tsupport w)
  have hDivSupportFunction : Function.support
      (GKEK.Internal.Assembly.weakPhaseDivergence F) ⊆ tsupport F := by
    intro x hx
    by_contra hnot
    apply hx
    have hfd : fderiv ℝ F x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    simp [GKEK.Internal.Assembly.weakPhaseDivergence, hfd]
  have hDivSupport : tsupport (GKEK.Internal.Assembly.weakPhaseDivergence F) ⊆ K := by
    calc
      _ ⊆ tsupport F := closure_minimal hDivSupportFunction
        (isClosed_tsupport F)
      _ ⊆ tsupport w := hFtsupport
      _ ⊆ K := hSupport.trans Set.inter_subset_left
  have hFormula := kineticCsQWeightedErrorCurrentFormula U hUlip γ ε w hWlip D hD
  have hhamAE : ∀ᵐ x : E ∂volume, DifferentiableAt ℝ (GKEK.ham U) x := by
    filter_upwards [hhamLip.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  let m : ℝ := Module.finrank ℝ E
  let C₁ : ℝ := (C + 1) * (‖T‖ + 1) * (B + m + 1)
  have hC₁ : 0 < C₁ := by dsimp [C₁, m]; positivity
  have hcoef : C * ‖T‖ * (B + m) ≤ C₁ := by
    dsimp [C₁, m]
    have hT : 0 ≤ ‖T‖ := norm_nonneg _
    have hC' : C ≤ C + 1 := by linarith
    have hT' : ‖T‖ ≤ ‖T‖ + 1 := by linarith
    have hBm : 0 ≤ B + (Module.finrank ℝ E : ℝ) := by positivity
    have hCT : C * ‖T‖ ≤ (C + 1) * (‖T‖ + 1) := by
      calc
        C * ‖T‖ ≤ (C + 1) * ‖T‖ := mul_le_mul_of_nonneg_right hC' hT
        _ ≤ (C + 1) * (‖T‖ + 1) :=
          mul_le_mul_of_nonneg_left hT' (by positivity)
    have hBm' : B + (Module.finrank ℝ E : ℝ) ≤
        B + (Module.finrank ℝ E : ℝ) + 1 := by linarith
    have hCTnonneg : 0 ≤ (C + 1) * (‖T‖ + 1) := by positivity
    calc
      C * ‖T‖ * (B + (Module.finrank ℝ E : ℝ)) ≤
          ((C + 1) * (‖T‖ + 1)) * (B + (Module.finrank ℝ E : ℝ)) :=
        mul_le_mul_of_nonneg_right hCT hBm
      _ ≤ (C + 1) * (‖T‖ + 1) * (B + (Module.finrank ℝ E : ℝ) + 1) := by
        exact mul_le_mul_of_nonneg_left hBm' hCTnonneg
  refine ⟨hC₁, ?_⟩
  filter_upwards [hFormula, hPoly, hhamAE] with x hformula hpoly hhamdiff
  change |ε * GKEK.Internal.Assembly.weakPhaseDivergence F x| ≤ _
  by_cases hxK : x ∈ K
  · by_cases hxw : x ∈ tsupport w
    · have hhigh : Hstar + rtilde / 4 ≤ GKEK.ham U x := (hSupport hxw).2
      have hρpos : 0 < ρ x := by
        dsimp [ρ, GKEK.gibbsDensity]
        exact Real.exp_pos _
      have hρbound : ρ x ≤ Real.exp (-(Hstar + rtilde / 4) / ε) := by
        apply Real.exp_le_exp.mpr
        exact div_le_div_of_nonneg_right (neg_le_neg hhigh) hε.le
      have hρderiv := kineticCsQGibbsDensityFDerivHamAt U ε x hhamdiff
      have hρf : fderiv ℝ ρ x =
          (ρ x * (-1 / ε)) • fderiv ℝ (GKEK.ham U) x := hρderiv.fderiv
      have hP : 0 ≤ C * ε ^ (-N) := by positivity
      have hwBound : ‖w x‖ ≤ C * ε ^ (-N) := by
        linarith [hpoly, norm_nonneg (D x)]
      have hDBound : ‖D x‖ ≤ C * ε ^ (-N) := by
        linarith [hpoly, norm_nonneg (w x)]
      have hEval : |fderiv ℝ ρ x (T (w x))| ≤
          ‖fderiv ℝ ρ x‖ * (‖T‖ * ‖w x‖) := by
        calc
          _ ≤ ‖fderiv ℝ ρ x‖ * ‖T (w x)‖ := by
            simpa only [Real.norm_eq_abs] using
              (fderiv ℝ ρ x).le_opNorm (T (w x))
          _ ≤ _ := mul_le_mul_of_nonneg_left (T.le_opNorm (w x)) (norm_nonneg _)
      have hρderivNorm : ‖fderiv ℝ ρ x‖ ≤ (ρ x / ε) * B := by
        rw [hρf]
        calc
          ‖(ρ x * (-1 / ε)) • fderiv ℝ (GKEK.ham U) x‖ =
              |ρ x * (-1 / ε)| * ‖fderiv ℝ (GKEK.ham U) x‖ := norm_smul _ _
          _ = (ρ x / ε) * ‖fderiv ℝ (GKEK.ham U) x‖ := by
            rw [abs_mul, abs_of_pos hρpos, abs_div,
              abs_of_neg (by norm_num : (-1 : ℝ) < 0), abs_of_pos hε]
            ring
          _ ≤ (ρ x / ε) * B :=
            mul_le_mul_of_nonneg_left (hBbound x hxK) (by positivity)
      have hcomp : ‖T.comp (D x)‖ ≤ ‖T‖ * ‖D x‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      have htrace : |(LinearMap.trace ℝ E)
          ((T.comp (D x)).toLinearMap)| ≤ m * ‖T‖ * ‖D x‖ := by
        calc
          |(LinearMap.trace ℝ E) ((T.comp (D x)).toLinearMap)| ≤
              (Module.finrank ℝ E : ℝ) * ‖T.comp (D x)‖ :=
            kineticCsQTraceNormBound (T.comp (D x))
          _ ≤ (Module.finrank ℝ E : ℝ) * (‖T‖ * ‖D x‖) :=
            mul_le_mul_of_nonneg_left hcomp (by positivity)
          _ = m * ‖T‖ * ‖D x‖ := by dsimp [m]; ring
      have hterm1 : |ε * fderiv ℝ ρ x (T (w x))| ≤
          ρ x * B * ‖T‖ * (C * ε ^ (-N)) := by
        rw [abs_mul, abs_of_pos hε]
        calc
          ε * |fderiv ℝ ρ x (T (w x))| ≤
              ε * (‖fderiv ℝ ρ x‖ * (‖T‖ * ‖w x‖)) :=
            mul_le_mul_of_nonneg_left hEval hε.le
          _ ≤ ε * ((ρ x / ε) * B * (‖T‖ * (C * ε ^ (-N)))) := by
            gcongr
          _ = ρ x * B * ‖T‖ * (C * ε ^ (-N)) := by field_simp
      have hterm1' := hterm1
      rw [abs_mul, abs_of_pos hε] at hterm1'
      have hterm2 : |ε * (ρ x * (LinearMap.trace ℝ E)
          ((T.comp (D x)).toLinearMap))| ≤
          ρ x * m * ‖T‖ * (C * ε ^ (-N)) := by
        rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hρpos]
        calc
          ε * (ρ x * |(LinearMap.trace ℝ E)
              ((T.comp (D x)).toLinearMap)|) ≤
              ε * (ρ x * (m * ‖T‖ * ‖D x‖)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left htrace (by positivity)) hε.le
          _ ≤ 1 * (ρ x * (m * ‖T‖ * (C * ε ^ (-N)))) := by gcongr
          _ = ρ x * m * ‖T‖ * (C * ε ^ (-N)) := by ring
      have hterm2' := hterm2
      rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hρpos] at hterm2'
      have hterm2'' : ε * |ρ x * (LinearMap.trace ℝ E)
          ((T.comp (D x)).toLinearMap)| ≤
          ρ x * m * ‖T‖ * (C * ε ^ (-N)) := by
        calc
          ε * |ρ x * (LinearMap.trace ℝ E)
              ((T.comp (D x)).toLinearMap)| =
              ε * (ρ x * |(LinearMap.trace ℝ E)
                ((T.comp (D x)).toLinearMap)|) := by
                  rw [abs_mul, abs_of_pos hρpos]
          _ ≤ ρ x * m * ‖T‖ * (C * ε ^ (-N)) := hterm2'
      have hdivBound : |ε * GKEK.Internal.Assembly.weakPhaseDivergence F x| ≤
          ρ x * ‖T‖ * (B + m) * (C * ε ^ (-N)) := by
        rw [hformula]
        calc
          |ε * (fderiv ℝ ρ x (T (w x)) +
              ρ x * (LinearMap.trace ℝ E)
                ((T.comp (D x)).toLinearMap))| =
              ε * |fderiv ℝ ρ x (T (w x)) +
                ρ x * (LinearMap.trace ℝ E)
                  ((T.comp (D x)).toLinearMap)| := by
            rw [abs_mul, abs_of_pos hε]
          _ ≤ ε * (|fderiv ℝ ρ x (T (w x))| +
                |ρ x * (LinearMap.trace ℝ E)
                  ((T.comp (D x)).toLinearMap)|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hε.le
          _ = ε * |fderiv ℝ ρ x (T (w x))| +
                ε * |ρ x * (LinearMap.trace ℝ E)
                  ((T.comp (D x)).toLinearMap)| := by ring
          _ ≤ ρ x * B * ‖T‖ * (C * ε ^ (-N)) +
              ρ x * m * ‖T‖ * (C * ε ^ (-N)) := add_le_add hterm1' hterm2''
          _ = _ := by ring
      have hcoef' : 0 ≤ C * ‖T‖ * (B + m) := by positivity
      calc
        _ ≤ ρ x * ‖T‖ * (B + m) * (C * ε ^ (-N)) := hdivBound
        _ = (C * ‖T‖ * (B + m)) * ε ^ (-N) * ρ x := by ring
        _ ≤ C₁ * ε ^ (-N) * Real.exp (-(Hstar + rtilde / 4) / ε) := by
          have hpow : 0 ≤ ε ^ (-N) := by positivity
          have hcoefpow := mul_le_mul_of_nonneg_right hcoef hpow
          have hrightnonneg : 0 ≤ C₁ * ε ^ (-N) := by positivity
          exact mul_le_mul hcoefpow hρbound (le_of_lt hρpos) hrightnonneg
    · have hdiv0 : GKEK.Internal.Assembly.weakPhaseDivergence F x = 0 := by
        by_contra hne
        have hxD : x ∈ Function.support (GKEK.Internal.Assembly.weakPhaseDivergence F) :=
          Function.mem_support.mpr hne
        have hxF : x ∈ tsupport F := hDivSupportFunction hxD
        exact hxw (hFtsupport hxF)
      change |ε * GKEK.Internal.Assembly.weakPhaseDivergence F x| ≤ _
      rw [hdiv0]
      simp only [mul_zero, abs_zero]
      have hpow : 0 ≤ ε ^ (-N) := by positivity
      exact mul_nonneg (mul_nonneg (le_of_lt hC₁) hpow)
        (le_of_lt (Real.exp_pos _))
  · have hdiv0 : GKEK.Internal.Assembly.weakPhaseDivergence F x = 0 := by
      by_contra hne
      have hxD : x ∈ Function.support (GKEK.Internal.Assembly.weakPhaseDivergence F) :=
        Function.mem_support.mpr hne
      exact hxK (hDivSupport (subset_tsupport _ hxD))
    change |ε * GKEK.Internal.Assembly.weakPhaseDivergence F x| ≤ _
    rw [hdiv0]
    simp only [mul_zero, abs_zero]
    have hpow : 0 ≤ ε ^ (-N) := by positivity
    exact mul_nonneg (mul_nonneg (le_of_lt hC₁) hpow)
      (le_of_lt (Real.exp_pos _))

private theorem kineticCsQWeakPhaseDivergenceAdd {d : ℕ}
    (F G : GKEK.Phase d → GKEK.Phase d)
    (hF : LocallyLipschitz F) (hG : LocallyLipschitz G) :
    GKEK.Internal.Assembly.weakPhaseDivergence (fun x => F x + G x) =ᵐ[volume]
      fun x => GKEK.Internal.Assembly.weakPhaseDivergence F x +
        GKEK.Internal.Assembly.weakPhaseDivergence G x := by
  have hFa : ∀ᵐ x : GKEK.Phase d ∂volume, DifferentiableAt ℝ F x := by
    filter_upwards [hF.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  have hGa : ∀ᵐ x : GKEK.Phase d ∂volume, DifferentiableAt ℝ G x := by
    filter_upwards [hG.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ] with x hx
    exact hx (Set.mem_univ x)
  filter_upwards [hFa, hGa] with x hFx hGx
  change ∑ i, inner ℝ ((stdOrthonormalBasis ℝ (GKEK.Phase d)) i)
      (fderiv ℝ (fun y => F y + G y) x
        ((stdOrthonormalBasis ℝ (GKEK.Phase d)) i)) = _
  have hder := fderiv_fun_add hFx hGx
  rw [hder]
  simp [GKEK.Internal.Assembly.weakPhaseDivergence, add_apply,
    inner_add_right, Finset.sum_add_distrib]

private theorem kineticCsQCompactIntegralBound {d : ℕ}
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (f : GKEK.Phase d → ℝ) (hf : Integrable f volume)
    (M : ℝ) (_hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂volume, |f x| ≤ K.indicator (fun _ => M) x) :
    |∫ x, f x ∂volume| ≤ M * (volume K).toReal := by
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  have hMInt : Integrable (fun _ : GKEK.Phase d => M) (volume.restrict K) := by
    change IntegrableOn (fun _ : GKEK.Phase d => M) K volume
    exact integrableOn_const hKfinite.ne
  have hMajorant : Integrable (K.indicator (fun _ : GKEK.Phase d => M)) volume :=
    (integrable_indicator_iff hK.measurableSet).2 hMInt
  have hAbs : Integrable (fun x => |f x|) volume := hf.abs
  have hmono := integral_mono_ae hAbs hMajorant hbound
  have hconst : (∫ x, K.indicator (fun _ : GKEK.Phase d => M) x ∂volume) =
      M * (volume K).toReal := by
    rw [integral_indicator hK.measurableSet, integral_const, smul_eq_mul]
    simp [Measure.real_def, mul_comm]
  calc
    |∫ x, f x ∂volume| ≤ ∫ x, |f x| ∂volume := abs_integral_le_integral_abs
    _ ≤ ∫ x, K.indicator (fun _ : GKEK.Phase d => M) x ∂volume := hmono
    _ = M * (volume K).toReal := hconst

private theorem kineticCsQSelectedForwardMeasurableBounded {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (A B : Set (GKEK.Phase d)) :
    Measurable (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) ∧
      ∀ x, GKEK.Internal.Wells.selectedForwardPotential U γ ε A B x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold GKEK.Internal.Wells.selectedForwardPotential
  rcases hc : GKEK.Internal.Wells.chosenPotentialSelectionData U γ ε A B with _ | data
  · simp
  · simp only
    obtain ⟨-, -, -, -, hcont, -, hlim, hbd, -⟩ := data.fullSpecification
    refine ⟨?_, fun x => ⟨(hbd x).2.2.1, (hbd x).2.2.2⟩⟩
    let kseq : ℕ → {k : ℝ // 0 < k} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    have hk : Tendsto kseq atTop atTop := by
      refine tendsto_atTop_atTop.2 fun b => ⟨⌈(b : ℝ)⌉₊, fun n hn => ?_⟩
      change (b : ℝ) ≤ (n : ℝ) + 1
      have hceil := Nat.le_ceil (b : ℝ)
      have hcast : ((⌈(b : ℝ)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    refine measurable_of_tendsto_metrizable (f := fun n => data.h (kseq n))
      (fun n => (hcont (kseq n) 0).2.1.measurable) ?_
    rw [tendsto_pi_nhds]
    intro x
    exact (hlim x).2.comp hk


/- A lower bound for the model capacity used in equation (cp:eq:kinetic-cs-Q). The selected
transverse mass is polynomially bounded below, while the fixed longitudinal interval gives a uniform
upper bound on its normalizer. -/
/-- A lower bound for the model capacity used in equation (cp:eq:kinetic-cs-Q). The selected
transverse mass is polynomially bounded below, while the fixed longitudinal interval gives a uniform
upper bound on its normalizer. -/
theorem kineticCsQModelCapacityLowerBound {d : ℕ} (hd : 0 < d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (r₀ rtilde a Hstar : ℝ) (hr : 0 < rtilde ∧ 4 * rtilde < r₀)
    (ha : 0 < a) (hgconv : ConvexOn ℝ Set.univ g)
    (hGconv : ConvexOn ℝ Set.univ G)
    (hgnonneg : ∀ s, 0 ≤ g s) (hGnonneg : ∀ y, 0 ≤ G y)
    (hgzero : g 0 = 0) (hGzero : G 0 = 0)
    (hgbounded : Bornology.IsBounded {s | g s < r₀})
    (hGBounded : Bornology.IsBounded {y | G y < r₀})
    (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hIY : I = {s | g s < 4 * rtilde} ∧ Y = {y | G y < rtilde})
    (sMinus sPlus : ℝ) (hEnds : I = Set.Ioo sMinus sPlus) :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      c * ε ^ (2 * d) * Real.exp (-Hstar / ε) ≤
        modelCapacity ε a Hstar (transverseProfileIntegral G Y ε)
          (profileIntegral g I ε) := by
  obtain ⟨cmass, εmass, hcmass, hεmass, hmass⟩ :=
    profileMassLowerBounds hd g G r₀ rtilde hr hgconv hGconv hgnonneg hGnonneg
      hgzero hGzero hgbounded hGBounded
  let M : ℝ := max 1 (sPlus - sMinus)
  have hM : 0 < M := by dsimp [M]; positivity
  have hIlen : 0 < sPlus - sMinus := by
    have hzero : (0 : ℝ) ∈ I := by
      rw [hIY.1]
      change g 0 < 4 * rtilde
      rw [hgzero]
      linarith
    rw [hEnds] at hzero
    exact sub_pos.mpr (hzero.1.trans hzero.2)
  have hMupper : sPlus - sMinus ≤ M := by
    dsimp [M]
    exact le_max_right _ _
  have hIfinite : volume I ≠ (⊤ : ℝ≥0∞) := by
    rw [hEnds, Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hOne : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict I) := by
    change IntegrableOn (fun _ : ℝ => (1 : ℝ)) I volume
    exact integrableOn_const hIfinite
  have hIgUpper : ∀ ε, 0 < ε → profileIntegral g I ε ≤ M := by
    intro ε hε
    have hIg : Integrable (fun s : ℝ => Real.exp (-g s / ε)) (volume.restrict I) := by
      have hgcont : Continuous g := by
        have h := hgconv.continuousOn isOpen_univ
        simpa only [continuousOn_univ] using h
      have hexp : Continuous (fun s : ℝ => Real.exp (-g s / ε)) :=
        Real.continuous_exp.comp (hgcont.neg.div_const ε)
      apply hOne.mono' hexp.aestronglyMeasurable
      filter_upwards [] with s
      have hsnonpos : -g s / ε ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · exact neg_nonpos.mpr (hgnonneg s)
        · exact le_of_lt hε
      have hsle : Real.exp (-g s / ε) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact hsnonpos
      simpa [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] using hsle
    have hmono := integral_mono_ae hIg hOne (Filter.Eventually.of_forall fun s => by
      have hsnonpos : -g s / ε ≤ 0 := by
        apply div_nonpos_of_nonpos_of_nonneg
        · exact neg_nonpos.mpr (hgnonneg s)
        · exact le_of_lt hε
      rw [Real.exp_le_one_iff]
      exact hsnonpos)
    have hconst : (∫ s, (1 : ℝ) ∂(volume.restrict I)) = sPlus - sMinus := by
      rw [hEnds, integral_const, smul_eq_mul]
      simp [hIlen.le]
    calc
      profileIntegral g I ε = ∫ s, Real.exp (-g s / ε) ∂(volume.restrict I) := rfl
      _ ≤ ∫ s, (1 : ℝ) ∂(volume.restrict I) := hmono
      _ = sPlus - sMinus := hconst
      _ ≤ M := hMupper
  have hIlower : ∀ ε, 0 < ε → ε < εmass →
      0 < profileIntegral g I ε := by
    intro ε hε hεm
    have h := hmass ε hε hεm
    have hIeq : {s | g s < 4 * rtilde} = I := by rw [hIY.1]
    have hL : cmass * ε ≤ profileIntegral g I ε := by
      simpa [profileIntegral, hIeq] using h.1
    exact lt_of_lt_of_le (mul_pos hcmass hε) hL
  have hZlower : ∀ ε, 0 < ε → ε < εmass →
      cmass * ε ^ (2 * d - 1) ≤ transverseProfileIntegral G Y ε := by
    intro ε hε hεm
    have h := hmass ε hε hεm
    have hYeq : {y | G y < rtilde} = Y := by rw [hIY.2]
    simpa [transverseProfileIntegral, hYeq] using h.2
  have hpow : ∀ ε : ℝ, ε * ε ^ (2 * d - 1) = ε ^ (2 * d) := by
    intro ε
    calc
      ε * ε ^ (2 * d - 1) = ε ^ (2 * d - 1) * ε := by ring
      _ = ε ^ ((2 * d - 1) + 1) := (pow_succ ε (2 * d - 1)).symm
      _ = ε ^ (2 * d) := by congr 1; omega
  refine ⟨a * cmass / M, εmass, ?_, hεmass, ?_⟩
  · exact div_pos (mul_pos ha hcmass) hM
  · intro ε hε hεm
    have hLpos := hIlower ε hε hεm
    have hZ := hZlower ε hε hεm
    have hModel := modelIntegrals (γ := 1) (ε := ε) (a := a) (Hstar := Hstar)
      (ZG := transverseProfileIntegral G Y ε) (Ig := profileIntegral g I ε)
      (by norm_num) hε ha (lt_of_lt_of_le (mul_pos hcmass (pow_pos hε _)) hZ) hLpos
    rw [hModel]
    have hdiv :
        ε * a * Real.exp (-Hstar / ε) *
          transverseProfileIntegral G Y ε / profileIntegral g I ε ≥
        ε * a * Real.exp (-Hstar / ε) *
          (cmass * ε ^ (2 * d - 1)) / M := by
      have hden : 0 < profileIntegral g I ε := hLpos
      have hM' : 0 < M := hM
      have hupper := hIgUpper ε hε
      have hZ' := hZ
      have hbase : cmass * ε ^ (2 * d - 1) *
          profileIntegral g I ε ≤
          transverseProfileIntegral G Y ε * M := by
        calc
          cmass * ε ^ (2 * d - 1) * profileIntegral g I ε ≤
              cmass * ε ^ (2 * d - 1) * M := by
                exact mul_le_mul_of_nonneg_left hupper (by positivity)
          _ ≤ transverseProfileIntegral G Y ε * M :=
                mul_le_mul_of_nonneg_right hZ (le_of_lt hM')
      have hA : 0 ≤ ε * a * Real.exp (-Hstar / ε) := by positivity
      have hscaled := mul_le_mul_of_nonneg_left hbase hA
      rw [ge_iff_le, div_le_div_iff₀ hM' hden]
      nlinarith [hscaled]
    have hfinalEq :
        a * cmass / M * (ε ^ (2 * d) * Real.exp (-Hstar / ε)) =
          ε * a * Real.exp (-Hstar / ε) *
            (cmass * ε ^ (2 * d - 1)) / M := by
      rw [← hpow ε]
      field_simp [ne_of_gt hM]
    calc
      a * cmass / M * ε ^ (2 * d) * Real.exp (-Hstar / ε) =
          a * cmass / M * (ε ^ (2 * d) * Real.exp (-Hstar / ε)) := by ring
      _ ≤ ε * a * Real.exp (-Hstar / ε) *
            (cmass * ε ^ (2 * d - 1)) / M := le_of_eq hfinalEq
      _ ≤ ε * a * Real.exp (-Hstar / ε) *
            transverseProfileIntegral G Y ε / profileIntegral g I ε := hdiv

-- This assembly combines the frozen adjoint identity, weak divergence regularity, and compact
-- support integration; the default heartbeat budget is exceeded by these independent steps.
-- The source target also binds `R` even though the displayed conclusion does not use it.
set_option maxHeartbeats 400000 in
-- The fixed source target's nested field and integral expansions exceed the default budget.
set_option linter.unusedVariables false in
set_option linter.style.whitespace false in
set_option linter.style.longLine false in
/-- The adjoint kinetic pairing differs from the source capacity by an exponentially smaller
remainder, proving equation (cp:eq:kinetic-cs-Q). The proof compares the lifting current to its
model field on the fixed compact high-energy support. -/
theorem kineticCsQAsymptotic {d : ℕ} (hd : Module.finrank ℝ (GKEK.Phase d)=(2*d-1)+1) (U : GKEK.Pos d → ℝ) (γ a : ℝ) (hγ : 0<γ) (qa qb : GKEK.Pos d) (hStanding : GKEK.Standing U qa qb) (lam : ℝ) (hLevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) (z n : GKEK.Phase d) (E : EuclideanSpace ℝ (Fin (2*d-1)) →ₗᵢ[ℝ] GKEK.Phase d) (P : GKEK.Chart (2*d-1) ≃L[ℝ] GKEK.Phase d) (Hstar rstar : ℝ) (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2*d-1)))) (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hstar a rstar IY) (hTerminalPlacement : Disjoint (A∪B) (closure ((fun c => z+P c) '' ((WithLp.toLp 2) '' (IY.1×ˢIY.2)))) ∧ ∀ x∈A∪B, GKEK.ham U x≤Hstar-rstar) (etaA etaB : ℝ → Measure (GKEK.Phase d)) (hSource : ∀ ε, 0<ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (etaA ε) (etaB ε)) (rtilde : ℝ) (hScale : 0<rtilde ∧ 100*rtilde<rstar) (I : Set ℝ) (Y : Set (EuclideanSpace ℝ (Fin (2*d-1)))) (phi₀ : ℝ → ℝ) (scMinus scPlus : ℝ) (N : Set (GKEK.Phase d)) (hAccess : GKEK.Internal.Diffusive.AccessGeometry U z P (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) rtilde Hstar I Y N A B phi₀ scMinus scPlus) (hIY : I={s | (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) s<4*rtilde} ∧ Y={y | (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y<rtilde}) (theta : GKEK.Internal.Diffusive.KineticProfileCutoff) (sMinus sPlus : ℝ) (hEnds : I=Set.Ioo sMinus sPlus ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sMinus=4*rtilde ∧ (GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle) sPlus=4*rtilde) (chi : EuclideanSpace ℝ (Fin (2*d-1)) → ℝ) (hchi : ContDiff ℝ ∞ chi ∧ HasCompactSupport chi ∧ tsupport chi⊆Y ∧ (∀ y, chi y∈Set.Icc (0:ℝ) 1) ∧ (∀ y, (GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y≤rtilde/2 → chi y=1) ∧ (∀ y, 3*rtilde/4≤(GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle) y → chi y=0)) : let g := GKEK.Internal.Diffusive.selectedSaddleLongitudinalProfile hSaddle; let G := GKEK.Internal.Diffusive.selectedSaddleTransverseProfile hSaddle; let R := GKEK.Internal.Diffusive.selectedSaddleRemainder hSaddle; let delta := GKEK.Internal.Diffusive.selectedSaddleDefectScale hSaddle; let profiles := fun ε => GKEK.Internal.Diffusive.kineticCsProfileTerms theta g delta I sMinus sPlus ε; let fLong := fun ε => (profiles ε).2.2; let x := fun ε => GKEK.Internal.Diffusive.kineticCsField z P I Y chi (fLong ε) n; let h := fun ε => GKEK.Internal.Wells.selectedForwardPotential U γ ε A B; let K := fun ε => GKEK.Internal.Diffusive.modelCapacity ε a Hstar (GKEK.Internal.Diffusive.transverseProfileIntegral G Y ε) (GKEK.Internal.Diffusive.profileIntegral g I ε); let c := fun ε => ENNReal.toReal (GKEK.Internal.Assembly.sourceCapacityMass A (etaA ε)); let Qval := fun ε => -ε*∫ v, h ε v*GKEK.Internal.Assembly.weakPhaseDivergence (fun v => GKEK.gibbsDensity U ε v • GKEK.Phase.mk (-(x ε v).p) ((x ε v).q+γ • (x ε v).p)) v ∂volume; ∃ C N₂ : ℝ, 0<C ∧ 0≤N₂ ∧ (∀ᶠ ε in 𝓝[>] (0:ℝ), |Qval ε-c ε|≤C*ε^(-N₂)*Real.exp (-(Hstar+rtilde/4)/ε)) ∧ Tendsto (fun ε => |Qval ε-c ε|/K ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  classical
  intro g G _R delta profiles fLong x h K c Qval
  let r₀ := selectedSaddleProfileRadius hSaddle
  have hprof : 0 < r₀ ∧ ConvexOn ℝ Set.univ g ∧ ConvexOn ℝ Set.univ G ∧
      (∀ s, 0 ≤ g s) := by
    simpa [r₀, g, G] using selectedSaddleProfileAssumptions hSaddle
  obtain ⟨hr₀, hgconv, hGconv, hgnn⟩ := hprof
  have htail4 : (∀ y, 0 ≤ G y) ∧ g 0 = 0 ∧ G 0 = 0 ∧
      Bornology.IsBounded {s | g s < r₀} := by
    simpa [r₀, g, G] using selectedSaddleProfileTail4 hSaddle
  obtain ⟨hGnn, hgzero, hGzero, hgbounded⟩ := htail4
  obtain ⟨hGBoundedRaw, -, -, -⟩ := selectedSaddleProfileTail8 hSaddle
  have hGBounded : Bornology.IsBounded {y | G y < r₀} := by
    simpa only [r₀, G, selectedSaddleProfileRadius, selectedSaddleTransverseProfile] using
      hGBoundedRaw
  have h4rstar : 4 * rstar < r₀ := by
    simpa only [r₀, selectedSaddleProfileRadius] using
      (selectedSaddleProfileTail16 hSaddle).1
  have h4r : 4 * rtilde < r₀ := by nlinarith [hScale.1, hScale.2, h4rstar]
  rcases hSaddle.chart with ⟨hn, hnp, hE, ha, hP⟩
  have hposDim : 0 < Module.finrank ℝ (GKEK.Pos d) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨n.p, hnp⟩
  have hdpos : 0 < d := by
    simpa only [GKEK.Pos, finrank_euclideanSpace_fin] using hposDim
  have haPos : 0 < a := by
    rw [ha]
    exact mul_pos hγ (pow_pos (norm_pos_iff.mpr hnp) 2)
  obtain ⟨cModel, εModel, hcModel, hεModel, hModel⟩ :=
    kineticCsQModelCapacityLowerBound hdpos g G r₀ rtilde a Hstar
      ⟨hScale.1, h4r⟩ haPos hgconv hGconv hgnn hGnn hgzero hGzero hgbounded hGBounded
      I Y hIY sMinus sPlus hEnds.1
  have hdeltaPos : ∀ ε, 0 < ε → 0 < delta ε := by
    intro ε hε
    simpa [delta] using (selectedSaddleDefectScale_spec hSaddle).1 ε hε
  have hdeltaTend : Tendsto delta (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [delta] using (selectedSaddleDefectScale_spec hSaddle).2.2.1
  have hdeltaSmallEvent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), delta ε < rtilde :=
    hdeltaTend.eventually (gt_mem_nhds hScale.1)
  obtain ⟨εDelta, hεDelta, hDeltaSmall⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 hdeltaSmallEvent
  obtain ⟨εPair, hεPair, hPairing⟩ :=
    kineticCsPairingDefinitions hd U γ a hγ qa qb hStanding lam hLevel A B hA hB hAB
      z n E P Hstar rstar IY hSaddle hTerminalPlacement etaA etaB hSource rtilde hScale
      I Y phi₀ scMinus scPlus N hAccess hIY theta sMinus sPlus hEnds chi hchi
  obtain ⟨K₀, CRem, NRem, εRem, hKcompact, hCRem, hNRem, hεRem,
      zeta, hZcompact, hZsmooth, hZrange, hZA, hZB, hZboundary, hZchart,
      hZhigh, hRemainder⟩ :=
    kineticCsRemainderSupport hd U γ hγ qa qb lam hLevel A B hA hB hAB z n E P Hstar a
      rstar IY hStanding hSaddle rtilde hScale I Y hIY hTerminalPlacement
      phi₀ scMinus scPlus N hAccess theta sMinus sPlus hEnds chi hchi
  have hhamLip : LocallyLipschitz (GKEK.ham U) :=
    kineticCsQHamLocallyLipschitz U hStanding.lip
  obtain ⟨Bham, hBham, hBhamBound⟩ :=
    kineticCsQLocallyLipschitzFDerivBound (GKEK.ham U) hhamLip hKcompact
  let Tγ : GKEK.Phase d →L[ℝ] GKEK.Phase d :=
    kineticCsQAdjointLinear (d := d) γ
  let CPoint : ℝ := (CRem + 1) * (‖Tγ‖ + 1) *
    (Bham + (Module.finrank ℝ (GKEK.Phase d) : ℝ) + 1)
  have hCPoint : 0 < CPoint := by dsimp [CPoint]; positivity
  let CFinal : ℝ := CPoint * (volume K₀).toReal + 1
  have hCFinal : 0 < CFinal := by dsimp [CFinal]; positivity
  have hεDeltaPos : 0 < εDelta := hεDelta
  let ε₀ := min (εRem / 2) (min εPair (min εDelta (min εModel (1 / 2))))
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hErrorBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Qval ε - c ε| ≤ CFinal * ε ^ (-NRem) *
        Real.exp (-(Hstar + rtilde / 4) / ε) := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hεnear
    have hε : 0 < ε := hεnear.1
    have hεsmall : ε < ε₀ := hεnear.2
    have hεRem' : ε ≤ εRem := by
      have h := lt_of_lt_of_le hεsmall (min_le_left _ _)
      linarith [hεRem]
    have hsmallTail : ε < min εPair (min εDelta (min εModel (1 / 2))) :=
      lt_of_lt_of_le hεsmall (min_le_right _ _)
    have hεPair' : ε < εPair :=
      lt_of_lt_of_le hsmallTail (min_le_left _ _)
    have hsmallDelta : ε < min εDelta (min εModel (1 / 2)) :=
      lt_of_lt_of_le hsmallTail (min_le_right _ _)
    have hεDelta' : ε < εDelta :=
      lt_of_lt_of_le hsmallDelta (min_le_left _ _)
    have hδsmall : delta ε < rtilde := hDeltaSmall ⟨hε, hεDelta'⟩
    have hsmallModel : ε < min εModel (1 / 2) :=
      lt_of_lt_of_le hsmallDelta (min_le_right _ _)
    have hεModel' : ε < εModel :=
      lt_of_lt_of_le hsmallModel (min_le_left _ _)
    have hsmallHalf : ε < 1 / 2 :=
      lt_of_lt_of_le hsmallModel (min_le_right _ _)
    have hεone : ε ≤ 1 := by linarith
    let fLongε := (profiles ε).2.2
    let u := kineticCsLifting z P I Y chi fLongε phi₀ zeta
    let X := kineticCsField z P I Y chi fLongε n
    let w : GKEK.Phase d → GKEK.Phase d := fun v => gradient u v - X v
    rcases hRemainder ε hε hεRem' with
      ⟨huCompact, huSmooth, huRange, huLip, huBoundary, hSupport,
        ⟨Wglue, hWglue, hNfront, hGlueEq, D, hD, hPoly⟩⟩
    obtain ⟨Culip, huLip⟩ := huLip
    have hGradLip : LocallyLipschitz (gradient u) := by
      have hfdLipOn : LocallyLipschitzOn Set.univ (fderiv ℝ u) :=
        LipschitzOnWith.locallyLipschitzOn huLip
      have hfdLip : LocallyLipschitz (fderiv ℝ u) :=
        locallyLipschitzOn_univ.mp hfdLipOn
      have hcomp : LocallyLipschitz
          ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ u) :=
        (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.lipschitzWith.locallyLipschitz.comp
          hfdLip
      simpa [TauCeti.gradient_eq_toDual_symm_comp_fderiv] using hcomp
    have hzeroI : (0 : ℝ) ∈ I := by
      rw [hIY.1]
      change g 0 < 4 * rtilde
      rw [hgzero]
      linarith [hScale.1]
    rw [hEnds.1] at hzeroI
    have hlt : sMinus < sPlus := hzeroI.1.trans hzeroI.2
    have hXlip : LocallyLipschitz X := by
      dsimp [X, fLongε]
      exact kineticCsQFieldLocallyLipschitz z n P I Y chi theta g delta ε
        sMinus sPlus rtilde hgconv.locallyLipschitz hgnn hEnds.1 hlt hEnds.2.1 hEnds.2.2
        (hdeltaPos ε hε) hδsmall ⟨hchi.1, hchi.2.2.1⟩
    have hwLip : LocallyLipschitz w := by
      change LocallyLipschitz (fun v => gradient u v - X v)
      exact hGradLip.sub hXlip
    have hPoint := kineticCsQWeightedErrorPointwiseBound U hStanding.lip γ ε hε hεone
      Hstar rtilde K₀ Bham hBham hBhamBound w hwLip D hD hSupport
      CRem NRem hCRem hPoly
    change 0 < CPoint ∧ ∀ᵐ v ∂volume,
      |ε * GKEK.Internal.Assembly.weakPhaseDivergence
        (fun v => GKEK.gibbsDensity U ε v • Tγ (w v)) v| ≤
        CPoint * ε ^ (-NRem) * Real.exp (-(Hstar + rtilde / 4) / ε) at hPoint
    have hpoint := hPoint.2
    let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
    let Jx : GKEK.Phase d → GKEK.Phase d := fun v => ρ v • Tγ (X v)
    let Jw : GKEK.Phase d → GKEK.Phase d := fun v => ρ v • Tγ (w v)
    let Ju : GKEK.Phase d → GKEK.Phase d := fun v => ρ v • Tγ (gradient u v)
    let divX := GKEK.Internal.Assembly.weakPhaseDivergence Jx
    let divW := GKEK.Internal.Assembly.weakPhaseDivergence Jw
    let divU := GKEK.Internal.Assembly.weakPhaseDivergence Ju
    have hρLip : LocallyLipschitz ρ := by
      have hExp : LocallyLipschitz (fun t : ℝ => Real.exp (-t / ε)) :=
        ContDiff.locallyLipschitz (𝕂 := ℝ) (Real.contDiff_exp.comp
          (contDiff_id.neg.div_const ε))
      have hEq : ρ = fun v => Real.exp (-GKEK.ham U v / ε) := by
        funext v
        rfl
      rw [hEq]
      exact hExp.comp hhamLip
    have hTXlip : LocallyLipschitz (fun v => Tγ (X v)) :=
      Tγ.lipschitzWith.locallyLipschitz.comp hXlip
    have hTWlip : LocallyLipschitz (fun v => Tγ (w v)) :=
      Tγ.lipschitzWith.locallyLipschitz.comp hwLip
    have hJxLip : LocallyLipschitz Jx :=
      kineticCsQLocallyLipschitzSmul hρLip hTXlip
    have hJwLip : LocallyLipschitz Jw :=
      kineticCsQLocallyLipschitzSmul hρLip hTWlip
    have hJwSupport : Function.support Jw ⊆ K₀ := by
      intro v hv
      by_contra hvK
      have hwzero : w v = 0 := by
        by_contra hne
        have hvts : v ∈ tsupport w := subset_tsupport w (Function.mem_support.mpr hne)
        exact hvK (hSupport hvts).1
      apply hv
      simp [Jw, hwzero]
    have hJwCompact : HasCompactSupport Jw :=
      HasCompactSupport.of_support_subset_isCompact hKcompact hJwSupport
    obtain ⟨hWeakW, hIntDivW⟩ :=
      GKEK.Internal.Assembly.hasWeakPhaseDivergence_of_locallyLipschitz Jw hJwLip hJwCompact
    have hJsum : Ju = fun v => Jx v + Jw v := by
      funext v
      dsimp [Ju, Jx, Jw, w]
      simp only [map_sub, smul_sub]
      abel
    have hDivSum : divU =ᵐ[volume] fun v => divX v + divW v := by
      change GKEK.Internal.Assembly.weakPhaseDivergence Ju =ᵐ[volume]
        fun v => GKEK.Internal.Assembly.weakPhaseDivergence Jx v +
          GKEK.Internal.Assembly.weakPhaseDivergence Jw v
      rw [hJsum]
      exact kineticCsQWeakPhaseDivergenceAdd Jx Jw hJxLip hJwLip
    obtain ⟨hHmeas, hHrange⟩ :=
      kineticCsQSelectedForwardMeasurableBounded U γ ε A B
    have hHbound : ∀ᵐ v ∂volume, ‖h ε v‖ ≤ 1 := by
      filter_upwards [] with v
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(hHrange v).1, (hHrange v).2]
    have hIntWeightedW : Integrable (fun v => h ε v * divW v) volume := by
      have h := hIntDivW.bdd_mul (by simpa [h] using hHmeas.aestronglyMeasurable)
        (by simpa [h] using hHbound)
      simpa [mul_comm] using h
    let fErr : GKEK.Phase d → ℝ := fun v => ε * (h ε v * divW v)
    have hIntErr : Integrable fErr volume := by
      simpa [fErr] using hIntWeightedW.const_mul ε
    have hdivWSupportFn : Function.support divW ⊆ tsupport Jw := by
      intro v hv
      by_contra hvJ
      apply hv
      have hfd : fderiv ℝ Jw v = 0 := fderiv_of_notMem_tsupport ℝ hvJ
      simp [divW, GKEK.Internal.Assembly.weakPhaseDivergence, hfd]
    have hJwTsupport : tsupport Jw ⊆ K₀ :=
      closure_minimal hJwSupport hKcompact.isClosed
    have hdivWsupport : tsupport divW ⊆ K₀ :=
      (closure_minimal hdivWSupportFn (isClosed_tsupport Jw)).trans hJwTsupport
    have hErrPoint : ∀ᵐ v ∂volume,
        |fErr v| ≤ K₀.indicator (fun _ => CPoint * ε ^ (-NRem) *
          Real.exp (-(Hstar + rtilde / 4) / ε)) v := by
      filter_upwards [hpoint, hHbound] with v hv hhv
      by_cases hvK : v ∈ K₀
      · rw [Set.indicator_of_mem hvK]
        have hhabs : |h ε v| ≤ 1 := by simpa [Real.norm_eq_abs] using hhv
        calc
          |fErr v| = |h ε v| * |ε * divW v| := by
            dsimp [fErr]
            simp only [abs_mul, abs_of_pos hε]
            ring
          _ ≤ 1 * (CPoint * ε ^ (-NRem) *
              Real.exp (-(Hstar + rtilde / 4) / ε)) :=
            mul_le_mul hhabs hv (abs_nonneg _) (by positivity)
          _ = CPoint * ε ^ (-NRem) *
              Real.exp (-(Hstar + rtilde / 4) / ε) := by ring
      · have hdiv0 : divW v = 0 := by
          by_contra hne
          have hvdiv : v ∈ Function.support divW := Function.mem_support.mpr hne
          exact hvK (hdivWsupport (subset_tsupport _ hvdiv))
        simp [fErr, Set.indicator_of_notMem hvK, hdiv0]
    let MErr : ℝ := CPoint * ε ^ (-NRem) * Real.exp (-(Hstar + rtilde / 4) / ε)
    have hMErr : 0 ≤ MErr := by dsimp [MErr]; positivity
    have hErrIntegral := kineticCsQCompactIntegralBound K₀ hKcompact fErr hIntErr
      MErr hMErr hErrPoint
    obtain ⟨pPair, qPair, hPpair, hQpair, hWeakX, hIntDivX, hIntWeightedX,
      hWeakAdj, hIntAdj, hIntWeightedAdj⟩ := hPairing ε hε hεPair'
    have hIntX : Integrable (fun v => h ε v * divX v) volume := by
      simpa [h, x, fLong, profiles, divX, Jx, ρ, Tγ,
        kineticCsQAdjointLinear_apply] using hIntWeightedAdj
    have hQpairX : qPair = -ε * ∫ v, h ε v * divX v ∂volume := by
      simpa [h, x, fLong, profiles, divX, Jx, ρ, Tγ,
        kineticCsQAdjointLinear_apply] using hQpair
    have hQvalPair : Qval ε = qPair := by
      rw [hQpairX]
      congr 2
    have hCap := kineticCsQCapacityAdjointPairingAsDivergence U hStanding.lip γ ε hγ hε
      qa qb hStanding lam hLevel A B hA hB hAB (etaA ε) (etaB ε) (hSource ε hε)
      u huCompact huSmooth ⟨Culip, huLip⟩ huBoundary
    have hCapU : c ε = -ε * ∫ v, h ε v * divU v ∂volume := by
      simpa [c, h, divU, Ju, ρ, Tγ, kineticCsQAdjointLinear_apply] using hCap
    have hProdDiv : (fun v => h ε v * divU v) =ᵐ[volume]
        fun v => h ε v * divX v + h ε v * divW v := by
      filter_upwards [hDivSum] with v hv
      rw [hv, mul_add]
    have hIntSum : Integrable (fun v => h ε v * divX v + h ε v * divW v) volume :=
      hIntX.add hIntWeightedW
    have hIntU : Integrable (fun v => h ε v * divU v) volume :=
      hIntSum.congr hProdDiv.symm
    have hIntegralDiv :
        (∫ v, h ε v * divU v ∂volume) =
          (∫ v, h ε v * divX v ∂volume) + (∫ v, h ε v * divW v ∂volume) := by
      calc
        _ = ∫ v, h ε v * divX v + h ε v * divW v ∂volume := integral_congr_ae hProdDiv
        _ = _ := integral_add hIntX hIntWeightedW
    have hDiff : Qval ε - c ε = ε * ∫ v, h ε v * divW v ∂volume := by
      rw [hQvalPair, hQpairX, hCapU, hIntegralDiv]
      ring
    have hErrIntegralEq : (∫ v, fErr v ∂volume) =
        ε * ∫ v, h ε v * divW v ∂volume := by
      simp [fErr, integral_const_mul]
    have hPowerNonneg : 0 ≤ ε ^ (-NRem) := by positivity
    have hExpNonneg : 0 ≤ Real.exp (-(Hstar + rtilde / 4) / ε) :=
      (Real.exp_pos _).le
    have hMErrEq : MErr = CPoint * ε ^ (-NRem) *
        Real.exp (-(Hstar + rtilde / 4) / ε) := rfl
    have hBoundFinal : |Qval ε - c ε| ≤ CFinal * ε ^ (-NRem) *
        Real.exp (-(Hstar + rtilde / 4) / ε) := by
      rw [hDiff, ← hErrIntegralEq]
      calc
        |∫ v, fErr v ∂volume| ≤ MErr * (volume K₀).toReal := hErrIntegral
        _ ≤ CFinal * ε ^ (-NRem) * Real.exp (-(Hstar + rtilde / 4) / ε) := by
          rw [hMErrEq]
          dsimp [CFinal]
          have hfactor : 0 ≤ ε ^ (-NRem) * Real.exp (-(Hstar + rtilde / 4) / ε) :=
            mul_nonneg hPowerNonneg hExpNonneg
          nlinarith [mul_nonneg hfactor (show 0 ≤ 1 by norm_num)]
    exact hBoundFinal
  have hRatioBound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |Qval ε - c ε| / K ε ≤
        (CFinal / cModel) *
          (ε ^ (-(NRem + 2 * d)) * Real.exp (-(rtilde / 4) / ε)) := by
    filter_upwards [hErrorBound, Ioo_mem_nhdsGT hε₀] with ε hErr hnear
    have hε : 0 < ε := hnear.1
    have hεsmall : ε < ε₀ := hnear.2
    have hsmallTail : ε < min εPair (min εDelta (min εModel (1 / 2))) :=
      lt_of_lt_of_le hεsmall (min_le_right _ _)
    have hsmallDelta : ε < min εDelta (min εModel (1 / 2)) :=
      lt_of_lt_of_le hsmallTail (min_le_right _ _)
    have hεModel : ε < εModel := by
      have h := lt_of_lt_of_le hsmallDelta (min_le_right _ _)
      exact lt_of_lt_of_le h (min_le_left _ _)
    have hLow := hModel ε hε hεModel
    have hLowPos : 0 < cModel * ε ^ (2 * d) * Real.exp (-Hstar / ε) := by
      positivity
    have hKPos : 0 < K ε := lt_of_lt_of_le hLowPos hLow
    have hErrPos : 0 ≤ CFinal * ε ^ (-NRem) *
        Real.exp (-(Hstar + rtilde / 4) / ε) := by positivity
    have hdiv₁ := div_le_div_of_nonneg_right hErr (le_of_lt hKPos)
    have hdiv₂ := div_le_div_of_nonneg_left hErrPos hLowPos hLow
    have hpowRatio : ε ^ (-NRem) / ε ^ (2 * d) =
        ε ^ (-(NRem + 2 * d)) := by
      rw [← Real.rpow_natCast ε (2 * d), div_eq_mul_inv,
        ← Real.rpow_neg (le_of_lt hε), ← Real.rpow_add hε]
      congr 1
      push_cast
      ring
    have hexpSplit : Real.exp (-(Hstar + rtilde / 4) / ε) =
        Real.exp (-Hstar / ε) * Real.exp (-(rtilde / 4) / ε) := by
      rw [← Real.exp_add]
      congr 1
      field_simp [ne_of_gt hε]
      ring
    have hexpRatio : Real.exp (-(Hstar + rtilde / 4) / ε) /
        Real.exp (-Hstar / ε) = Real.exp (-(rtilde / 4) / ε) := by
      rw [hexpSplit]
      exact mul_div_cancel_left₀ _ (ne_of_gt (Real.exp_pos (-Hstar / ε)))
    have hratioEq :
        (CFinal * ε ^ (-NRem) * Real.exp (-(Hstar + rtilde / 4) / ε)) /
          (cModel * ε ^ (2 * d) * Real.exp (-Hstar / ε)) =
        (CFinal / cModel) *
          (ε ^ (-(NRem + 2 * d)) * Real.exp (-(rtilde / 4) / ε)) := by
      calc
        _ = (CFinal / cModel) *
            (ε ^ (-NRem) / ε ^ (2 * d)) *
            (Real.exp (-(Hstar + rtilde / 4) / ε) / Real.exp (-Hstar / ε)) := by
              field_simp [ne_of_gt hcModel, ne_of_gt (pow_pos hε (2 * d)),
                ne_of_gt (Real.exp_pos (-Hstar / ε))]
        _ = _ := by rw [hpowRatio, hexpRatio]; ring
    calc
      |Qval ε - c ε| / K ε ≤
          (CFinal * ε ^ (-NRem) * Real.exp (-(Hstar + rtilde / 4) / ε)) / K ε :=
            hdiv₁
      _ ≤ (CFinal * ε ^ (-NRem) * Real.exp (-(Hstar + rtilde / 4) / ε)) /
          (cModel * ε ^ (2 * d) * Real.exp (-Hstar / ε)) := hdiv₂
      _ = (CFinal / cModel) *
          (ε ^ (-(NRem + 2 * d)) * Real.exp (-(rtilde / 4) / ε)) := hratioEq
  have hRatioNonneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ |Qval ε - c ε| / K ε := by
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hnear
    have hε : 0 < ε := hnear.1
    have hsmallTail : ε < min εPair (min εDelta (min εModel (1 / 2))) :=
      lt_of_lt_of_le hnear.2 (min_le_right _ _)
    have hsmallDelta : ε < min εDelta (min εModel (1 / 2)) :=
      lt_of_lt_of_le hsmallTail (min_le_right _ _)
    have hεModel : ε < εModel :=
      lt_of_lt_of_le (lt_of_lt_of_le hsmallDelta (min_le_right _ _)) (min_le_left _ _)
    have hKPos : 0 < K ε := by
      have hLow := hModel ε hε hεModel
      have hLowPos : 0 < cModel * ε ^ (2 * d) * Real.exp (-Hstar / ε) := by positivity
      exact lt_of_lt_of_le hLowPos hLow
    exact div_nonneg (abs_nonneg _) hKPos.le
  have hExpPoly := kineticCsQExponentialPolynomialTendsto
    (NRem + 2 * d) (rtilde / 4) (div_pos hScale.1 (by norm_num))
  have hRatioUpperTendsto : Tendsto
      (fun ε : ℝ => (CFinal / cModel) *
        (ε ^ (-(NRem + 2 * d)) * Real.exp (-(rtilde / 4) / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ => CFinal / cModel)
        (𝓝[>] (0 : ℝ)) (𝓝 (CFinal / cModel)) := tendsto_const_nhds
    simpa using hconst.mul hExpPoly
  have hRatio : Tendsto (fun ε => |Qval ε - c ε| / K ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    squeeze_zero' hRatioNonneg hRatioBound hRatioUpperTendsto
  exact ⟨CFinal, NRem, hCFinal, hNRem, hErrorBound, hRatio⟩


end GKEK.Internal.Diffusive

end
