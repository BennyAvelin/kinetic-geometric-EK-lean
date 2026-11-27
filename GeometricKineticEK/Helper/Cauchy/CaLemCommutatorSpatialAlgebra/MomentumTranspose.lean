/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv

/-!
# Momentum-gradient transpose for phase mollification
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Convolution
open scoped Pointwise

namespace GKEK.Internal.Cauchy

private theorem phaseMollify_isPhaseTest {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    GKEK.IsPhaseTest (phaseMollify φ δ a) := by
  have hρ := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hconv : phaseMollify φ δ a =
      a ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
    funext x
    rfl
  have hcont : ContDiff ℝ ∞ (phaseMollify φ δ a) := by
    rw [hconv]
    exact hρ.1.2.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
      ha.1.continuous.locallyIntegrable hρ.1.1
  have hsupport : Function.support (phaseMollify φ δ a) ⊆
      tsupport a + tsupport (phaseMollifier φ δ) := by
    rw [hconv]
    exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (add_subset_add (subset_tsupport a) (subset_tsupport (phaseMollifier φ δ)))
  have hScompact : IsCompact (tsupport a + tsupport (phaseMollifier φ δ)) :=
    ha.2.isCompact.add hρ.1.2.isCompact
  have hcompact : HasCompactSupport (phaseMollify φ δ a) := by
    change IsCompact (tsupport (phaseMollify φ δ a))
    exact hScompact.of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal hsupport hScompact.isClosed)
  exact ⟨hcont, hcompact⟩

private theorem phaseMollifier_even {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    phaseMollifier φ δ (-x) = phaseMollifier φ δ x := by
  simp [phaseMollifier, hφ.2.2.1]

private theorem gradient_neg_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    gradient (fun y => f (-y)) x = -gradient f (-x) := by
  have hfun : (fun y : E => f (-y)) = fun y => f ((-1 : ℝ) • y) := by
    funext y
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem gradient_neg_of_even {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ)
    (heven : ∀ x, f (-x) = f x) (x : E) : gradient f (-x) = -gradient f x := by
  have hfun : (fun y : E => f (-y)) = f := funext heven
  have h := gradient_neg_comp f x
  rw [hfun] at h
  simpa using (congrArg Neg.neg h).symm

-- The pinned general convolution differentiation theorem does substantial finite-dimensional
-- instance search on `Phase d`; supply its norm-controlled scalar action explicitly.
set_option linter.style.haveILetI false in
private theorem phaseMollify_fderiv_integral {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) (x v : Phase d) :
    fderiv ℝ (phaseMollify φ δ f) x v =
      ∫ y, f y * fderiv ℝ (phaseMollifier φ δ) (x-y) v ∂volume := by
  haveI instCauchyMomentumTransposePhaseBoundedSMul : IsBoundedSMul ℝ (Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCauchyMomentumTransposePhaseContinuousSMul : ContinuousSMul ℝ (Phase d) :=
    IsBoundedSMul.continuousSMul
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hρ := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernel : HasCompactSupport (phaseMollifier φ δ) := hρ.1.2
  have hkernelCD : ContDiff ℝ 1 (phaseMollifier φ δ) :=
    hρ.1.1.of_le (by norm_num)
  have hderiv := hkernel.hasFDerivAt_convolution_right L hf.locallyIntegrable
    hkernelCD x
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
  rw [convolution_precompR_apply L hf.locallyIntegrable (hkernel.fderiv ℝ)
    (hρ.1.1.continuous_fderiv (by norm_num)) x v]
  rfl

private theorem integral_fderiv_mul_mollifier_eq_fderiv_phaseMollify {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) (y v : Phase d) :
    ∫ x, fderiv ℝ a x v * phaseMollifier φ δ (x-y) ∂volume =
      fderiv ℝ (phaseMollify φ δ a) y v := by
  let ρ := phaseMollifier φ δ
  let k : Phase d → ℝ := fun x => ρ (x-y)
  have hρ := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hρcompact : HasCompactSupport ρ := hρ.1.2
  have hkcompact : HasCompactSupport k := by
    let S := (fun x : Phase d => x+y) '' tsupport ρ
    have hS : IsCompact S := hρcompact.isCompact.image
      (continuous_id.add continuous_const)
    have hsub : tsupport k ⊆ S := by
      change closure (Function.support k) ⊆ S
      apply closure_minimal _ hS.isClosed
      intro x hx
      exact ⟨x-y, subset_tsupport ρ (Function.mem_support.mp hx), by simp⟩
    change IsCompact (tsupport k)
    exact hS.of_isClosed_subset (isClosed_tsupport k) hsub
  have hρsmooth : ContDiff ℝ ∞ ρ := hρ.1.1
  have hk : ContDiff ℝ ∞ k := hρsmooth.comp (by fun_prop)
  let sa := hkcompact.toSchwartzMap hk
  let sb := ha.2.toSchwartzMap ha.1
  have hsa_eq : (sa : Phase d → ℝ) = k := by funext x; rfl
  have hsb_eq : (sb : Phase d → ℝ) = a := by funext x; rfl
  have hparts := SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left
    (μ := volume) sa sb v
  have hsaDeriv : LineDeriv.lineDerivOp v sa = fun x => fderiv ℝ k x v := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hsa_eq]
  have hsbDeriv : LineDeriv.lineDerivOp v sb = fun x => fderiv ℝ a x v := by
    funext x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hsb_eq]
  rw [hsa_eq, hsb_eq, hsaDeriv, hsbDeriv] at hparts
  have hkderiv (x : Phase d) : fderiv ℝ k x v = fderiv ℝ ρ (x-y) v := by
    dsimp [k]
    exact congrArg (fun L : Phase d →L[ℝ] ℝ => L v) (fderiv_comp_sub (f := ρ) y)
  simp_rw [hkderiv] at hparts
  have hodd (z : Phase d) : fderiv ℝ ρ (-z) v = -fderiv ℝ ρ z v := by
    rw [← inner_gradient_left, ← inner_gradient_left,
      gradient_neg_of_even ρ (hρ.2.2) z]
    simp
  have hderiv := phaseMollify_fderiv_integral φ hφ δ a
    (ha.1.continuous.integrable_of_hasCompactSupport ha.2) y v
  have hkernel (x : Phase d) : fderiv ℝ ρ (y-x) v = -fderiv ℝ ρ (x-y) v := by
    rw [show y-x = -(x-y) by abel, hodd]
  rw [hderiv]
  calc
    (∫ x, fderiv ℝ a x v * ρ (x-y) ∂volume) =
        ∫ x, k x * fderiv ℝ a x v ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by simp [k, mul_comm]
    _ = -∫ x, fderiv ℝ ρ (x-y) v * a x ∂volume := hparts
    _ = ∫ x, a x * fderiv ℝ ρ (y-x) v ∂volume := by
          rw [← integral_neg]
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => by
            change -(fderiv ℝ ρ (x-y) v * a x) = a x * fderiv ℝ ρ (y-x) v
            rw [hkernel x]
            ring

private theorem phaseGradP_eq_momentumProjection {d : ℕ} (a : Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (x : Phase d) :
    GKEK.gradP (fun z => a z.2) (0,x) = Phase.p (gradient a x) := by
  ext i
  have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    a (ha.1.of_le (by norm_num)) x 0 (EuclideanSpace.single i 1)
  have hfd : fderiv ℝ a x (Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => a z.2) (0,x)) := by
    simpa using h
  calc
    (GKEK.gradP (fun z => a z.2) (0,x)) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => a z.2) (0,x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ a x (Phase.mk 0 (EuclideanSpace.single i 1)) := hfd.symm
    _ = inner ℝ (Phase.mk 0 (EuclideanSpace.single i 1)) (gradient a x) := by
          rw [real_inner_comm]
          exact inner_gradient_left.symm
    _ = inner ℝ (EuclideanSpace.single i 1) (Phase.p (gradient a x)) := by
          change inner ℝ (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
            (gradient a x) = _
          rw [WithLp.prod_inner_apply]
          simp [Phase.p]
    _ = (Phase.p (gradient a x)) i := by
          rw [EuclideanSpace.inner_single_left]
          simp

private theorem phaseGradP_continuous_and_compactSupport {d : ℕ}
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    Continuous (fun x => GKEK.gradP (fun z => a z.2) (0,x)) ∧
      HasCompactSupport (fun x => GKEK.gradP (fun z => a z.2) (0,x)) := by
  let g : Phase d → Pos d := fun x => GKEK.gradP (fun z => a z.2) (0,x)
  have hgrad : Continuous (gradient a) := by
    change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ a)
    exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
      (ha.1.continuous_fderiv (by simp))
  have hp : Continuous (fun z : Phase d => Phase.p z) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change Continuous (fun z => (e z).2)
    exact continuous_snd.comp (e.continuous.comp continuous_id)
  have hg : Continuous g := by
    have heq : g = fun x => Phase.p (gradient a x) := by
      funext x
      exact phaseGradP_eq_momentumProjection a ha x
    rw [heq]
    exact hp.comp hgrad
  have hgsupport : tsupport g ⊆ tsupport a := by
    change closure (Function.support g) ⊆ tsupport a
    apply closure_minimal _ (isClosed_tsupport a)
    intro x hx
    by_contra hxa
    have hderiv : fderiv ℝ a x = 0 := fderiv_of_notMem_tsupport ℝ hxa
    have hgradient : gradient a x = 0 := by simp [gradient, hderiv]
    have hgzero : g x = 0 := by
      change GKEK.gradP (fun z => a z.2) (0,x) = 0
      rw [phaseGradP_eq_momentumProjection a ha x, hgradient]
      simp [Phase.p]
    exact (Function.mem_support.mp hx) hgzero
  have hcompact : HasCompactSupport g := by
    change IsCompact (tsupport g)
    exact ha.2.isCompact.of_isClosed_subset (isClosed_tsupport g) hgsupport
  exact ⟨hg, hcompact⟩

private theorem phaseMollify_gradP_transpose {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) (y : Phase d) :
    ∫ x, phaseMollifier φ δ (x-y) •
      GKEK.gradP (fun z => a z.2) (0,x) ∂volume =
    GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y) := by
  let g : Phase d → Pos d := fun x => GKEK.gradP (fun z => a z.2) (0,x)
  have hρ := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hρcont : Continuous (phaseMollifier φ δ) := hρ.1.1.continuous
  have htrans : ∀ v : Pos d,
      ∫ x, phaseMollifier φ δ (x-y) * inner ℝ v (g x) ∂volume =
        inner ℝ v (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) := by
    intro v
    calc
      ∫ x, phaseMollifier φ δ (x-y) * inner ℝ v (g x) ∂volume =
          ∫ x, fderiv ℝ a x (Phase.mk 0 v) * phaseMollifier φ δ (x-y) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun x => by
              have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
                a (ha.1.of_le (by norm_num)) x 0 v
              have h0 : inner ℝ v (g x) = fderiv ℝ a x (Phase.mk 0 v) := by
                simpa [g] using h.symm
              change phaseMollifier φ δ (x-y) * inner ℝ v (g x) =
                fderiv ℝ a x (Phase.mk 0 v) * phaseMollifier φ δ (x-y)
              rw [h0]
              ring
      _ = fderiv ℝ (phaseMollify φ δ a) y (Phase.mk 0 v) :=
        integral_fderiv_mul_mollifier_eq_fderiv_phaseMollify φ hφ δ a ha y (Phase.mk 0 v)
      _ = inner ℝ v (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) := by
        have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
          (phaseMollify φ δ a)
          ((phaseMollify_isPhaseTest φ hφ δ a ha).1.of_le (by norm_num)) y 0 v
        simpa using h
  have hvec (y : Phase d) : Integrable
      (fun x => phaseMollifier φ δ (x-y) • g x) volume := by
    have hcont : Continuous (fun x => phaseMollifier φ δ (x-y) • g x) :=
      (hρcont.comp (continuous_id.sub continuous_const)).smul
        (phaseGradP_continuous_and_compactSupport a ha).1
    have hsupport : tsupport (fun x => phaseMollifier φ δ (x-y) • g x) ⊆ tsupport g := by
      change closure (Function.support (fun x => phaseMollifier φ δ (x-y) • g x)) ⊆ tsupport g
      apply closure_minimal _ (isClosed_tsupport g)
      intro x hx
      by_contra hnot
      have hgzero : g x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
      exact (Function.mem_support.mp hx) (by simp [hgzero])
    have hcompact : HasCompactSupport (fun x => phaseMollifier φ δ (x-y) • g x) := by
      change IsCompact (tsupport (fun x => phaseMollifier φ δ (x-y) • g x))
      exact (phaseGradP_continuous_and_compactSupport a ha).2.isCompact.of_isClosed_subset
        (isClosed_tsupport _) hsupport
    exact hcont.integrable_of_hasCompactSupport hcompact
  ext i
  have h := htrans (EuclideanSpace.single i 1)
  calc
    (∫ x, phaseMollifier φ δ (x-y) • g x ∂volume) i =
        inner ℝ (EuclideanSpace.single i 1)
          (∫ x, phaseMollifier φ δ (x-y) • g x ∂volume) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = ∫ x, phaseMollifier φ δ (x-y) * inner ℝ (EuclideanSpace.single i 1) (g x)
          ∂volume := by
            symm
            calc
              ∫ x, phaseMollifier φ δ (x-y) * inner ℝ (EuclideanSpace.single i 1) (g x)
                  ∂volume =
                  ∫ x, inner ℝ (EuclideanSpace.single i 1)
                    (phaseMollifier φ δ (x-y) • g x) ∂volume := by
                      apply integral_congr_ae
                      exact Filter.Eventually.of_forall fun x => by simp [inner_smul_right]
              _ = inner ℝ (EuclideanSpace.single i 1)
                    (∫ x, phaseMollifier φ δ (x-y) • g x ∂volume) :=
                  integral_inner (hvec y) (EuclideanSpace.single i 1)
    _ = inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) := h
    _ = (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) i := by
          rw [EuclideanSpace.inner_single_left]
          simp

/-- The phase mollification transfers a momentum-gradient pairing to the mollified test (the spatial
algebra step in the proof of Lemma (ca:lem:commutator)). -/
theorem phaseMollify_gradP_pairing {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (F : Phase d → Pos d) (hF : Integrable F volume)
    (a : Phase d → ℝ) (ha : GKEK.IsPhaseTest a) :
    Integrable (fun x => inner ℝ
      (∫ y, phaseMollifier φ δ (x-y) • F y ∂volume)
      (GKEK.gradP (fun z => a z.2) (0,x))) volume ∧
      (∫ x, inner ℝ (∫ y, phaseMollifier φ δ (x-y) • F y ∂volume)
        (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) =
      ∫ y, inner ℝ (F y)
        (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) ∂volume := by
  let ρ := phaseMollifier φ δ
  let g : Phase d → Pos d := fun x => GKEK.gradP (fun z => a z.2) (0,x)
  let P : Phase d × Phase d → ℝ := fun z => ρ (z.1-z.2) * inner ℝ (F z.2) (g z.1)
  obtain ⟨Cρ, hCρ⟩ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous.bounded_above_of_compact_support
      (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.2
  have hCρ0 : 0 ≤ Cρ := le_trans (norm_nonneg _) (hCρ 0)
  have hgrad := phaseGradP_continuous_and_compactSupport a ha
  have hρcont : Continuous ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous
  have hgradInt : Integrable g volume := hgrad.1.integrable_of_hasCompactSupport hgrad.2
  have hgradNorm : Integrable (fun x => ‖g x‖) volume := hgradInt.norm
  have hMajorant : Integrable
      (fun z : Phase d × Phase d => Cρ * (‖g z.1‖ * ‖F z.2‖))
      (volume.prod volume) := by
    exact (hgradNorm.mul_prod hF.norm).const_mul Cρ
  have hPmeas : AEStronglyMeasurable P (volume.prod volume) := by
    dsimp [P]
    have hρ' : Continuous (fun z : Phase d × Phase d => ρ (z.1-z.2)) :=
      (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous.comp
        (continuous_fst.sub continuous_snd)
    have hρmeas : AEStronglyMeasurable
        (fun z : Phase d × Phase d => ρ (z.1-z.2)) (volume.prod volume) :=
      hρ'.aestronglyMeasurable
    have hF' : AEStronglyMeasurable
        (fun z : Phase d × Phase d => F z.2) (volume.prod volume) :=
      hF.aestronglyMeasurable.comp_snd
    have hg' : AEStronglyMeasurable
        (fun z : Phase d × Phase d => g z.1) (volume.prod volume) :=
      (hgrad.1.comp continuous_fst).aestronglyMeasurable
    exact hρmeas.mul (continuous_inner.comp_aestronglyMeasurable₂ hF' hg')
  have hPbound : ∀ z, ‖P z‖ ≤ Cρ * (‖g z.1‖ * ‖F z.2‖) := by
    intro z
    dsimp [P]
    calc
      ‖ρ (z.1-z.2) * inner ℝ (F z.2) (g z.1)‖ =
          ‖ρ (z.1-z.2)‖ * ‖inner ℝ (F z.2) (g z.1)‖ := norm_mul _ _
      _ ≤ Cρ * (‖F z.2‖ * ‖g z.1‖) :=
        mul_le_mul (hCρ _) (norm_inner_le_norm _ _) (norm_nonneg _) hCρ0
      _ = Cρ * (‖g z.1‖ * ‖F z.2‖) := by ring
  have hP : Integrable P (volume.prod volume) :=
    hMajorant.mono' hPmeas (Filter.Eventually.of_forall hPbound)
  have hconvIntegrable (x : Phase d) :
      Integrable (fun y => ρ (x-y) • F y) volume := by
    apply (hF.norm.const_mul Cρ).mono'
    · exact ((phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
        hF.aestronglyMeasurable
    · filter_upwards with y
      calc
        ‖ρ (x-y) • F y‖ = ‖ρ (x-y)‖ * ‖F y‖ := norm_smul _ _
        _ ≤ Cρ * ‖F y‖ := mul_le_mul_of_nonneg_right (hCρ _) (norm_nonneg _)
  have hsection (x : Phase d) :
      ∫ y, P (x,y) ∂volume = inner ℝ (∫ y, ρ (x-y) • F y ∂volume) (g x) := by
    calc
      ∫ y, P (x,y) ∂volume =
          ∫ y, inner ℝ (ρ (x-y) • F y) (g x) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun y => by
              simp [P, inner_smul_left]
      _ = ∫ y, inner ℝ (g x) (ρ (x-y) • F y) ∂volume := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun y => real_inner_comm _ _
      _ = inner ℝ (g x) (∫ y, ρ (x-y) • F y ∂volume) :=
            integral_inner (hconvIntegrable x) (g x)
      _ = inner ℝ (∫ y, ρ (x-y) • F y ∂volume) (g x) := real_inner_comm _ _
  have houter : Integrable
      (fun x => inner ℝ (∫ y, ρ (x-y) • F y ∂volume) (g x)) volume := by
    have hsec := hP.integral_prod_left
    exact hsec.congr (Filter.Eventually.of_forall fun x => by
      simpa only [Function.comp_apply] using hsection x)
  refine ⟨?_, ?_⟩
  · simpa [g, ρ] using houter
  calc
    (∫ x, inner ℝ (∫ y, ρ (x-y) • F y ∂volume) (g x) ∂volume) =
        ∫ x, ∫ y, P (x,y) ∂volume ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun x => (hsection x).symm
    _ = ∫ y, ∫ x, P (x,y) ∂volume ∂volume := integral_integral_swap hP
    _ = ∫ y, inner ℝ (F y)
          (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun y => by
            calc
              ∫ x, P (x,y) ∂volume =
                  ∫ x, inner ℝ (F y) (ρ (x-y) • g x) ∂volume := by
                    apply integral_congr_ae
                    exact Filter.Eventually.of_forall fun x => by
                      simp [P, inner_smul_right]
              _ = inner ℝ (F y) (∫ x, ρ (x-y) • g x ∂volume) := by
                    have hgvec : Integrable (fun x => ρ (x-y) • g x) volume := by
                      have hc : Continuous (fun x => ρ (x-y) • g x) :=
                        (hρcont.comp (continuous_id.sub continuous_const)).smul hgrad.1
                      have hs : tsupport (fun x => ρ (x-y) • g x) ⊆ tsupport g := by
                        change closure (Function.support (fun x => ρ (x-y) • g x)) ⊆ tsupport g
                        apply closure_minimal _ (isClosed_tsupport g)
                        intro x hx
                        by_contra hnot
                        have hg0 : g x = 0 :=
                          (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
                        exact (Function.mem_support.mp hx) (by simp [hg0])
                      have hgc := phaseGradP_continuous_and_compactSupport a ha
                      have hcomp : HasCompactSupport (fun x => ρ (x-y) • g x) := by
                        change IsCompact (tsupport (fun x => ρ (x-y) • g x))
                        exact hgc.2.isCompact.of_isClosed_subset (isClosed_tsupport _) hs
                      exact hc.integrable_of_hasCompactSupport hcomp
                    exact integral_inner hgvec (F y)
              _ = inner ℝ (F y)
                    (GKEK.gradP (fun z => phaseMollify φ δ a z.2) (0,y)) := by
                    rw [phaseMollify_gradP_transpose φ hφ δ a ha y]

end GKEK.Internal.Cauchy

end
