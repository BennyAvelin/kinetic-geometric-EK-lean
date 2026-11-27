/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMoll.ForceComponentConvolution
public import GeometricKineticEK.Helper.Cauchy.LcEqSliceBound

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Momentum integration by parts for the mollified force commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem lionsForceSlice_fderivP {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ 1 f) (x : Phase d) (v : Pos d) :
    fderiv ℝ (fun p : Pos d => f (Phase.mk x.q p)) x.p v =
      fderiv ℝ f x (Phase.mk 0 v) := by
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
  have hcomp := (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    (x := x) |>.comp x.p hP
  have hderiv := congrArg (fun L : Pos d →L[ℝ] ℝ => L v) hcomp.fderiv
  simpa [P, Function.comp_def, hx, hiP, ContinuousLinearMap.comp_apply] using hderiv

private theorem lionsForcePhasePartial_eq_fderiv {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ 1 f) (i : Fin d) :
    (fun x => GKEK.phaseMomentumPartial f i x) =
      fun x => fderiv ℝ f x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  funext x
  simpa [GKEK.phaseMomentumPartial] using
    lionsForceSlice_fderivP f hf x (EuclideanSpace.single i 1)

private theorem lionsForcePhaseSliceContDiff {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (q : Pos d) :
    ContDiff ℝ ∞ (fun p : Pos d => f (Phase.mk q p)) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  change ContDiff ℝ ∞ (f ∘ (e.symm ∘ fun p : Pos d => (q, p)))
  exact hf.comp (e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id))

private theorem lionsForcePhasePartial_continuous {d : ℕ} (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) (i : Fin d) :
    Continuous (fun x => GKEK.phaseMomentumPartial f i x) := by
  rw [lionsForcePhasePartial_eq_fderiv f (hf.of_le (by norm_num)) i]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem lionsForcePhaseCoordinateIBP {d : ℕ} (a g : Phase d → ℝ)
    (ha : GKEK.IsPhaseTest a) (i : Fin d)
    (hg : ∀ q : Pos d, ContDiff ℝ ∞ (fun p : Pos d => g (Phase.mk q p)))
    (hLeft : Integrable (fun x => a x * GKEK.phaseMomentumPartial g i x) volume)
    (hRight : Integrable (fun x => g x * GKEK.phaseMomentumPartial a i x) volume) :
    (∫ x, a x * GKEK.phaseMomentumPartial g i x ∂volume) =
      -∫ x, g x * GKEK.phaseMomentumPartial a i x ∂volume := by
  let toPhase : Pos d × Pos d → Phase d := fun z => Phase.mk z.1 z.2
  have hmp : MeasurePreserving toPhase (volume.prod volume) (volume : Measure (Phase d)) := by
    change MeasurePreserving (WithLp.toLp 2) (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have hemb : MeasurableEmbedding toPhase := by
    change MeasurableEmbedding (WithLp.toLp 2)
    exact (MeasurableEquiv.toLp 2 (Pos d × Pos d)).measurableEmbedding
  have hLeftProd : Integrable
      (fun z : Pos d × Pos d => a (toPhase z) *
        GKEK.phaseMomentumPartial g i (toPhase z)) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hLeft
  have hRightProd : Integrable
      (fun z : Pos d × Pos d => g (toPhase z) *
        GKEK.phaseMomentumPartial a i (toPhase z)) (volume.prod volume) :=
    (hmp.integrable_comp_emb hemb).mpr hRight
  have hLeftIter :
      (∫ x, a x * GKEK.phaseMomentumPartial g i x ∂volume) =
        ∫ q, ∫ p, a (Phase.mk q p) *
          GKEK.phaseMomentumPartial g i (Phase.mk q p) ∂volume ∂volume := by
    calc
      _ = ∫ z, a (toPhase z) * GKEK.phaseMomentumPartial g i (toPhase z)
            ∂(volume.prod volume) := (hmp.integral_comp hemb _).symm
      _ = _ := by rw [integral_prod _ hLeftProd]
  have hRightIter :
      (∫ x, g x * GKEK.phaseMomentumPartial a i x ∂volume) =
        ∫ q, ∫ p, g (Phase.mk q p) *
          GKEK.phaseMomentumPartial a i (Phase.mk q p) ∂volume ∂volume := by
    calc
      _ = ∫ z, g (toPhase z) * GKEK.phaseMomentumPartial a i (toPhase z)
            ∂(volume.prod volume) := (hmp.integral_comp hemb _).symm
      _ = _ := by rw [integral_prod _ hRightProd]
  have hfiber (q : Pos d) :
      (∫ p, a (Phase.mk q p) * GKEK.phaseMomentumPartial g i
        (Phase.mk q p) ∂volume) =
        -∫ p, g (Phase.mk q p) * GKEK.phaseMomentumPartial a i
          (Phase.mk q p) ∂volume := by
    let aq : Pos d → ℝ := fun p => a (Phase.mk q p)
    let gq : Pos d → ℝ := fun p => g (Phase.mk q p)
    have hqCD : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
      let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
      change ContDiff ℝ ∞ (e.symm ∘ fun p : Pos d => (q, p))
      exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
    have haq : ContDiff ℝ ∞ aq := ha.1.comp hqCD
    have hgq : ContDiff ℝ ∞ gq := hg q
    have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
      exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
    have hpa : IsCompact (Phase.p '' tsupport a) := ha.2.isCompact.image hpcont
    have hsa : HasCompactSupport aq := by
      change IsCompact (tsupport aq)
      exact hpa.of_isClosed_subset (isClosed_tsupport aq) <| by
        change closure (Function.support aq) ⊆ Phase.p '' tsupport a
        apply closure_minimal _ hpa.isClosed
        rintro p hp
        exact ⟨Phase.mk q p, subset_tsupport a (Function.mem_support.mp hp), rfl⟩
    have hsaDeriv : HasCompactSupport (fun p => fderiv ℝ aq p (EuclideanSpace.single i 1)) :=
      hsa.fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)
    have hderiva : Continuous (fun p => fderiv ℝ aq p (EuclideanSpace.single i 1)) :=
      (haq.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hderivg : Continuous (fun p => fderiv ℝ gq p (EuclideanSpace.single i 1)) :=
      (hgq.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hfdg : Integrable
        (fun p => fderiv ℝ gq p (EuclideanSpace.single i 1) * aq p) volume :=
      (hderivg.mul haq.continuous).integrable_of_hasCompactSupport hsa.mul_left
    have hfgd : Integrable
        (fun p => gq p * fderiv ℝ aq p (EuclideanSpace.single i 1)) volume :=
      (hgq.continuous.mul hderiva).integrable_of_hasCompactSupport hsaDeriv.mul_left
    have hfg : Integrable (fun p => gq p * aq p) volume :=
      (hgq.continuous.mul haq.continuous).integrable_of_hasCompactSupport hsa.mul_left
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := gq) (g := aq) (v := EuclideanSpace.single i 1) (μ := volume)
      hfdg hfgd hfg
      (fun p hp => hgq.differentiable (by norm_num) p)
      (fun p hp => haq.differentiable (by norm_num) p)
    have hparts' :
        (∫ p, aq p * fderiv ℝ gq p (EuclideanSpace.single i 1) ∂volume) =
          -∫ p, gq p * fderiv ℝ aq p (EuclideanSpace.single i 1) ∂volume := by
      calc
        _ = ∫ p, fderiv ℝ gq p (EuclideanSpace.single i 1) * aq p ∂volume := by
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun p => by ring
        _ = -∫ p, gq p * fderiv ℝ aq p (EuclideanSpace.single i 1) ∂volume := by
          linarith [hparts]
    convert hparts' using 2 <;> simp [aq, gq, GKEK.phaseMomentumPartial, Phase.q, Phase.p,
      Phase.mk]
  calc
    _ = ∫ q, ∫ p, a (Phase.mk q p) *
          GKEK.phaseMomentumPartial g i (Phase.mk q p) ∂volume ∂volume := hLeftIter
    _ = ∫ q, -∫ p, g (Phase.mk q p) *
          GKEK.phaseMomentumPartial a i (Phase.mk q p) ∂volume ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hfiber
    _ = -∫ q, ∫ p, g (Phase.mk q p) *
          GKEK.phaseMomentumPartial a i (Phase.mk q p) ∂volume ∂volume := by
      rw [integral_neg]
    _ = -∫ x, g x * GKEK.phaseMomentumPartial a i x ∂volume := by
      rw [← hRightIter]

private theorem lionsForceInner_eq_sum_components {d : ℕ} (v : Pos d)
    (ψ : Phase d → ℝ) (x : Phase d) :
    inner ℝ v (GKEK.gradP (fun z => ψ z.2) (0, x)) =
      ∑ i : Fin d, v i * GKEK.phaseMomentumPartial ψ i x := by
  have hsum := (EuclideanSpace.basisFun (Fin d) ℝ).sum_inner_mul_inner v
    (GKEK.gradP (fun z => ψ z.2) (0, x))
  calc
    inner ℝ v (GKEK.gradP (fun z => ψ z.2) (0, x)) =
        ∑ i : Fin d, inner ℝ v (EuclideanSpace.basisFun (Fin d) ℝ i) *
          inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)
            (GKEK.gradP (fun z => ψ z.2) (0, x)) := hsum.symm
    _ = ∑ i : Fin d, v i * GKEK.phaseMomentumPartial ψ i x := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
        EuclideanSpace.inner_single_left]
      have hcoord : (GKEK.gradP (fun z => ψ z.2) (0, x)).ofLp i =
          GKEK.phaseMomentumPartial ψ i x := by
        change (gradient (fun p : Pos d => ψ (Phase.mk x.q p)) x.p).ofLp i = _
        calc
          _ = inner ℝ (EuclideanSpace.single i (1 : ℝ))
                (gradient (fun p : Pos d => ψ (Phase.mk x.q p)) x.p) := by
              rw [EuclideanSpace.inner_single_left]
              simp
          _ = inner ℝ (gradient (fun p : Pos d => ψ (Phase.mk x.q p)) x.p)
                (EuclideanSpace.single i (1 : ℝ)) := real_inner_comm _ _
          _ = fderiv ℝ (fun p : Pos d => ψ (Phase.mk x.q p)) x.p
                (EuclideanSpace.single i 1) :=
              inner_gradient_left (𝕜 := ℝ) (f := fun p : Pos d => ψ (Phase.mk x.q p))
                (x := x.p) (y := EuclideanSpace.single i 1)
          _ = GKEK.phaseMomentumPartial ψ i x := rfl
      simp [hcoord]

private theorem lionsForceGradientComponentLocallyIntegrable {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (i : Fin d) :
    LocallyIntegrable (fun x : Phase d => gradient U x.q i) volume := by
  have hOne : LocallyIntegrable (fun _ : Phase d => (1 : ℝ)) volume :=
    continuous_const.locallyIntegrable
  have h := lionsForceCommutator_componentConvolution U hLip φ hφ δ
    (fun _ : Phase d => 1) hOne i
  simpa using h.1

/-- A step in the proof of the mollified equation through the initial time; integration by parts in
momentum for the force commutator. -/
theorem lionsForceCommutator_sliceIbp {d : ℕ} (U : Pos d → ℝ)
    (hLip : LocallyLipschitz U) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (w : ℝ × Phase d → ℝ) (t : ℝ)
    (hw : LocallyIntegrable (fun y => w (t, y)) volume)
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    let F := fun z : ℝ × Phase d => forceCommutator U φ δ w z.1 z.2
    (∫ x, ψ x * momentumDivergence F (t, x) ∂volume) =
      -∫ x, inner ℝ (F (t, x)) (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume := by
  classical
  let wt : Phase d → ℝ := fun y => w (t, y)
  let F : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2
  let A : Phase d → ℝ := phaseMollify φ δ wt
  let H : Fin d → Phase d → ℝ := fun i y => wt y * gradient U y.q i
  let B : Fin d → Phase d → ℝ := fun i => phaseMollify φ δ (H i)
  let DA : Fin d → Phase d → ℝ := fun i => GKEK.phaseMomentumPartial A i
  let DB : Fin d → Phase d → ℝ := fun i => GKEK.phaseMomentumPartial (B i) i
  let DF : Fin d → Phase d → ℝ := fun i =>
    fun x => DA i x * gradient U x.q i - DB i x
  let Dψ : Fin d → Phase d → ℝ := fun i => GKEK.phaseMomentumPartial ψ i
  have hA : ContDiff ℝ ∞ A := by
    dsimp [A, wt]
    exact lionsSliceMollifySmooth φ hφ δ (fun y => w (t, y)) hw
  have hH (i : Fin d) : LocallyIntegrable (H i) volume := by
    dsimp [H, wt]
    exact (lionsForceCommutator_componentConvolution U hLip φ hφ δ
      (fun y => w (t, y)) hw i).1
  have hB (i : Fin d) : ContDiff ℝ ∞ (B i) := by
    dsimp [B]
    exact lionsSliceMollifySmooth φ hφ δ (H i) (hH i)
  have hDA (i : Fin d) : Continuous (DA i) := by
    dsimp [DA]
    exact lionsForcePhasePartial_continuous A hA i
  have hDB (i : Fin d) : Continuous (DB i) := by
    dsimp [DB]
    exact lionsForcePhasePartial_continuous (B i) (hB i) i
  have hDψ (i : Fin d) : Continuous (Dψ i) := by
    dsimp [Dψ]
    exact lionsForcePhasePartial_continuous ψ hψ.1 i
  have hDψcompact (i : Fin d) : HasCompactSupport (Dψ i) := by
    rw [show Dψ i = fun x => GKEK.phaseMomentumPartial ψ i x by rfl]
    rw [lionsForcePhasePartial_eq_fderiv ψ (hψ.1.of_le (by norm_num)) i]
    exact hψ.2.fderiv_apply (𝕜 := ℝ) (Phase.mk 0 (EuclideanSpace.single i 1))
  have hform (i : Fin d) (x : Phase d) :
      F (t, x) i = A x * gradient U x.q i - B i x := by
    dsimp [F]
    have h := (lionsForceCommutator_componentConvolution U hLip φ hφ δ
      (fun y => w (t, y)) hw i).2 x
    have htime : forceCommutator U φ δ w t x =
        forceCommutator U φ δ (fun z => w (t, z.2)) 0 x := by
      simp [forceCommutator, spacetimePhaseMollify]
    rw [htime]
    simpa [A, B, H, wt, spacetimePhaseMollify, Function.uncurry] using h
  have hSlice (i : Fin d) (q : Pos d) :
      ContDiff ℝ ∞ (fun p : Pos d => F (t, Phase.mk q p) i) := by
    have hAq : ContDiff ℝ ∞ (fun p : Pos d => A (Phase.mk q p)) := by
      exact lionsForcePhaseSliceContDiff A hA q
    have hBq : ContDiff ℝ ∞ (fun p : Pos d => B i (Phase.mk q p)) := by
      exact lionsForcePhaseSliceContDiff (B i) (hB i) q
    have heq : (fun p : Pos d => F (t, Phase.mk q p) i) =
        fun p => A (Phase.mk q p) * gradient U q i - B i (Phase.mk q p) := by
      funext p
      simpa [Phase.q, Phase.mk] using hform i (Phase.mk q p)
    rw [heq]
    exact (hAq.mul contDiff_const).sub hBq
  have hpartial (i : Fin d) (x : Phase d) :
      GKEK.phaseMomentumPartial (fun y => F (t, y) i) i x = DF i x := by
    let f : Pos d → ℝ := fun p => F (t, Phase.mk x.q p) i
    let a : Pos d → ℝ := fun p => A (Phase.mk x.q p)
    let b : Pos d → ℝ := fun p => B i (Phase.mk x.q p)
    have heq : f = fun p => a p * gradient U x.q i - b p := by
      funext p
      simpa [f, a, b, Phase.q, Phase.mk] using hform i (Phase.mk x.q p)
    have hfd := congrArg
      (fun f : Pos d → ℝ => fderiv ℝ f x.p (EuclideanSpace.single i 1)) heq
    have ha : DifferentiableAt ℝ a x.p :=
      ((lionsForcePhaseSliceContDiff A hA x.q).differentiable (by norm_num)).differentiableAt
    have hb : DifferentiableAt ℝ b x.p := by
      exact ((lionsForcePhaseSliceContDiff (B i) (hB i) x.q).differentiable
        (by norm_num)).differentiableAt
    change fderiv ℝ f x.p (EuclideanSpace.single i 1) = _
    rw [hfd]
    have hfun : (fun p : Pos d => a p * gradient U x.q i - b p) =
        (fun p => a p * gradient U x.q i) - b := rfl
    rw [hfun, fderiv_sub (ha.mul_const _) hb, fderiv_mul_const ha _]
    simp only [sub_apply, smul_apply, smul_eq_mul]
    have hDAx : fderiv ℝ a x.p (EuclideanSpace.single i 1) = DA i x := rfl
    have hDBx : fderiv ℝ b x.p (EuclideanSpace.single i 1) = DB i x := rfl
    rw [hDAx, hDBx]
    dsimp [DF]
    ring
  have hGradLoc (i : Fin d) :
      LocallyIntegrable (fun x : Phase d => gradient U x.q i) volume :=
    lionsForceGradientComponentLocallyIntegrable U hLip φ hφ δ i
  have hLeft (i : Fin d) :
      Integrable (fun x => ψ x * DF i x) volume := by
    have hfirstCont : Continuous (fun x => ψ x * DA i x) :=
      hψ.1.continuous.mul (hDA i)
    have hfirstCompact : HasCompactSupport (fun x => ψ x * DA i x) := hψ.2.mul_right
    have hfirst : Integrable
        (fun x => (ψ x * DA i x) * gradient U x.q i) volume :=
      (hGradLoc i).integrable_smul_left_of_hasCompactSupport hfirstCont hfirstCompact
    have hsecond : Integrable (fun x => ψ x * DB i x) volume :=
      (hψ.1.continuous.mul (hDB i)).integrable_of_hasCompactSupport hψ.2.mul_right
    have heq : (fun x => ψ x * DF i x) =
        fun x => (ψ x * DA i x) * gradient U x.q i - ψ x * DB i x := by
      funext x
      dsimp [DF]
      ring
    rw [heq]
    exact hfirst.sub hsecond
  have hRight (i : Fin d) :
      Integrable (fun x => F (t, x) i * Dψ i x) volume := by
    have hfirstCont : Continuous (fun x => A x * Dψ i x) := hA.continuous.mul (hDψ i)
    have hfirstCompact : HasCompactSupport (fun x => A x * Dψ i x) :=
      (hDψcompact i).mul_left
    have hfirst : Integrable
        (fun x => (A x * Dψ i x) * gradient U x.q i) volume :=
      (hGradLoc i).integrable_smul_left_of_hasCompactSupport hfirstCont hfirstCompact
    have hsecond : Integrable (fun x => B i x * Dψ i x) volume :=
      ((hB i).continuous.mul (hDψ i)).integrable_of_hasCompactSupport
        ((hDψcompact i).mul_left)
    have heq : (fun x => F (t, x) i * Dψ i x) =
        fun x => (A x * Dψ i x) * gradient U x.q i - B i x * Dψ i x := by
      funext x
      rw [hform]
      dsimp [Dψ]
      ring
    rw [heq]
    exact hfirst.sub hsecond
  have hIBP (i : Fin d) :
      (∫ x, ψ x * DF i x ∂volume) = -∫ x, F (t, x) i * Dψ i x ∂volume := by
    have hLeft' : Integrable
        (fun x => ψ x * GKEK.phaseMomentumPartial (fun y => F (t, y) i) i x) volume := by
      apply (hLeft i).congr
      exact Filter.Eventually.of_forall fun x =>
        congrArg (fun r : ℝ => ψ x * r) (hpartial i x).symm
    calc
      (∫ x, ψ x * DF i x ∂volume) =
          ∫ x, ψ x * GKEK.phaseMomentumPartial (fun y => F (t, y) i) i x ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x =>
          congrArg (fun r : ℝ => ψ x * r) (hpartial i x).symm
      _ = -∫ x, F (t, x) i * Dψ i x ∂volume := by
        simpa [Dψ] using lionsForcePhaseCoordinateIBP ψ (fun x => F (t, x) i)
          hψ i (hSlice i) hLeft' (hRight i)
  have hdiv (x : Phase d) : momentumDivergence F (t, x) = ∑ i : Fin d, DF i x := by
    simp only [momentumDivergence]
    apply Finset.sum_congr rfl
    intro i hi
    exact hpartial i x
  have hinner (x : Phase d) :
      inner ℝ (F (t, x)) (GKEK.gradP (fun z => ψ z.2) (0, x)) =
        ∑ i : Fin d, F (t, x) i * Dψ i x := by
    simpa [Dψ] using lionsForceInner_eq_sum_components (F (t, x)) ψ x
  calc
    _ = ∫ x, ∑ i : Fin d, ψ x * DF i x ∂volume := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change ψ x * momentumDivergence F (t, x) = _
        rw [hdiv x, Finset.mul_sum]
    _ = ∑ i : Fin d, ∫ x, ψ x * DF i x ∂volume :=
      integral_finsetSum Finset.univ (fun i hi => hLeft i)
    _ = -∑ i : Fin d, ∫ x, F (t, x) i * Dψ i x ∂volume := by
      calc
        _ = ∑ i : Fin d, -(∫ x, F (t, x) i * Dψ i x ∂volume) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hIBP i
        _ = _ := by rw [Finset.sum_neg_distrib]
    _ = -(∫ x, ∑ i : Fin d, F (t, x) i * Dψ i x ∂volume) := by
      congr 1
      exact (integral_finsetSum Finset.univ (fun i hi => hRight i)).symm
    _ = -∫ x, inner ℝ (F (t, x))
          (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => (hinner x).symm

end GKEK.Internal.Cauchy

end
