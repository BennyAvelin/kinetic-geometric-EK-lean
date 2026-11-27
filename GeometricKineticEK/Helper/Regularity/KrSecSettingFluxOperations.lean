/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrDefWeak
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Flux inequalities under elementary operations -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

private instance instRegularityFluxOperationsTimePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instRegularityFluxOperationsTimePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance instRegularityFluxOperationsTimePhaseHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem fluxOperations_affineFDeriv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (f : F → G) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hf : DifferentiableAt ℝ f (L x + a)) :
    fderiv ℝ (fun y => f (L y + a)) x v = fderiv ℝ f (L x + a) (L v) := by
  have hA : HasFDerivAt (fun y : E => L y + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun y : E => f (L y + a)) = f ∘ (fun y => L y + a) by rfl,
    fderiv_comp x hf hA.differentiableAt, hA.fderiv]
  simp only [ContinuousLinearMap.comp_apply]

private def fluxOperationsQInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inl ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem fluxOperationsPhaseMkAdd {d : ℕ}
    (q₁ q₂ p₁ p₂ : GKEK.Pos d) :
    GKEK.Phase.mk (q₁ + q₂) (p₁ + p₂) =
      GKEK.Phase.mk q₁ p₁ + GKEK.Phase.mk q₂ p₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem fluxOperationsQInjection_apply {d : ℕ} (q : GKEK.Pos d) :
    fluxOperationsQInjection q = GKEK.Phase.mk q 0 := by
  simp [fluxOperationsQInjection, GKEK.Phase.mk]

private def fluxOperationsTimeDirection {d : ℕ} : ℝ × GKEK.Phase d :=
  (1, 0)

private def fluxOperationsQDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)

private def fluxOperationsPInjection {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
      GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem fluxOperationsPInjection_apply {d : ℕ} (p : GKEK.Pos d) :
    fluxOperationsPInjection p = GKEK.Phase.mk 0 p := by
  simp [fluxOperationsPInjection, GKEK.Phase.mk]

private theorem fluxOperationsPInjection_add {d : ℕ} (q p : GKEK.Pos d) :
    fluxOperationsPInjection p + GKEK.Phase.mk q 0 = GKEK.Phase.mk q p := by
  rw [fluxOperationsPInjection_apply, ← fluxOperationsPhaseMkAdd]
  simp

private def fluxOperationsPDirection {d : ℕ} (i : Fin d) : ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem fluxOperations_spacetimeMomentumPartial_eq_fderiv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ ψ z (fluxOperationsPDirection i) := by
  let pL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod fluxOperationsPInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk z.2.q 0)
  have hmap (p : GKEK.Pos d) : pL p + a = (z.1, GKEK.Phase.mk z.2.q p) := by
    ext
    · simp [pL, a]
    · change fluxOperationsPInjection p + GKEK.Phase.mk z.2.q 0 = _
      exact fluxOperationsPInjection_add z.2.q p
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : pL z.2.p + a = z := by rw [hmap, hphase]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  let slice : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hslice : (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) =
      fun p => ψ (pL p + a) := by
    funext p
    rw [hmap]
  have hcomp := fluxOperations_affineFDeriv ψ pL a z.2.p
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hψd z)
  have hpartial : GKEK.spacetimeMomentumPartial ψ i z =
      fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := rfl
  calc
    GKEK.spacetimeMomentumPartial ψ i z =
        fderiv ℝ slice z.2.p (EuclideanSpace.single i 1) := hpartial
    _ = fderiv ℝ (fun p : GKEK.Pos d => ψ (pL p + a)) z.2.p
          (EuclideanSpace.single i 1) := by
      change fderiv ℝ (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p))
        z.2.p (EuclideanSpace.single i 1) = _
      rw [hslice]
    _ = fderiv ℝ ψ z (fluxOperationsPDirection i) := by
      rw [hcomp, hpoint]
      simp [pL, fluxOperationsPDirection, fluxOperationsPInjection,
        GKEK.Phase.mk]

private theorem fluxOperations_timeComp_fderiv {d : ℕ}
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (z v : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun y => c y.1) z v = deriv c z.1 * v.1 := by
  let fst : (ℝ × GKEK.Phase d) →L[ℝ] ℝ :=
    ContinuousLinearMap.fst ℝ ℝ (GKEK.Phase d)
  have hc' : HasDerivAt c (deriv c z.1) z.1 :=
    (hc.differentiable (by norm_num) z.1).hasDerivAt
  have hcomp := hc'.hasFDerivAt.comp z (fst.hasFDerivAt (x := z))
  have hderiv := congrArg (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L v) hcomp.fderiv
  simpa [fst, Function.comp_def, mul_comm] using hderiv

private def fluxOperationsPMomentumCoord {d : ℕ} (i : Fin d) :
    (ℝ × GKEK.Phase d) →L[ℝ] ℝ :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap).comp
    ((ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ ℝ (GKEK.Phase d))))

private theorem fluxOperations_pCoord_eq_fderiv_zero {d : ℕ}
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    fderiv ℝ (fun y => y.2.p i) z (fluxOperationsQDirection i) = 0 := by
  have hfun : (fun y : ℝ × GKEK.Phase d => y.2.p i) = fluxOperationsPMomentumCoord i := by
    funext y
    simp [fluxOperationsPMomentumCoord, GKEK.Phase.p]
  have hfd := (fluxOperationsPMomentumCoord i).hasFDerivAt (x := z)
  rw [hfun, hfd.fderiv]
  simp [fluxOperationsPMomentumCoord, fluxOperationsQDirection,
    GKEK.Phase.mk]

private theorem fluxOperations_dT_eq_fderiv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT ψ z = fderiv ℝ ψ z fluxOperationsTimeDirection := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    ContinuousLinearMap.inl ℝ ℝ (GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hmap (t : ℝ) : L t + a = (t, z.2) := by
    ext <;> simp [L, a]
  have hpoint : L z.1 + a = z := by
    simp [hmap]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hcomp := fluxOperations_affineFDeriv ψ L a z.1 1
    (by rw [hpoint]; exact hψd z)
  have hslice : (fun t : ℝ => ψ (t, z.2)) = fun t => ψ (L t + a) := by
    funext t
    rw [hmap]
  calc
    GKEK.dT ψ z = deriv (fun t : ℝ => ψ (L t + a)) z.1 := by
      simp [GKEK.dT, hmap]
    _ = fderiv ℝ (fun t : ℝ => ψ (L t + a)) z.1 1 :=
      (fderiv_apply_one_eq_deriv (f := fun t : ℝ => ψ (L t + a)) (x := z.1)).symm
    _ = fderiv ℝ ψ z fluxOperationsTimeDirection := by
      rw [hcomp, hpoint]
      simp [fluxOperationsTimeDirection, L]

private theorem fluxOperations_gradQ_eq_fderiv {d : ℕ}
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (i : Fin d) (z : ℝ × GKEK.Phase d) :
    GKEK.gradQ ψ z i = fderiv ℝ ψ z (fluxOperationsQDirection i) := by
  let qL : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Pos d →L[ℝ] ℝ).prod fluxOperationsQInjection
  let a : ℝ × GKEK.Phase d := (z.1, GKEK.Phase.mk 0 z.2.p)
  have hmap (q : GKEK.Pos d) : qL q + a = (z.1, GKEK.Phase.mk q z.2.p) := by
    ext
    · simp [qL, a]
    · change fluxOperationsQInjection q + GKEK.Phase.mk 0 z.2.p = _
      rw [fluxOperationsQInjection_apply, ← fluxOperationsPhaseMkAdd]
      simp
  have hphase : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hpoint : qL z.2.q + a = z := by rw [hmap, hphase]
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hdiff : DifferentiableAt ℝ ψ z := hψd z
  let slice : GKEK.Pos d → ℝ := fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)
  have hslice : (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p)) =
      fun q => ψ (qL q + a) := by
    funext q
    rw [hmap]
  have hcomp := fluxOperations_affineFDeriv ψ qL a z.2.q
    (EuclideanSpace.single i 1) (by rw [hpoint]; exact hdiff)
  have hgradcoord : gradient slice z.2.q i =
      fderiv ℝ slice z.2.q (EuclideanSpace.single i 1) := by
    calc
      gradient slice z.2.q i = inner ℝ (gradient slice z.2.q)
          (EuclideanSpace.single i 1) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ slice z.2.q (EuclideanSpace.single i 1) := inner_gradient_left
  calc
    GKEK.gradQ ψ z i = gradient slice z.2.q i := rfl
    _ = fderiv ℝ slice z.2.q (EuclideanSpace.single i 1) := hgradcoord
    _ = fderiv ℝ (fun q : GKEK.Pos d => ψ (qL q + a)) z.2.q
          (EuclideanSpace.single i 1) := by
      change fderiv ℝ (fun q : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk q z.2.p))
        z.2.q (EuclideanSpace.single i 1) = _
      rw [hslice]
    _ = fderiv ℝ ψ z (qL (EuclideanSpace.single i 1)) := by
      rw [hcomp, hpoint]
    _ = fderiv ℝ ψ z (fluxOperationsQDirection i) := by
      simp [qL, fluxOperationsQDirection, fluxOperationsQInjection,
        GKEK.Phase.mk]


private theorem fluxOperations_momentumShiftPartial_zero {d : ℕ}
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    ∫ z, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  have hcTime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hc.comp (by fun_prop)
  have hcTime1 : ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hcTime.of_le (by norm_num)
  have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := fun z : ℝ × GKEK.Phase d => c z.1) (g := φ)
    (fun z _ => hcTime1.contDiffAt)
    (hφ.1.of_le (by norm_num)) hφ.2 (fluxOperationsPDirection i)
  have hzero (z : ℝ × GKEK.Phase d) :
      fderiv ℝ (fun y : ℝ × GKEK.Phase d => c y.1) z
        (fluxOperationsPDirection i) = 0 := by
    rw [fluxOperations_timeComp_fderiv c hc]
    simp [fluxOperationsPDirection]
  calc
    (∫ z, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume) =
        ∫ z, c z.1 * fderiv ℝ φ z (fluxOperationsPDirection i) ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      rw [fluxOperations_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z]
    _ = -∫ z, fderiv ℝ (fun y : ℝ × GKEK.Phase d => c y.1) z
          (fluxOperationsPDirection i) * φ z ∂volume := hparts
    _ = 0 := by simp [hzero]

private theorem fluxOperations_momentumShiftPartial_zeroOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) (i : Fin d) :
    ∫ z in U, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact fluxOperations_momentumShiftPartial_zero c hc φ hφ i
  · intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hpartial : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [fluxOperations_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    simp [hpartial]

private theorem fluxOperations_transportShift_integral {d : ℕ}
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    Integrable (fun z => c z.1 * GKEK.kineticTransport φ z) volume ∧
      (∫ z, c z.1 * GKEK.kineticTransport φ z ∂volume =
        -∫ z, deriv c z.1 * φ z ∂volume) := by
  let cTime : ℝ × GKEK.Phase d → ℝ := fun z => c z.1
  let tDir : ℝ × GKEK.Phase d := fluxOperationsTimeDirection
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  have hcTime : ContDiff ℝ ∞ cTime := hc.comp (by fun_prop)
  have hcTime1 : ContDiff ℝ 1 cTime := hcTime.of_le (by norm_num)
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
  have hφC : Continuous φ := hφ.1.continuous
  have hφD (i : Fin d) : Continuous (fun z => GKEK.gradQ φ z i) := by
    have hjoint := hφ.1.continuous_fderiv_apply (by norm_num)
    have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ φ z (fluxOperationsQDirection i)) := by
      exact hjoint.comp (continuous_id.prodMk continuous_const)
    convert hcont using 1
    funext z
    exact fluxOperations_gradQ_eq_fderiv φ hφ.1 i z
  have hgradQCont : Continuous (fun z => GKEK.gradQ φ z) := by
    change Continuous (fun z => WithLp.toLp 2 (fun i => GKEK.gradQ φ z i))
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hφD)
  have hinnerSum (z : ℝ × GKEK.Phase d) :
      inner ℝ z.2.p (GKEK.gradQ φ z) =
        ∑ i : Fin d, z.2.p i * GKEK.gradQ φ z i := by
    simp [PiLp.inner_apply, mul_comm]
  have hpCont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hphase : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
    exact hphase.comp continuous_snd
  have htransportCont : Continuous
      (fun z => inner ℝ z.2.p (GKEK.gradQ φ z)) := hpCont.inner hgradQCont
  have hdtCont : Continuous (fun z => GKEK.dT φ z) := by
    have hjoint := hφ.1.continuous_fderiv_apply (by norm_num)
    have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ φ z tDir) :=
      hjoint.comp (continuous_id.prodMk continuous_const)
    convert hcont using 1
    funext z
    exact fluxOperations_dT_eq_fderiv φ hφ.1 z
  have hkinCont : Continuous (fun z => GKEK.kineticTransport φ z) := by
    change Continuous (fun z => GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z))
    exact hdtCont.add htransportCont
  have hgradZero (z : ℝ × GKEK.Phase d) (hz : z ∉ K) :
      GKEK.gradQ φ z = 0 := by
    ext i
    rw [fluxOperations_gradQ_eq_fderiv φ hφ.1 i z]
    rw [fderiv_of_notMem_tsupport ℝ hz]
    simp
  have hdtZero (z : ℝ × GKEK.Phase d) (hz : z ∉ K) : GKEK.dT φ z = 0 := by
    rw [fluxOperations_dT_eq_fderiv φ hφ.1 z]
    rw [fderiv_of_notMem_tsupport ℝ hz]
    simp
  have hkinCs : HasCompactSupport (fun z => GKEK.kineticTransport φ z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.kineticTransport φ z = 0 := by
      change GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z) = 0
      rw [hdtZero z hzK, hgradZero z hzK]
      simp
    have hne : GKEK.kineticTransport φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  have hctInt : Integrable (fun z => cTime z * GKEK.kineticTransport φ z) volume := by
    exact (hcTime.continuous.mul hkinCont).integrable_of_hasCompactSupport
      (hkinCs.mul_left)
  have htimeParts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
    (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
    (B := ContinuousLinearMap.mul ℝ ℝ) (f := cTime) (g := φ)
    (fun z _ => hcTime1.contDiffAt)
    hφ1 hφ.2 tDir
  have htimeEq :
      ∫ z, cTime z * GKEK.dT φ z ∂volume =
        -∫ z, deriv c z.1 * φ z ∂volume := by
    calc
      ∫ z, cTime z * GKEK.dT φ z ∂volume =
          ∫ z, cTime z * fderiv ℝ φ z tDir ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        rw [fluxOperations_dT_eq_fderiv φ hφ.1 z]
      _ = -∫ z, fderiv ℝ cTime z tDir * φ z ∂volume := htimeParts
      _ = -∫ z, deriv c z.1 * φ z ∂volume := by
        congr 1
        apply integral_congr_ae
        filter_upwards with z
        rw [fluxOperations_timeComp_fderiv c hc]
        simp [tDir, fluxOperationsTimeDirection]
  have hqInt (i : Fin d) :
      Integrable (fun z => (cTime z * z.2.p i) * GKEK.gradQ φ z i) volume := by
    have hpCont_i : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
      exact (PiLp.continuous_apply 2 _ i).comp hpCont
    have hpartialCont : Continuous (fun z => GKEK.gradQ φ z i) := hφD i
    have hpartialCs : HasCompactSupport (fun z => GKEK.gradQ φ z i) := by
      apply HasCompactSupport.of_support_subset_isCompact hφ.2
      intro z hz
      by_contra hzK
      have hzero : GKEK.gradQ φ z i = 0 := by rw [hgradZero z hzK]; simp
      have hne : GKEK.gradQ φ z i ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne hzero
    exact (hcTime.continuous.mul hpCont_i |>.mul hpartialCont).integrable_of_hasCompactSupport
      (hpartialCs.mul_left)
  have hqZero (i : Fin d) :
      ∫ z, (cTime z * z.2.p i) * GKEK.gradQ φ z i ∂volume = 0 := by
    have hw : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => cTime z * z.2.p i) := by
      have hpSmooth : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p i) := by
        have hcoord : (fun z : ℝ × GKEK.Phase d => z.2.p i) =
            fluxOperationsPMomentumCoord i := by
          funext z
          simp [fluxOperationsPMomentumCoord, GKEK.Phase.p]
        rw [hcoord]
        exact (fluxOperationsPMomentumCoord i).contDiff
      exact hcTime.mul hpSmooth
    have hw1 : ContDiff ℝ 1 (fun z : ℝ × GKEK.Phase d => cTime z * z.2.p i) :=
      hw.of_le (by norm_num)
    have hparts := TauCeti.integral_bilinear_fderiv_right_eq_neg_left_of_hasCompactSupport
      (E := ℝ × GKEK.Phase d) (μ := (volume : Measure (ℝ × GKEK.Phase d)))
      (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := fun z : ℝ × GKEK.Phase d => cTime z * z.2.p i) (g := φ)
      (fun z _ => hw1.contDiffAt) hφ1 hφ.2
      (fluxOperationsQDirection i)
    have hwzero (z : ℝ × GKEK.Phase d) :
        fderiv ℝ (fun y : ℝ × GKEK.Phase d => cTime y * y.2.p i) z
          (fluxOperationsQDirection i) = 0 := by
      have hczero : fderiv ℝ cTime z (fluxOperationsQDirection i) = 0 := by
        rw [fluxOperations_timeComp_fderiv c hc]
        simp [fluxOperationsQDirection]
      have hpzero := fluxOperations_pCoord_eq_fderiv_zero i z
      have hpSmooth : ContDiff ℝ ∞ (fun y : ℝ × GKEK.Phase d => y.2.p i) := by
        have hcoord : (fun y : ℝ × GKEK.Phase d => y.2.p i) =
            fluxOperationsPMomentumCoord i := by
          funext y
          simp [fluxOperationsPMomentumCoord, GKEK.Phase.p]
        rw [hcoord]
        exact (fluxOperationsPMomentumCoord i).contDiff
      have hfdmul := fderiv_mul (hcTime.differentiable (by norm_num) z)
        (hpSmooth.contDiffAt.differentiableAt (by norm_num))
      rw [show (fun y : ℝ × GKEK.Phase d => cTime y * y.2.p i) =
        cTime * (fun y => y.2.p i) by rfl, hfdmul]
      simp only [add_apply, smul_apply,
        hczero, hpzero, smul_zero, add_zero]
    calc
      ∫ z, (cTime z * z.2.p i) * GKEK.gradQ φ z i ∂volume =
          ∫ z, (cTime z * z.2.p i) * fderiv ℝ φ z
            (fluxOperationsQDirection i) ∂volume := by
        apply integral_congr_ae
        filter_upwards with z
        rw [fluxOperations_gradQ_eq_fderiv φ hφ.1 i z]
      _ = -∫ z, fderiv ℝ (fun y : ℝ × GKEK.Phase d => cTime y * y.2.p i) z
            (fluxOperationsQDirection i) * φ z ∂volume := hparts
      _ = 0 := by simp [hwzero]
  have hqSumInt : Integrable
      (fun z => ∑ i : Fin d, (cTime z * z.2.p i) * GKEK.gradQ φ z i) volume :=
    integrable_finsetSum Finset.univ (fun i hi => hqInt i)
  have hqSumZero :
      ∫ z, ∑ i : Fin d, (cTime z * z.2.p i) * GKEK.gradQ φ z i ∂volume = 0 := by
    rw [integral_finsetSum Finset.univ (fun i hi => hqInt i)]
    simp [hqZero]
  have hsplit (z : ℝ × GKEK.Phase d) :
      cTime z * GKEK.kineticTransport φ z =
        cTime z * GKEK.dT φ z +
          ∑ i : Fin d, (cTime z * z.2.p i) * GKEK.gradQ φ z i := by
    change cTime z * (GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z)) = _
    calc
      cTime z * (GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z)) =
          cTime z * GKEK.dT φ z +
            cTime z * (∑ i : Fin d, z.2.p i * GKEK.gradQ φ z i) := by
        rw [hinnerSum, mul_add]
      _ = cTime z * GKEK.dT φ z +
          ∑ i : Fin d, cTime z * (z.2.p i * GKEK.gradQ φ z i) := by
        rw [Finset.mul_sum]
      _ = cTime z * GKEK.dT φ z +
          ∑ i : Fin d, (cTime z * z.2.p i) * GKEK.gradQ φ z i := by
        congr 1
        apply Finset.sum_congr rfl
        intro i hi
        ring
  have hfirstInt : Integrable (fun z => cTime z * GKEK.dT φ z) volume := by
    have hdtCs : HasCompactSupport (fun z => GKEK.dT φ z) := by
      apply HasCompactSupport.of_support_subset_isCompact hφ.2
      intro z hz
      by_contra hzK
      have hzero := hdtZero z hzK
      have hne : GKEK.dT φ z ≠ 0 := by
        simpa [Function.mem_support] using hz
      exact hne hzero
    exact (hcTime.continuous.mul hdtCont).integrable_of_hasCompactSupport
      (hdtCs.mul_left)
  refine ⟨hctInt, ?_⟩
  calc
    ∫ z, cTime z * GKEK.kineticTransport φ z ∂volume =
        ∫ z, cTime z * GKEK.dT φ z +
          ∑ i : Fin d, (cTime z * z.2.p i) * GKEK.gradQ φ z i ∂volume := by
      apply integral_congr_ae
      filter_upwards with z
      exact hsplit z
    _ = (∫ z, cTime z * GKEK.dT φ z ∂volume) +
          ∫ z, ∑ i : Fin d, (cTime z * z.2.p i) * GKEK.gradQ φ z i ∂volume :=
      integral_add hfirstInt hqSumInt
    _ = -∫ z, deriv c z.1 * φ z ∂volume := by rw [htimeEq, hqSumZero]; simp

private theorem fluxOperations_transportShift_integralOn {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hφU : tsupport φ ⊆ U) :
    ∫ z in U, c z.1 * GKEK.kineticTransport φ z ∂volume =
      -∫ z in U, deriv c z.1 * φ z ∂volume := by
  have hleft : ∫ z in U, c z.1 * GKEK.kineticTransport φ z ∂volume =
      ∫ z, c z.1 * GKEK.kineticTransport φ z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hdt : GKEK.dT φ z = 0 := by
      rw [fluxOperations_dT_eq_fderiv φ hφ.1 z]
      rw [fderiv_of_notMem_tsupport ℝ hzφ]
      simp
    have hq : GKEK.gradQ φ z = 0 := by
      rw [show GKEK.gradQ φ z = 0 by
        ext i
        rw [fluxOperations_gradQ_eq_fderiv φ hφ.1 i z]
        rw [fderiv_of_notMem_tsupport ℝ hzφ]
        simp]
    simp [GKEK.kineticTransport, hdt, hq]
  have hright : ∫ z in U, deriv c z.1 * φ z ∂volume =
      ∫ z, deriv c z.1 * φ z ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have hzφ : z ∉ tsupport φ := fun h => hz (hφU h)
    have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hzφ
    simp [hφz]
  rw [hleft, hright]
  exact (fluxOperations_transportShift_integral c hc φ hφ).2

private theorem fluxOperations_momentumPartial_continuousCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) ∧
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ φ z (fluxOperationsPDirection i)) :=
    (hφ.1.continuous_fderiv_apply (by norm_num)).comp
      (continuous_id.prodMk continuous_const)
  have hpartialCont :
      Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    convert hcont using 1
    funext z
    exact fluxOperations_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z
  have hpartialCs :
      HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    apply HasCompactSupport.of_support_subset_isCompact hφ.2
    intro z hz
    by_contra hzK
    have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
      rw [fluxOperations_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z]
      rw [fderiv_of_notMem_tsupport ℝ hzK]
      simp
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact ⟨hpartialCont, hpartialCs⟩

private theorem fluxOperations_momentumPartial_tsupport_subset {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  have hfun : (fun z => GKEK.spacetimeMomentumPartial φ i z) =
      fun z => fderiv ℝ φ z (fluxOperationsPDirection i) := by
    funext z
    exact fluxOperations_spacetimeMomentumPartial_eq_fderiv φ hφ.1 i z
  rw [hfun]
  exact tsupport_fderiv_apply_subset ℝ (fluxOperationsPDirection i)

set_option linter.style.haveILetI false in
private theorem fluxOperations_timeShiftLocallyMemLp {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    GKEK.LocallyMemLpOn volume U (fun z => c z.1) := by
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => c z.1) :=
    hc.continuous.comp continuous_fst
  intro K hK hKU
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  letI instRegularityFluxOperationsCompactFiniteMeasure :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  apply MemLp.of_bound hcont.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  exact hC z hz

private theorem fluxOperations_locallyMemLp_coordinate {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.LocallyMemLpOn volume U G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
  intro K hK hKU
  have hcoord := (hG K hK hKU).continuousLinearMap_comp
    ((EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap)
  simpa [Function.comp_def] using hcoord

set_option linter.style.haveILetI false in
private theorem fluxOperations_locallyMemLp_mul_compactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI instRegularityFluxOperationsProductFiniteMeasure :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hproductK : IntegrableOn (fun z => u z * g z) K volume := by
    change Integrable (fun z => u z * g z) (volume.restrict K)
    exact huK.integrable_mul hgLpK
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => u z * g z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

private theorem fluxOperations_locallyIntegrable_mul_compactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : LocallyIntegrableOn u U volume) (hg : Continuous g)
    (hgc : HasCompactSupport g) (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hgU hgc
  have hproductK : IntegrableOn (fun z => u z * g z) K volume :=
    huK.mul_continuousOn hg.continuousOn hgc
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => u z * g z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

private theorem fluxOperations_continuous_mul_compact_integrable {d : ℕ}
    (f g : ℝ × GKEK.Phase d → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hgc : HasCompactSupport g) :
    Integrable (fun z => f z * g z) volume := by
  have hcont : Continuous (fun z => f z * g z) := hf.mul hg
  have hcs : HasCompactSupport (fun z => f z * g z) := by
    apply HasCompactSupport.of_support_subset_isCompact hgc
    intro z hz
    by_contra hzK
    have hzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : f z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hzero])
  exact hcont.integrable_of_hasCompactSupport hcs

private theorem fluxOperations_shiftWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => f z + c z.1) G := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hcLp : GKEK.LocallyMemLpOn volume U (fun z => c z.1) :=
    fluxOperations_timeShiftLocallyMemLp U c hc
  have hfShiftLp : GKEK.LocallyMemLpOn volume U (fun z => f z + c z.1) := by
    intro K hK hKU
    exact (hfLp K hK hKU).add (hcLp K hK hKU)
  refine ⟨hU, hGmeas, hfShiftLp, hGLp, ?_⟩
  intro φ hφ hφU i
  have hpartial := fluxOperations_momentumPartial_continuousCompact φ hφ i
  have hpartialU :
      tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ U :=
    (fluxOperations_momentumPartial_tsupport_subset φ hφ i).trans hφU
  have hfpartial : IntegrableOn
      (fun z => f z * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    fluxOperations_locallyMemLp_mul_compactContinuous U f _ hfLp
      hpartial.1 hpartial.2 hpartialU
  have hcpartial : IntegrableOn
      (fun z => c z.1 * GKEK.spacetimeMomentumPartial φ i z) U volume :=
    fluxOperations_locallyMemLp_mul_compactContinuous U (fun z => c z.1) _ hcLp
      hpartial.1 hpartial.2 hpartialU
  have hzero := fluxOperations_momentumShiftPartial_zeroOn U c hc φ hφ hφU i
  have hfun : (fun z => (f z + c z.1) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => f z * GKEK.spacetimeMomentumPartial φ i z +
        c z.1 * GKEK.spacetimeMomentumPartial φ i z := by
    funext z
    ring
  calc
    ∫ z in U, (f z + c z.1) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        (∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume) +
          ∫ z in U, c z.1 * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hfun]
      exact integral_add hfpartial hcpartial
    _ = -∫ z in U, G z i * φ z ∂volume := by rw [htest φ hφ hφU i, hzero]; simp

private theorem fluxOperations_scaleWeakMomentumGradient {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (a : ℝ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U
      (fun z => a * f z) (fun z => a • G z) := by
  rcases hG with ⟨hU, hGmeas, hfLp, hGLp, htest⟩
  have hfScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a * f z) := by
    intro K hK hKU
    simpa [smul_eq_mul] using (hfLp K hK hKU).const_mul a
  have hGScaleLp : GKEK.LocallyMemLpOn volume U (fun z => a • G z) := by
    intro K hK hKU
    exact (hGLp K hK hKU).const_smul a
  refine ⟨hU, hGmeas.const_smul a, hfScaleLp, hGScaleLp, ?_⟩
  intro φ hφ hφU i
  have hleftFun : (fun z => (a * f z) * GKEK.spacetimeMomentumPartial φ i z) =
      fun z => a • (f z * GKEK.spacetimeMomentumPartial φ i z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  have hrightFun :
      (fun z => (a • G z) i * φ z) = fun z => a • (G z i * φ z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  calc
    ∫ z in U, (a * f z) * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        a • ∫ z in U, f z * GKEK.spacetimeMomentumPartial φ i z ∂volume := by
      rw [hleftFun, integral_smul]
    _ = -∫ z in U, (a • G z) i * φ z ∂volume := by
      rw [htest φ hφ hφU i, hrightFun, integral_smul]
      simp

private theorem fluxOperations_scaleWeakSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.WeakSubsolutionWithGradient U A B S f G)
    (a : ℝ) (ha : 0 < a) :
    GKEK.WeakSubsolutionWithGradient U A B (fun z => a * S z)
      (fun z => a * f z) (fun z => a • G z) := by
  rcases hweak with ⟨hgrad, hineq⟩
  have hscaleGrad := fluxOperations_scaleWeakMomentumGradient U f G hgrad a
  refine ⟨hscaleGrad, ?_⟩
  intro φ hφ hφU hφnonneg
  have hleftFun : (fun z => (a * f z) * GKEK.kineticTransport φ z) =
      fun z => a • (f z * GKEK.kineticTransport φ z) := by
    funext z
    simp [smul_eq_mul, mul_assoc]
  have hdiffFun :
      (fun z => inner ℝ (A z (a • G z)) (GKEK.gradP φ z)) =
        fun z => a • inner ℝ (A z (G z)) (GKEK.gradP φ z) := by
    funext z
    simp [smul_eq_mul, inner_smul_left]
  have hsourceFun :
      (fun z => (inner ℝ (B z) (a • G z) + a * S z) * φ z) =
        fun z => a • ((inner ℝ (B z) (G z) + S z) * φ z) := by
    funext z
    simp [smul_eq_mul, inner_smul_right]
    ring
  have hleft :
      -∫ z in U, (a * f z) * GKEK.kineticTransport φ z ∂volume =
        a * (-∫ z in U, f z * GKEK.kineticTransport φ z ∂volume) := by
    rw [hleftFun, integral_smul]
    simp [smul_eq_mul]
  have hdiff :
      ∫ z in U, inner ℝ (A z (a • G z)) (GKEK.gradP φ z) ∂volume =
        a * ∫ z in U, inner ℝ (A z (G z)) (GKEK.gradP φ z) ∂volume := by
    rw [hdiffFun, integral_smul]
    simp [smul_eq_mul]
  have hsource :
      ∫ z in U, (inner ℝ (B z) (a • G z) + a * S z) * φ z ∂volume =
        a * ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume := by
    rw [hsourceFun, integral_smul]
    simp [smul_eq_mul]
  rw [hleft, hdiff, hsource]
  have h := mul_le_mul_of_nonneg_left (hineq φ hφ hφU hφnonneg) ha.le
  nlinarith [h]

private theorem fluxOperations_shiftWeakSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.WeakSubsolutionWithGradient U A B S f G)
    (hpair : ∀ G, GKEK.WeakSubsolutionWithGradient U A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) :
    GKEK.WeakSubsolutionWithGradient U A B (fun z => S z + deriv c z.1)
      (fun z => f z + c z.1) G := by
  rcases hweak with ⟨hgrad, hineq⟩
  have hshiftGrad := fluxOperations_shiftWeakMomentumGradient U f G hgrad c hc
  refine ⟨hshiftGrad, ?_⟩
  intro φ hφ hφU hφnonneg
  obtain ⟨hFT, _, hsource⟩ := hpair G ⟨hgrad, hineq⟩ φ hφ hφU
  have htransport := fluxOperations_transportShift_integralOn U c hc φ hφ hφU
  have hcTransportGlobal := (fluxOperations_transportShift_integral c hc φ hφ).1
  have hcTransport : IntegrableOn
      (fun z => c z.1 * GKEK.kineticTransport φ z) U volume :=
    hcTransportGlobal.integrableOn
  have hderivCont : Continuous (fun z : ℝ × GKEK.Phase d => deriv c z.1) :=
    hc.continuous_deriv (by norm_num) |>.comp continuous_fst
  have hderivPhiGlobal := fluxOperations_continuous_mul_compact_integrable
    (fun z : ℝ × GKEK.Phase d => deriv c z.1) φ hderivCont hφ.1.continuous hφ.2
  have hderivPhi : IntegrableOn (fun z => deriv c z.1 * φ z) U volume :=
    hderivPhiGlobal.integrableOn
  have hleftSplit :
      ∫ z in U, (f z + c z.1) * GKEK.kineticTransport φ z ∂volume =
        (∫ z in U, f z * GKEK.kineticTransport φ z ∂volume) +
          ∫ z in U, c z.1 * GKEK.kineticTransport φ z ∂volume := by
    have hfun : (fun z => (f z + c z.1) * GKEK.kineticTransport φ z) =
        fun z => f z * GKEK.kineticTransport φ z +
          c z.1 * GKEK.kineticTransport φ z := by
      funext z
      ring
    rw [hfun]
    exact integral_add hFT hcTransport
  have hsourceSplit :
      ∫ z in U, (inner ℝ (B z) (G z) + (S z + deriv c z.1)) * φ z ∂volume =
        (∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume) +
          ∫ z in U, deriv c z.1 * φ z ∂volume := by
    have hfun :
        (fun z => (inner ℝ (B z) (G z) + (S z + deriv c z.1)) * φ z) =
          fun z => (inner ℝ (B z) (G z) + S z) * φ z + deriv c z.1 * φ z := by
      funext z
      ring
    rw [hfun]
    exact integral_add hsource hderivPhi
  have hleft :
      -∫ z in U, (f z + c z.1) * GKEK.kineticTransport φ z ∂volume =
        (-∫ z in U, f z * GKEK.kineticTransport φ z ∂volume) +
          ∫ z in U, deriv c z.1 * φ z ∂volume := by
    rw [hleftSplit, htransport]
    ring
  rw [hleft, hsourceSplit]
  linarith [hineq φ hφ hφU hφnonneg]

private theorem fluxOperations_enlargeWeakSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d) (S S' f : ℝ × GKEK.Phase d → ℝ)
    (G : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hweak : GKEK.WeakSubsolutionWithGradient U A B S f G)
    (hpair : ∀ G, GKEK.WeakSubsolutionWithGradient U A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume)
    (hS : LocallyIntegrableOn S U volume) (hS' : LocallyIntegrableOn S' U volume)
    (hsource : ∀ᵐ z ∂volume.restrict U, S z ≤ S' z) :
    GKEK.WeakSubsolutionWithGradient U A B S' f G := by
  rcases hweak with ⟨hgrad, hineq⟩
  refine ⟨hgrad, ?_⟩
  intro φ hφ hφU hφnonneg
  obtain ⟨_, _, hOldPair⟩ := hpair G ⟨hgrad, hineq⟩ φ hφ hφU
  have hSφ := fluxOperations_locallyIntegrable_mul_compactContinuous
    U S φ hS hφ.1.continuous hφ.2 hφU
  have hS'φ := fluxOperations_locallyIntegrable_mul_compactContinuous
    U S' φ hS' hφ.1.continuous hφ.2 hφU
  let Dφ : ℝ × GKEK.Phase d → ℝ := fun z => inner ℝ (B z) (G z) * φ z
  have hOldFun : (fun z => (inner ℝ (B z) (G z) + S z) * φ z) =
      fun z => Dφ z + S z * φ z := by
    funext z
    dsimp [Dφ]
    ring
  have hNewFun : (fun z => (inner ℝ (B z) (G z) + S' z) * φ z) =
      fun z => Dφ z + S' z * φ z := by
    funext z
    dsimp [Dφ]
    ring
  have hOldPairDecomp : IntegrableOn (fun z => Dφ z + S z * φ z) U volume := by
    rw [← hOldFun]
    exact hOldPair
  have hDφ : IntegrableOn Dφ U volume := by
    have hsub :
        ((fun z => Dφ z + S z * φ z) - (fun z => S z * φ z)) = Dφ := by
      funext z
      simp only [Pi.sub_apply]
      ring
    have h := hOldPairDecomp.sub hSφ
    rw [hsub] at h
    exact h
  have hNewPair :
      IntegrableOn (fun z => (inner ℝ (B z) (G z) + S' z) * φ z) U volume := by
    rw [hNewFun]
    exact hDφ.add hS'φ
  have hSourceOrder : ∫ z in U, S z * φ z ∂volume ≤
      ∫ z in U, S' z * φ z ∂volume := by
    apply integral_mono_ae hSφ hS'φ
    filter_upwards [hsource] with z hz
    exact mul_le_mul_of_nonneg_right hz (hφnonneg z)
  have hOldIntegral :
      ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume =
        (∫ z in U, Dφ z ∂volume) + ∫ z in U, S z * φ z ∂volume := by
    rw [hOldFun]
    exact integral_add hDφ hSφ
  have hNewIntegral :
      ∫ z in U, (inner ℝ (B z) (G z) + S' z) * φ z ∂volume =
        (∫ z in U, Dφ z ∂volume) + ∫ z in U, S' z * φ z ∂volume := by
    rw [hNewFun]
    exact integral_add hDφ hS'φ
  have hPairOrder :
      ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume ≤
        ∫ z in U, (inner ℝ (B z) (G z) + S' z) * φ z ∂volume := by
    rw [hOldIntegral, hNewIntegral]
    linarith [hSourceOrder]
  have hineqOld := hineq φ hφ hφU hφnonneg
  linarith [hineqOld, hPairOrder]

/-- The change of source under affine operations: shifting, positive scaling, and locally integrable
source enlargement. -/
theorem fluxOperations {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hf : GKEK.IsWeakSubsolution U A B S f)
    (hpair : ∀ G, GKEK.WeakSubsolutionWithGradient U A B S f G →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => f z * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume)
    (c : ℝ → ℝ) (hc : ContDiff ℝ ∞ c) (a : ℝ) (ha : 0 < a)
    (S' : ℝ × GKEK.Phase d → ℝ)
    (hS' : LocallyIntegrableOn S' U volume)
    (hsource : ∀ᵐ z ∂volume.restrict U, S z ≤ S' z) :
    GKEK.IsWeakSubsolution U A B (fun z => S z + deriv c z.1)
      (fun z => f z + c z.1) ∧
    GKEK.IsWeakSubsolution U A B (fun z => a * S z) (fun z => a * f z) ∧
    (LocallyIntegrableOn S U volume → GKEK.IsWeakSubsolution U A B S' f) := by
  obtain ⟨G, hweak⟩ := hf
  have hshift := fluxOperations_shiftWeakSubsolution U A B S f G hweak hpair c hc
  have hscale := fluxOperations_scaleWeakSubsolution U A B S f G hweak a ha
  refine ⟨⟨G, hshift⟩, ⟨fun z => a • G z, hscale⟩, ?_⟩
  intro hS
  exact ⟨G, fluxOperations_enlargeWeakSubsolution U A B S S' f G hweak hpair
    hS hS' hsource⟩


end GKEK.Internal.Regularity

end
