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
# A compact-scale energy bound for mollified gradients
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Convolution ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticGradientLimit_mollifiedEnergy_gradPEqProjection {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => f z.2) (0, x) = GKEK.Phase.p (gradient f x) := by
  ext i
  have hsplit := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
    f hf x 0 (EuclideanSpace.single i 1)
  have hfd : fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) =
      inner ℝ (EuclideanSpace.single i 1)
        (GKEK.gradP (fun z => f z.2) (0, x)) := by
    simpa using hsplit
  calc
    (GKEK.gradP (fun z => f z.2) (0, x)) i =
        inner ℝ (EuclideanSpace.single i 1)
          (GKEK.gradP (fun z => f z.2) (0, x)) := by
            rw [EuclideanSpace.inner_single_left]
            simp
    _ = fderiv ℝ f x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := hfd.symm
    _ = inner ℝ (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) (gradient f x) := by
          rw [real_inner_comm]
          exact inner_gradient_left.symm
    _ = inner ℝ (EuclideanSpace.single i 1) (GKEK.Phase.p (gradient f x)) := by
          change inner ℝ (WithLp.toLp 2 (0, EuclideanSpace.single i 1))
            (gradient f x) = _
          rw [WithLp.prod_inner_apply]
          simp [GKEK.Phase.p]
    _ = (GKEK.Phase.p (gradient f x)) i := by
          rw [EuclideanSpace.inner_single_left]
          simp

set_option linter.style.haveILetI false in
private theorem kineticGradientLimit_mollifiedEnergy_fderivFormula {d : ℕ}
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u) (δ : {δ : ℝ // 0 < δ})
    (x v : GKEK.Phase d) :
    fderiv ℝ (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) x v =
      ∫ y, u y * fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ)
        (x - y) v ∂volume := by
  haveI instCapacityKineticGradientAwayBoundedSMul : IsBoundedSMul ℝ (GKEK.Phase d) :=
    IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le
  haveI instCapacityKineticGradientAwayContinuousSMul : ContinuousSMul ℝ (GKEK.Phase d) :=
    IsBoundedSMul.continuousSMul
  have huLoc : LocallyIntegrable u volume := hu.locallyIntegrable
  have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support
    φ₀ hφ₀ δ
  have hkernelCD : ContDiff ℝ 1 (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) :=
    hkernel.1.1.of_le (by norm_num)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hconv : GKEK.Internal.Cauchy.phaseMollify φ₀ δ u =
      u ⋆[L, volume] GKEK.Internal.Cauchy.phaseMollifier φ₀ δ := by
    funext z
    rfl
  have hderiv := hkernel.1.2.hasFDerivAt_convolution_right L huLoc hkernelCD x
  have hderiv' : HasFDerivAt (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ δ u z)
      ((u ⋆[L.precompR (GKEK.Phase d), volume]
        fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ)) x) x :=
    hderiv.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => (congrFun hconv z).symm)
  rw [hderiv'.fderiv]
  rw [convolution_precompR_apply L huLoc (hkernel.1.2.fderiv ℝ)
    (hkernel.1.1.continuous_fderiv (by norm_num)) x v]
  rfl

private theorem kineticGradientLimit_mollifiedEnergy_fderivBound {d : ℕ}
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (B a δ₀ D : ℝ)
    (huB : ∀ x, |u x| ≤ B)
    (hD : ∀ (δ : {δ : ℝ // 0 < δ}), a ≤ δ.1 → δ.1 < δ₀ → ∀ x,
      ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) x‖ ≤ D)
    (δ : {δ : ℝ // 0 < δ}) (ha : a ≤ δ.1) (hδ₀ : δ.1 < δ₀) :
    ∀ x, ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) x‖ ≤
      |B| * D * (volume (Metric.closedBall (0 : GKEK.Phase d) δ₀)).toReal := by
  intro x
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD δ ha hδ₀ 0)
  have hB0 : 0 ≤ B := (abs_nonneg (u 0)).trans (huB 0)
  let k := GKEK.Internal.Cauchy.phaseMollifier φ₀ δ
  let ball : Set (GKEK.Phase d) := Metric.closedBall x δ₀
  let C : ℝ := |B| * D
  have hC : 0 ≤ C := by positivity
  have hball : IsCompact ball := isCompact_closedBall x δ₀
  have hballMeas : MeasurableSet ball := hball.measurableSet
  have hballFinite : volume ball < (⊤ : ℝ≥0∞) := hball.measure_lt_top
  have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support
    φ₀ hφ₀ δ
  have hksupp : tsupport k ⊆ Metric.closedBall 0 δ.1 := by
    simpa [k] using hkernel.2.1
  have hkd : HasCompactSupport k := hkernel.1.2
  have hkerDerivCont : Continuous (fderiv ℝ k) :=
    hkernel.1.1.continuous_fderiv (by norm_num)
  let e : GKEK.Phase d ≃ₜ GKEK.Phase d :=
    (Homeomorph.neg _).trans (Homeomorph.addRight x)
  have he : (fun y : GKEK.Phase d => x - y) = fun y => e y := by
    funext y
    simp [e, sub_eq_add_neg, add_comm]
  have hderivEvalComp (v : GKEK.Phase d) :
      HasCompactSupport (fun y : GKEK.Phase d => fderiv ℝ k (x-y) v) := by
    have happly : HasCompactSupport (fun z : GKEK.Phase d => fderiv ℝ k z v) :=
      hkd.fderiv_apply ℝ v
    have hcomp := happly.comp_homeomorph e
    convert hcomp using 1
    funext y
    exact congrArg (fun z => fderiv ℝ k z v) (congrFun he y)
  have hderivEvalCont (v : GKEK.Phase d) :
      Continuous (fun y : GKEK.Phase d => fderiv ℝ k (x-y) v) := by
    exact Continuous.clm_apply
      (hkerDerivCont.comp (continuous_const.sub continuous_id)) continuous_const
  have hIntegrandCont (v : GKEK.Phase d) :
      Continuous (fun y : GKEK.Phase d => u y * fderiv ℝ k (x-y) v) := by
    exact hu.mul (hderivEvalCont v)
  have hIntegrandSupp (v : GKEK.Phase d) :
      HasCompactSupport (fun y : GKEK.Phase d => u y * fderiv ℝ k (x-y) v) := by
    exact (hderivEvalComp v).mul_left
  have hderivNorm (y : GKEK.Phase d) (v : GKEK.Phase d) :
      ‖fderiv ℝ k (x-y) v‖ ≤ D * ‖v‖ := by
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (hD δ ha hδ₀ (x-y)) (norm_nonneg v))
  have hBbound (y : GKEK.Phase d) : |u y| ≤ |B| := by
    rw [abs_of_nonneg hB0]
    exact huB y
  have hpoint (v : GKEK.Phase d) : ∀ y,
      ‖u y * fderiv ℝ k (x-y) v‖ ≤ ball.indicator (fun _ => C * ‖v‖) y := by
    intro y
    by_cases hy : y ∈ ball
    · rw [Set.indicator_of_mem hy]
      calc
        ‖u y * fderiv ℝ k (x-y) v‖ = |u y| * ‖fderiv ℝ k (x-y) v‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |B| * (D * ‖v‖) := mul_le_mul (hBbound y) (hderivNorm y v)
          (norm_nonneg _) (abs_nonneg _)
        _ = C * ‖v‖ := by simp [C, mul_assoc]
    · have hdistLarge : δ₀ < dist y x := by
        have hnot : ¬ dist y x ≤ δ₀ := by
          simpa [ball, Metric.mem_closedBall] using hy
        exact lt_of_not_ge hnot
      have hnotKernel : x-y ∉ tsupport k := by
        intro hyk
        have hdistSmall : dist y x ≤ δ.1 := by
          have hmem := hksupp hyk
          calc
            dist y x = ‖x-y‖ := by rw [dist_eq_norm, norm_sub_rev]
            _ = dist (x-y) 0 := by rw [dist_eq_norm]; simp
            _ ≤ δ.1 := Metric.mem_closedBall.mp hmem
        exact (not_lt_of_ge hdistLarge.le) (hdistSmall.trans_lt hδ₀)
      have hzero : fderiv ℝ k (x-y) = 0 := fderiv_of_notMem_tsupport ℝ hnotKernel
      simp [hzero, hy]
  have hbound (v : GKEK.Phase d) :
      ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) x v‖ ≤
        C * ‖v‖ * (volume ball).toReal := by
    have hgInt : Integrable (fun y : GKEK.Phase d => u y * fderiv ℝ k (x-y) v) volume :=
      (hIntegrandCont v).integrable_of_hasCompactSupport (hIntegrandSupp v)
    have hpoint' : ∀ᵐ y ∂volume,
        ‖u y * fderiv ℝ k (x-y) v‖ ≤ ball.indicator (fun _ => C * ‖v‖) y :=
      Filter.Eventually.of_forall (hpoint v)
    have hmajor' : Integrable (ball.indicator (fun _ : GKEK.Phase d => C * ‖v‖)) volume := by
      apply (integrable_indicator_iff hballMeas).2
      exact integrableOn_const (ne_of_lt hballFinite) (by finiteness)
    have hnormInt := norm_integral_le_of_norm_le hmajor' hpoint'
    have hformula := kineticGradientLimit_mollifiedEnergy_fderivFormula
      φ₀ hφ₀ u hu δ x v
    rw [hformula]
    calc
      _ ≤ ∫ y, ball.indicator (fun _ : GKEK.Phase d => C * ‖v‖) y ∂volume := hnormInt
      _ = C * ‖v‖ * (volume ball).toReal := by
        rw [MeasureTheory.integral_indicator_const (C * ‖v‖) hballMeas]
        rw [Measure.real_def]
        simp only [smul_eq_mul]
        ring
  have hboundOp : ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) x‖ ≤
      C * (volume ball).toReal := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    calc
      ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) x v‖ ≤
          C * ‖v‖ * (volume ball).toReal := hbound v
      _ = (C * (volume ball).toReal) * ‖v‖ := by ring
  have htranslate : volume ball = volume (Metric.closedBall (0 : GKEK.Phase d) δ₀) := by
    let T : GKEK.Phase d → GKEK.Phase d := fun y => y + x
    have hT : MeasurePreserving T volume volume := measurePreserving_add_right volume x
    have hpre : T ⁻¹' ball = Metric.closedBall (0 : GKEK.Phase d) δ₀ := by
      ext y
      simp [T, ball, Metric.mem_closedBall, dist_eq_norm]
    calc
      volume ball = (volume.map T) ball := by rw [hT.map_eq]
      _ = volume (T ⁻¹' ball) := by rw [Measure.map_apply hT.measurable hballMeas]
      _ = volume (Metric.closedBall (0 : GKEK.Phase d) δ₀) := by rw [hpre]
  have hfinal : ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) x‖ ≤
      |B| * D * (volume (Metric.closedBall (0 : GKEK.Phase d) δ₀)).toReal := by
    rw [htranslate] at hboundOp
    simpa [C, mul_assoc] using hboundOp
  exact hfinal

/-- The strong gradient limit step in the proof of Lemma (ca:lem:kinetic-energy): a uniform kernel
derivative bound gives a local squared gradient bound for every mollification scale in the stated
interval. -/
theorem kineticGradientLimit_mollifiedEnergyAwayFromZero {d : ℕ}
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u) (B : ℝ)
    (huB : ∀ x, |u x| ≤ B) (a δ₀ D : ℝ)
    (hD : ∀ (δ : {δ : ℝ // 0 < δ}), a ≤ δ.1 → δ.1 < δ₀ → ∀ x,
      ‖fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) x‖ ≤ D)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ (δ : {δ : ℝ // 0 < δ}), a ≤ δ.1 → δ.1 < δ₀ →
      (∫ x in K,
        ‖GKEK.gradP
          (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ δ u z.2) (0, x)‖ ^ 2
        ∂volume) ≤ M := by
  let R : ℝ := (volume (Metric.closedBall (0 : GKEK.Phase d) δ₀)).toReal
  let C : ℝ := |B| * D * R
  let M : ℝ := (volume.restrict K).real Set.univ * C ^ 2
  refine ⟨M, ?_⟩
  intro δ ha hδ₀
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD δ ha hδ₀ 0)
  have hB0 : 0 ≤ B := (abs_nonneg (u 0)).trans (huB 0)
  have hR0 : 0 ≤ R := ENNReal.toReal_nonneg
  have hC0 : 0 ≤ C := by positivity
  let f : GKEK.Phase d → ℝ := GKEK.Internal.Cauchy.phaseMollify φ₀ δ u
  have hf : ContDiff ℝ 1 f := by
    have hkernel := GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support
      φ₀ hφ₀ δ
    have huLoc : LocallyIntegrable u volume := hu.locallyIntegrable
    let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    have hconv : f = u ⋆[L, volume] GKEK.Internal.Cauchy.phaseMollifier φ₀ δ := by
      funext x
      rfl
    rw [hconv]
    exact hkernel.1.2.contDiff_convolution_right L huLoc (hkernel.1.1.of_le (by norm_num))
  have hgradient : Continuous (gradient f) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘ fderiv ℝ f)
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hf.continuous_fderiv (by norm_num))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘
      WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  let G : GKEK.Phase d → GKEK.Pos d :=
    fun x => GKEK.gradP (fun z => f z.2) (0, x)
  have hG : Continuous G := by
    have heq : G = fun x => GKEK.Phase.p (gradient f x) := by
      funext x
      exact kineticGradientLimit_mollifiedEnergy_gradPEqProjection f hf x
    rw [heq]
    exact hp.comp hgradient
  have hgradBound : ∀ x, ‖G x‖ ≤ C := by
    intro x
    have hfd := kineticGradientLimit_mollifiedEnergy_fderivBound
      φ₀ hφ₀ u hu B a δ₀ D huB hD δ ha hδ₀ x
    calc
      ‖G x‖ = ‖GKEK.Phase.p (gradient f x)‖ := by
        change ‖GKEK.gradP (fun z => f z.2) (0, x)‖ = _
        rw [kineticGradientLimit_mollifiedEnergy_gradPEqProjection f hf x]
      _ ≤ ‖gradient f x‖ := WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (x := gradient f x)
      _ = ‖fderiv ℝ f x‖ := by
        rw [gradient]
        exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.norm_map _
      _ ≤ C := by simpa [f, C, R, mul_assoc] using hfd
  have hgradSqInt : IntegrableOn (fun x => ‖G x‖ ^ 2) K volume :=
    (hG.continuousOn.norm.pow 2).integrableOn_compact hK
  let instCapacityKineticEnergyAwayFromZeroFiniteMeasure :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hconstInt : Integrable (fun _ : GKEK.Phase d => C ^ 2) (volume.restrict K) :=
    integrable_const _
  have hpoint : ∀ᵐ x ∂(volume.restrict K), ‖G x‖ ^ 2 ≤ C ^ 2 := by
    filter_upwards with x
    have hnorm := hgradBound x
    have hnorm0 : 0 ≤ ‖G x‖ := norm_nonneg _
    nlinarith
  have hboundIntegral :
      (∫ x in K, ‖G x‖ ^ 2 ∂volume) ≤
        (∫ x, C ^ 2 ∂(volume.restrict K)) := by
    exact integral_mono_ae hgradSqInt hconstInt hpoint
  have hconstIntegral : (∫ x, C ^ 2 ∂(volume.restrict K)) = M := by
    simp [M, integral_const, smul_eq_mul]
  change (∫ x in K, ‖G x‖ ^ 2 ∂volume) ≤ M
  exact hboundIntegral.trans_eq hconstIntegral

end GKEK.Internal.Capacity
