/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Linear drift commutator estimates
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution Pointwise

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private instance instCauchyKineticCommutatorFactTwoLe : Fact (1 ≤ (2 : ℝ≥0∞)) :=
  ⟨by norm_num⟩

private instance instCauchyKineticCommutatorPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (Phase d) where
  continuous_smul := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change Continuous (e.symm ∘ fun z : ℝ × Phase d => z.1 • e z.2)
    apply e.symm.continuous.comp
    exact continuous_smul.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))

private instance instCauchyKineticCommutatorVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

/-- The linear drift commutes with scalar multiplication (equation (ca:eq:kinetic-commutator)). -/
private theorem linearDrift_smul (direction : GKEK.KineticOperatorDirection) (γ c : ℝ)
    (x : Phase d) :
    linearDrift direction γ (c • x) = c • linearDrift direction γ x := by
  cases direction <;> simp only [linearDrift, GKEK.Phase.p, GKEK.Phase.mk]
  all_goals rw [← WithLp.toLp_smul]
  all_goals apply congrArg (WithLp.toLp 2)
  all_goals ext <;> simp [smul_smul, mul_comm, mul_assoc]

private theorem linearDrift_sub (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (x y : Phase d) :
    linearDrift direction γ x - linearDrift direction γ y =
      linearDrift direction γ (x-y) := by
  cases direction <;> simp only [linearDrift, GKEK.Phase.p, GKEK.Phase.mk]
  all_goals rw [← WithLp.toLp_sub]
  all_goals apply congrArg (WithLp.toLp 2)
  all_goals ext <;> simp <;> ring

/-- The gradient of the rescaled phase mollifier has the expected inverse-scale factor (equation
(ca:eq:kinetic-commutator)). -/
private theorem gradient_phaseMollifier (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    gradient (fun y : Phase d => phaseMollifier φ δ y) x =
      (δ.1⁻¹) ^ (2 * d) • ((δ.1⁻¹) • gradient φ ((δ.1⁻¹) • x)) := by
  have hcomp : DifferentiableAt ℝ (fun y : Phase d => φ ((δ.1⁻¹) • y)) x := by
    have hφd : DifferentiableAt ℝ φ ((δ.1⁻¹) • x) :=
      (hφ.1.1.contDiffAt).differentiableAt (by simp)
    exact hφd.comp x (by fun_prop)
  change (InnerProductSpace.toDual ℝ (Phase d)).symm
      (fderiv ℝ ((δ.1⁻¹) ^ (2 * d) • (fun y : Phase d => φ ((δ.1⁻¹) • y))) x) = _
  rw [fderiv_const_smul hcomp _, fderiv_comp_smul]
  simp only [map_smul, gradient]


/-- The rescaled mollifier remains supported in its phase ball (equation
(ca:eq:kinetic-commutator)). -/
private theorem phaseMollifier_tsupport_subset (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
  have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
  have hsupport : tsupport (fun y : Phase d => φ (a • y)) ⊆
      (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hcomp
  intro x hx
  have hx' : a • x ∈ tsupport φ := hsupport
    (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
  have hnorm : ‖a • x‖ ≤ 1 := by
    have := Metric.mem_closedBall.mp (hφ.2.2.2.1 hx')
    simpa only [dist_zero_right] using this
  have ha : 0 < a := by simp [a, δ.2]
  have hnorm' : a * ‖x‖ ≤ 1 := by
    simpa [norm_smul, abs_of_pos ha] using hnorm
  have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
    simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
  have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
  have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)

/-- The commutator kernel scales homogeneously with the mollifier (equation
(ca:eq:kinetic-commutator)). -/
theorem commutatorKernel_scale (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    commutatorKernel direction γ φ δ x =
      (δ.1⁻¹) ^ (2 * d) *
        commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ ((δ.1⁻¹) • x) := by
  unfold commutatorKernel
  rw [gradient_phaseMollifier φ hφ δ x]
  have hfun : (fun y : Phase d => phaseMollifier φ ⟨1, zero_lt_one⟩ y) = φ := by
    funext y
    simp [phaseMollifier]
  rw [hfun]
  simp only [phaseMollifier]
  unfold linearDriftDerivative
  rw [linearDrift_smul]
  simp only [inv_one, one_pow, one_smul]
  simp only [inner_smul_right, inner_smul_left, starRingEnd_apply, star_trivial]
  ring

private theorem commutatorKernel_tsupport_subset (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    tsupport (commutatorKernel direction γ φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  have hphase := phaseMollifier_tsupport_subset φ hφ δ
  change closure (Function.support (commutatorKernel direction γ φ δ)) ⊆ _
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hxball
  have hnot : x ∉ tsupport (phaseMollifier φ δ) := fun hx' => hxball (hphase hx')
  have hmoll : phaseMollifier φ δ x = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hnot).eq_of_nhds
  have hfd : fderiv ℝ (phaseMollifier φ δ) x = 0 :=
    fderiv_of_notMem_tsupport ℝ hnot
  have hgrad : gradient (phaseMollifier φ δ) x = 0 := by
    simp only [gradient, hfd, map_zero]
  have hkernel : commutatorKernel direction γ φ δ x = 0 := by
    simp [commutatorKernel, linearDriftDerivative, hgrad, hmoll]
  exact (Function.mem_support.mp hx) hkernel


private theorem phaseFinrank (d : ℕ) : Module.finrank ℝ (Phase d) = 2 * d := by
  calc
    Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
    _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
    _ = 2 * d := by simp [Pos, two_mul]

private theorem phaseMollifier_contDiff (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem phaseMollifier_hasCompactSupport (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    HasCompactSupport (phaseMollifier φ δ) := by
  apply (ProperSpace.isCompact_closedBall 0 δ.1).of_isClosed_subset (isClosed_tsupport _)
  exact phaseMollifier_tsupport_subset φ hφ δ

private theorem continuous_gradient_of_contDiff (f : Phase d → ℝ)
    (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) := by
  change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ f)
  exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
    (hf.continuous_fderiv (by simp))

private theorem linearDrift_continuous (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) : Continuous (linearDrift direction γ : Phase d → Phase d) := by
  have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hpγ : Continuous (fun x : Phase d => (-γ) • x.p) := hp.const_smul (-γ)
  cases direction with
  | forward =>
      change Continuous (fun x : Phase d => Phase.mk x.p ((-γ) • x.p))
      exact hmk.comp (hp.prodMk hpγ)
  | adjoint =>
      change Continuous (fun x : Phase d => Phase.mk (-x.p) ((-γ) • x.p))
      exact hmk.comp (hp.neg.prodMk hpγ)

private theorem commutatorKernel_continuous (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) : Continuous (commutatorKernel direction γ φ δ) := by
  have hφδ := phaseMollifier_contDiff φ hφ δ
  have hgrad := continuous_gradient_of_contDiff _ hφδ
  have hdrift := linearDrift_continuous (d := d) direction γ
  unfold commutatorKernel linearDriftDerivative
  fun_prop

private theorem commutatorKernel_hasCompactSupport
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    HasCompactSupport (commutatorKernel direction γ φ δ) := by
  apply (ProperSpace.isCompact_closedBall 0 δ.1).of_isClosed_subset
    (isClosed_tsupport _)
  exact commutatorKernel_tsupport_subset direction γ φ hφ δ

private noncomputable def kineticCommutatorPhaseBasis :
    OrthonormalBasis (Fin d ⊕ Fin d) ℝ (Phase d) :=
  (EuclideanSpace.basisFun (Fin d) ℝ).prod (EuclideanSpace.basisFun (Fin d) ℝ)

private theorem kineticCommutatorPhaseBasis_inl (i : Fin d) :
    kineticCommutatorPhaseBasis (d := d) (Sum.inl i) =
      Phase.mk (EuclideanSpace.single i 1) 0 := by
  simp [kineticCommutatorPhaseBasis, OrthonormalBasis.prod_apply,
    EuclideanSpace.basisFun_apply, Phase.mk]

private theorem kineticCommutatorPhaseBasis_inr (i : Fin d) :
    kineticCommutatorPhaseBasis (d := d) (Sum.inr i) =
      Phase.mk 0 (EuclideanSpace.single i 1) := by
  simp [kineticCommutatorPhaseBasis, OrthonormalBasis.prod_apply,
    EuclideanSpace.basisFun_apply, Phase.mk]

private theorem kineticCommutatorDriftCoeffQ
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (x : Phase d) (i : Fin d) :
    inner ℝ (linearDrift direction γ x)
      (kineticCommutatorPhaseBasis (d := d) (Sum.inl i)) =
        (if direction = .forward then x.p i else -x.p i) := by
  cases direction <;> simp [linearDrift, kineticCommutatorPhaseBasis_inl,
    Phase.mk, WithLp.prod_inner_apply, EuclideanSpace.single, PiLp.inner_apply]

private theorem kineticCommutatorDriftCoeffP
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (x : Phase d) (i : Fin d) :
    inner ℝ (linearDrift direction γ x)
      (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) = -γ * x.p i := by
  cases direction <;> simp [linearDrift, kineticCommutatorPhaseBasis_inr,
    Phase.mk, WithLp.prod_inner_apply, EuclideanSpace.single, PiLp.inner_apply]

private theorem kineticCommutatorPcoordFDeriv (i : Fin d) (x v : Phase d) :
    fderiv ℝ (fun y : Phase d => y.p i) x v =
      (EuclideanSpace.proj i) ((WithLp.sndL 2 ℝ (Pos d) (Pos d)) v) := by
  let P : Phase d →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ (Pos d) (Pos d))
  have hfun : (fun y : Phase d => y.p i) = P := by
    funext y
    rfl
  rw [hfun, P.isBoundedLinearMap.fderiv]
  rfl

private theorem kineticCommutatorPcoordDifferentiable (i : Fin d) (x : Phase d) :
    DifferentiableAt ℝ (fun y : Phase d => y.p i) x := by
  let P : Phase d →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ (Pos d) (Pos d))
  have hfun : (fun y : Phase d => y.p i) = P := by
    funext y
    rfl
  rw [hfun]
  exact P.differentiableAt

private theorem kineticCommutatorPcoordDerivBasis (x : Phase d) (i : Fin d) :
    fderiv ℝ (fun y : Phase d => y.p i) x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inl i)) = 0 ∧
      fderiv ℝ (fun y : Phase d => y.p i) x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) = 1 := by
  rw [kineticCommutatorPcoordFDeriv, kineticCommutatorPcoordFDeriv,
    kineticCommutatorPhaseBasis_inl, kineticCommutatorPhaseBasis_inr]
  simp [Phase.mk, WithLp.sndL_apply, PiLp.proj_apply, EuclideanSpace.single]

private theorem kineticCommutatorPcoordIBP (i : Fin d) (φ : Phase d → ℝ)
    (hφ : IsPhaseTest φ) (v : Phase d) (c : ℝ)
    (hc : ∀ x, fderiv ℝ (fun y : Phase d => y.p i) x v = c) :
    ∫ x, x.p i * fderiv ℝ φ x v ∂volume = -c * ∫ x, φ x ∂volume := by
  have hpcont : Continuous (fun x : Phase d => x.p i) := by
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
      exact WithLp.continuous_snd 2 (Pos d) (Pos d)
    exact (EuclideanSpace.proj i).continuous.comp hp
  have hgradcont : Continuous (fun x : Phase d => fderiv ℝ φ x v) :=
    (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hderivcomp : HasCompactSupport (fun x : Phase d => fderiv ℝ φ x v) :=
    hφ.2.fderiv_apply (𝕜 := ℝ) v
  have h₁ : Integrable (fun x : Phase d =>
      fderiv ℝ (fun y : Phase d => y.p i) x v * φ x) volume := by
    have heq : (fun x : Phase d =>
        fderiv ℝ (fun y : Phase d => y.p i) x v * φ x) = fun x => c * φ x := by
      funext x
      rw [hc]
    rw [heq]
    exact (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2).const_mul c
  have h₂ : Integrable (fun x : Phase d => x.p i * fderiv ℝ φ x v) volume :=
    (hpcont.mul hgradcont).integrable_of_hasCompactSupport hderivcomp.mul_left
  have h₃ : Integrable (fun x : Phase d => x.p i * φ x) volume :=
    (hpcont.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.mul_left
  have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun x : Phase d => x.p i) (g := φ) (v := v) (μ := volume)
    h₁ h₂ h₃ (by intro x hx; exact kineticCommutatorPcoordDifferentiable i x)
    (by intro x hx; exact hφ.1.differentiable (by norm_num) x)
  calc
    ∫ x, x.p i * fderiv ℝ φ x v ∂volume =
        -∫ x, fderiv ℝ (fun y : Phase d => y.p i) x v * φ x ∂volume := hparts
    _ = -∫ x, c * φ x ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with x
      rw [hc]
    _ = -c * ∫ x, φ x ∂volume := by rw [integral_const_mul]; ring

private theorem kineticCommutatorInnerGradientSum
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (x : Phase d) :
    inner ℝ (linearDrift direction γ x) (gradient φ x) =
      (∑ i : Fin d, (if direction = .forward then x.p i else -x.p i) *
        fderiv ℝ φ x (kineticCommutatorPhaseBasis (d := d) (Sum.inl i))) +
      ∑ i : Fin d, (-γ * x.p i) *
        fderiv ℝ φ x (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) := by
  have hsum := (kineticCommutatorPhaseBasis (d := d)).sum_inner_mul_inner
    (linearDrift direction γ x) (gradient φ x)
  rw [← hsum]
  have hgrad (i : Fin d ⊕ Fin d) :
      inner ℝ (kineticCommutatorPhaseBasis (d := d) i) (gradient φ x) =
        fderiv ℝ φ x (kineticCommutatorPhaseBasis (d := d) i) := by
    rw [real_inner_comm]
    exact inner_gradient_left
  simp_rw [hgrad]
  rw [Fintype.sum_sum_type]
  simp_rw [kineticCommutatorDriftCoeffQ, kineticCommutatorDriftCoeffP]

private theorem kineticCommutatorPcoordDerivativeTermIntegrable
    (i : Fin d) (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) (v : Phase d) (c : ℝ) :
    Integrable (fun x : Phase d => (c * x.p i) * fderiv ℝ φ x v) volume := by
  have hpcont : Continuous (fun x : Phase d => x.p i) := by
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
      exact WithLp.continuous_snd 2 (Pos d) (Pos d)
    exact (EuclideanSpace.proj i).continuous.comp hp
  have hderivcont : Continuous (fun x : Phase d => fderiv ℝ φ x v) :=
    (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  exact ((continuous_const.mul hpcont).mul hderivcont).integrable_of_hasCompactSupport
    ((hφ.2.fderiv_apply (𝕜 := ℝ) v).mul_left)

private theorem kineticCommutatorDriftGradientIntegral
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    ∫ x, inner ℝ (linearDrift direction γ x) (gradient φ x) ∂volume =
      γ * (d : ℝ) * ∫ x, φ x ∂volume := by
  let c : ℝ := if direction = .forward then 1 else -1
  have hqterm (i : Fin d) : Integrable
      (fun x : Phase d => (c * x.p i) *
        fderiv ℝ φ x (kineticCommutatorPhaseBasis (d := d) (Sum.inl i))) volume :=
    kineticCommutatorPcoordDerivativeTermIntegrable i φ hφ _ c
  have hpterm (i : Fin d) : Integrable
      (fun x : Phase d => (-γ * x.p i) *
        fderiv ℝ φ x (kineticCommutatorPhaseBasis (d := d) (Sum.inr i))) volume :=
    kineticCommutatorPcoordDerivativeTermIntegrable i φ hφ _ (-γ)
  have hqsum : Integrable
      (fun x : Phase d => ∑ i : Fin d, (c * x.p i) *
        fderiv ℝ φ x (kineticCommutatorPhaseBasis (d := d) (Sum.inl i))) volume :=
    integrable_finsetSum Finset.univ (fun i hi => hqterm i)
  have hpsum : Integrable
      (fun x : Phase d => ∑ i : Fin d, (-γ * x.p i) *
        fderiv ℝ φ x (kineticCommutatorPhaseBasis (d := d) (Sum.inr i))) volume :=
    integrable_finsetSum Finset.univ (fun i hi => hpterm i)
  have hqzero (i : Fin d) :
      ∫ x, (c * x.p i) * fderiv ℝ φ x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inl i)) ∂volume = 0 := by
    have hc : ∀ x, fderiv ℝ (fun y : Phase d => y.p i) x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inl i)) = 0 :=
      fun x => (kineticCommutatorPcoordDerivBasis x i).1
    have hparts := kineticCommutatorPcoordIBP i φ hφ
      (kineticCommutatorPhaseBasis (d := d) (Sum.inl i)) 0 hc
    have hbase : ∫ x, x.p i * fderiv ℝ φ x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inl i)) ∂volume = 0 := by
      simpa using hparts
    calc
      _ = c * ∫ x, x.p i * fderiv ℝ φ x
          (kineticCommutatorPhaseBasis (d := d) (Sum.inl i)) ∂volume := by
        rw [show (fun x : Phase d => (c * x.p i) * fderiv ℝ φ x
          (kineticCommutatorPhaseBasis (d := d) (Sum.inl i))) =
          fun x => c * (x.p i * fderiv ℝ φ x
            (kineticCommutatorPhaseBasis (d := d) (Sum.inl i))) by
              funext x; ring, integral_const_mul]
      _ = 0 := by rw [hbase]; simp
  have hpvalue (i : Fin d) :
      ∫ x, (-γ * x.p i) * fderiv ℝ φ x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) ∂volume =
        γ * ∫ x, φ x ∂volume := by
    have hc : ∀ x, fderiv ℝ (fun y : Phase d => y.p i) x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) = 1 :=
      fun x => (kineticCommutatorPcoordDerivBasis x i).2
    have hparts := kineticCommutatorPcoordIBP i φ hφ
      (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) 1 hc
    calc
      _ = (-γ) * ∫ x, x.p i * fderiv ℝ φ x
          (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) ∂volume := by
        rw [show (fun x : Phase d => (-γ * x.p i) * fderiv ℝ φ x
          (kineticCommutatorPhaseBasis (d := d) (Sum.inr i))) =
          fun x => (-γ) * (x.p i * fderiv ℝ φ x
            (kineticCommutatorPhaseBasis (d := d) (Sum.inr i))) by
              funext x; ring, integral_const_mul]
      _ = γ * ∫ x, φ x ∂volume := by rw [hparts]; ring
  have hpoint (x : Phase d) : inner ℝ (linearDrift direction γ x) (gradient φ x) =
      (∑ i : Fin d, (c * x.p i) * fderiv ℝ φ x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inl i))) +
      ∑ i : Fin d, (-γ * x.p i) * fderiv ℝ φ x
        (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) := by
    have hsum := kineticCommutatorInnerGradientSum direction γ φ x
    cases direction <;> simpa [c] using hsum
  calc
    ∫ x, inner ℝ (linearDrift direction γ x) (gradient φ x) ∂volume =
        ∫ x, (∑ i : Fin d, (c * x.p i) * fderiv ℝ φ x
            (kineticCommutatorPhaseBasis (d := d) (Sum.inl i))) +
          ∑ i : Fin d, (-γ * x.p i) * fderiv ℝ φ x
            (kineticCommutatorPhaseBasis (d := d) (Sum.inr i)) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ hpoint
    _ = _ := by
      rw [integral_add hqsum hpsum,
        integral_finsetSum Finset.univ (fun i hi => hqterm i),
        integral_finsetSum Finset.univ (fun i hi => hpterm i)]
      simp_rw [hqzero, hpvalue]
      simp [Finset.sum_const, Fintype.card_fin, mul_assoc]
      ring

private theorem kineticCommutatorGradientIntegrable
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    Integrable (fun x => inner ℝ (linearDrift direction γ x) (gradient φ x)) volume := by
  have hgrad : Continuous (gradient φ) := continuous_gradient_of_contDiff φ hφ.1
  have hdrift := linearDrift_continuous (d := d) direction γ
  have hcont : Continuous (fun x => inner ℝ (linearDrift direction γ x) (gradient φ x)) :=
    hdrift.inner hgrad
  have hcomp : HasCompactSupport
      (fun x => inner ℝ (linearDrift direction γ x) (gradient φ x)) := by
    apply hφ.2.isCompact.of_isClosed_subset (isClosed_tsupport _)
    change closure (Function.support
      (fun x => inner ℝ (linearDrift direction γ x) (gradient φ x))) ⊆ tsupport φ
    apply closure_minimal _ hφ.2.isClosed
    intro x hx
    by_contra hnot
    have hfd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
    have hg : gradient φ x = 0 := by simp [gradient, hfd]
    have hzero : inner ℝ (linearDrift direction γ x) (gradient φ x) = 0 := by simp [hg]
    exact (Function.mem_support.mp hx) hzero
  exact hcont.integrable_of_hasCompactSupport hcomp

private theorem kineticCommutatorGradient_hasCompactSupport
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    HasCompactSupport (fun x => inner ℝ (linearDrift direction γ x) (gradient φ x)) := by
  change IsCompact (tsupport _)
  apply hφ.2.isCompact.of_isClosed_subset (isClosed_tsupport _)
  change closure (Function.support
    (fun x => inner ℝ (linearDrift direction γ x) (gradient φ x))) ⊆ tsupport φ
  apply closure_minimal _ hφ.2.isClosed
  intro x hx
  by_contra hnot
  have hfd : fderiv ℝ φ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
  have hg : gradient φ x = 0 := by simp [gradient, hfd]
  exact (Function.mem_support.mp hx) (by simp [hg])

private theorem kineticCommutatorGradientProduct
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (f g : Phase d → ℝ) (hf : ∀ x, DifferentiableAt ℝ f x)
    (hg : ∀ x, DifferentiableAt ℝ g x) (x : Phase d) :
    inner ℝ (linearDrift direction γ x) (gradient (fun y => f y * g y) x) =
      f x * inner ℝ (linearDrift direction γ x) (gradient g x) +
      g x * inner ℝ (linearDrift direction γ x) (gradient f x) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply]
  change f x * fderiv ℝ g x (linearDrift direction γ x) +
      g x * fderiv ℝ f x (linearDrift direction γ x) = _
  simp [inner_gradient_right]

private theorem kineticCommutatorDriftTestIBP
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (ψ u : Phase d → ℝ) (hψ : IsPhaseTest ψ) (hu : ContDiff ℝ ∞ u) :
    ∫ x, ψ x * inner ℝ (linearDrift direction γ x) (gradient u x) ∂volume =
      -∫ x, u x * (inner ℝ (linearDrift direction γ x) (gradient ψ x) -
        γ * (d : ℝ) * ψ x) ∂volume := by
  have hψu : IsPhaseTest (fun x => ψ x * u x) :=
    ⟨hψ.1.mul hu, hψ.2.mul_right⟩
  have hψgrad := kineticCommutatorGradient_hasCompactSupport direction γ ψ hψ
  have hucont : Continuous u := hu.continuous
  have hψbgrad : Continuous (fun x =>
      ψ x * inner ℝ (linearDrift direction γ x) (gradient u x)) := by
    have hb := linearDrift_continuous (d := d) direction γ
    have hgu := continuous_gradient_of_contDiff u hu
    exact hψ.1.continuous.mul (hb.inner hgu)
  have hψbgradInt : Integrable (fun x =>
      ψ x * inner ℝ (linearDrift direction γ x) (gradient u x)) volume :=
    hψbgrad.integrable_of_hasCompactSupport hψ.2.mul_right
  have hugradψ : Continuous (fun x =>
      u x * inner ℝ (linearDrift direction γ x) (gradient ψ x)) := by
    have hb := linearDrift_continuous (d := d) direction γ
    have hgp := continuous_gradient_of_contDiff ψ hψ.1
    exact hucont.mul (hb.inner hgp)
  have hugradψInt : Integrable (fun x =>
      u x * inner ℝ (linearDrift direction γ x) (gradient ψ x)) volume :=
    hugradψ.integrable_of_hasCompactSupport (hψgrad.mul_left)
  have hproductInt : Integrable (fun x => ψ x * u x) volume :=
    hψ.1.continuous.mul hucont |>.integrable_of_hasCompactSupport hψu.2
  have hpoint (x : Phase d) :
      inner ℝ (linearDrift direction γ x) (gradient (fun y => ψ y * u y) x) =
        ψ x * inner ℝ (linearDrift direction γ x) (gradient u x) +
          u x * inner ℝ (linearDrift direction γ x) (gradient ψ x) :=
    kineticCommutatorGradientProduct direction γ ψ u
      (fun x => hψ.1.differentiable (by norm_num) x)
      (fun x => hu.differentiable (by norm_num) x) x
  have hdivint := kineticCommutatorGradientIntegrable direction γ (fun x => ψ x * u x) hψu
  calc
    ∫ x, ψ x * inner ℝ (linearDrift direction γ x) (gradient u x) ∂volume =
        ∫ x, inner ℝ (linearDrift direction γ x) (gradient (fun y => ψ y * u y) x) -
          u x * inner ℝ (linearDrift direction γ x) (gradient ψ x) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by
        change ψ x * inner ℝ (linearDrift direction γ x) (gradient u x) =
          inner ℝ (linearDrift direction γ x) (gradient (fun y => ψ y * u y) x) -
            u x * inner ℝ (linearDrift direction γ x) (gradient ψ x)
        rw [hpoint x]
        ring
    _ = γ * (d : ℝ) * ∫ x, ψ x * u x ∂volume -
          ∫ x, u x * inner ℝ (linearDrift direction γ x) (gradient ψ x) ∂volume := by
      rw [integral_sub hdivint hugradψInt,
        kineticCommutatorDriftGradientIntegral direction γ _ hψu]
    _ = -∫ x, u x * (inner ℝ (linearDrift direction γ x) (gradient ψ x) -
          γ * (d : ℝ) * ψ x) ∂volume := by
      have hterm :
          ∫ x, u x * (γ * (d : ℝ) * ψ x) ∂volume =
            γ * (d : ℝ) * ∫ x, ψ x * u x ∂volume := by
        calc
          ∫ x, u x * (γ * (d : ℝ) * ψ x) ∂volume =
              ∫ x, γ * (d : ℝ) * (ψ x * u x) ∂volume := by
            apply integral_congr_ae
            exact ae_of_all _ fun x => by ring
          _ = γ * (d : ℝ) * ∫ x, ψ x * u x ∂volume := integral_const_mul _ _
      have hotherInt : Integrable (fun x => u x * (γ * (d : ℝ) * ψ x)) volume := by
        exact (hproductInt.const_mul (γ * (d : ℝ))).congr
          (ae_of_all _ fun x => by ring)
      have hsub :
          ∫ x, u x * (inner ℝ (linearDrift direction γ x) (gradient ψ x) -
            γ * (d : ℝ) * ψ x) ∂volume =
            ∫ x, u x * inner ℝ (linearDrift direction γ x) (gradient ψ x) ∂volume -
              γ * (d : ℝ) * ∫ x, ψ x * u x ∂volume := by
        calc
          _ = ∫ x, u x * inner ℝ (linearDrift direction γ x) (gradient ψ x) -
                u x * (γ * (d : ℝ) * ψ x) ∂volume := by
            apply integral_congr_ae
            exact ae_of_all _ fun x => by ring
          _ = ∫ x, u x * inner ℝ (linearDrift direction γ x) (gradient ψ x) ∂volume -
                ∫ x, u x * (γ * (d : ℝ) * ψ x) ∂volume :=
            integral_sub hugradψInt hotherInt
          _ = _ := by rw [hterm]
      rw [hsub]
      ring

private theorem commutatorKernel_meanZero_unit (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseTest φ) :
    ∫ x, commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x ∂volume = 0 := by
  have hφint : Integrable φ volume := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hlinint := kineticCommutatorGradientIntegrable direction γ φ hφ
  have hkernel_eq (x : Phase d) :
      commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x =
        inner ℝ (linearDrift direction γ x) (gradient φ x) - γ * (d : ℝ) * φ x := by
    simp [commutatorKernel, linearDriftDerivative, phaseMollifier]
  calc
    ∫ x, commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x ∂volume =
        ∫ x, inner ℝ (linearDrift direction γ x) (gradient φ x) -
          γ * (d : ℝ) * φ x ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ hkernel_eq
    _ = 0 := by
      rw [integral_sub hlinint (hφint.const_mul (γ * (d : ℝ)))]
      rw [kineticCommutatorDriftGradientIntegral direction γ φ hφ, integral_const_mul]
      ring

/-- The kinetic commutator kernel has zero integral at every positive scale (equation
(ca:eq:kinetic-commutator)). -/
theorem commutatorKernel_meanZero (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∫ x, commutatorKernel direction γ φ δ x ∂volume = 0 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := a ^ (2 * d)
  have ha : 0 < a := by simp [a, δ.2]
  have hpoint (x : Phase d) :
      commutatorKernel direction γ φ δ x =
        c * commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ (a • x) := by
    simpa [a, c] using commutatorKernel_scale direction γ φ hφ δ x
  have hunit : ∫ x, commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x ∂volume = 0 :=
    commutatorKernel_meanZero_unit direction γ φ hφ.1
  calc
    ∫ x, commutatorKernel direction γ φ δ x ∂volume =
        ∫ x, c * commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ (a • x) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ hpoint
    _ = c * ∫ x, commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ (a • x) ∂volume :=
      integral_const_mul _ _
    _ = c * (|(a ^ Module.finrank ℝ (Phase d))⁻¹| *
        ∫ x, commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x ∂volume) := by
      congr 1
      exact Measure.integral_comp_smul volume
        (fun x => commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x) a
    _ = 0 := by rw [hunit]; simp

private theorem integral_abs_commutatorKernel_eq
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    (∫ x, |commutatorKernel direction γ φ δ x| ∂volume) =
      ∫ x, |commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x| ∂volume := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  have ha : 0 < a := by simp [a, δ.2]
  have hc : 0 < c := pow_pos ha _
  have hpoint (x : Phase d) :
      |commutatorKernel direction γ φ δ x| =
        c * |commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ (a • x)| := by
    rw [commutatorKernel_scale direction γ φ hφ δ x, abs_mul, abs_of_pos hc]
  calc
    (∫ x, |commutatorKernel direction γ φ δ x| ∂volume) =
        ∫ x, c * |commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ (a • x)| ∂volume :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = c * ∫ x, |commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ (a • x)| ∂volume :=
      MeasureTheory.integral_const_mul c _
    _ = c * (|(a ^ Module.finrank ℝ (Phase d))⁻¹| *
        ∫ x, |commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x| ∂volume) := by
      have hchange := congrArg (fun r : ℝ => c * r)
        (Measure.integral_comp_smul volume
          (fun x : Phase d => |commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x|) a)
      rw [hchange]
      simp only [smul_eq_mul]
    _ = ∫ x, |commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x| ∂volume := by
      rw [phaseFinrank]
      have hinv : |(a ^ (2 * d))⁻¹| = (a ^ (2 * d))⁻¹ :=
        abs_of_pos (inv_pos.mpr (pow_pos ha _))
      rw [hinv]
      dsimp [a, c]
      field_simp [δ.2.ne']



/-- The commutator kernel is supported in the ball of the mollifier radius (equation
(ca:eq:kinetic-commutator)). -/
theorem commutatorKernel_support (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    tsupport (commutatorKernel direction γ φ δ) ⊆ Metric.closedBall 0 δ.1 :=
  commutatorKernel_tsupport_subset direction γ φ hφ δ

/-- The kernel has a uniform (L^1) bound over both operator directions and all positive scales
(equation (ca:eq:kinetic-commutator)). -/
theorem commutatorKernel_uniformL1 (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (direction : GKEK.KineticOperatorDirection)
      (δ : {δ : ℝ // 0 < δ}),
      ∫ x, |commutatorKernel direction γ φ δ x| ∂volume ≤ C₀ := by
  let C₀ :=
    (∫ x, |commutatorKernel .forward γ φ ⟨1, zero_lt_one⟩ x| ∂volume) +
      ∫ x, |commutatorKernel .adjoint γ φ ⟨1, zero_lt_one⟩ x| ∂volume
  have hforward : 0 ≤
      ∫ x, |commutatorKernel .forward γ φ ⟨1, zero_lt_one⟩ x| ∂volume :=
    MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
  have hadjoint : 0 ≤
      ∫ x, |commutatorKernel .adjoint γ φ ⟨1, zero_lt_one⟩ x| ∂volume :=
    MeasureTheory.integral_nonneg (fun _ => abs_nonneg _)
  refine ⟨C₀, ?_, ?_⟩
  · dsimp [C₀]
    exact add_nonneg hforward hadjoint
  · intro direction δ
    rw [integral_abs_commutatorKernel_eq direction γ φ hφ δ]
    cases direction <;> dsimp [C₀] <;> linarith [hforward, hadjoint]

private theorem ae_memLp_on_compact_rectangle {d : ℕ}
    {I : Set ℝ} {D : Set (Phase d)} {w : ℝ × Phase d → ℝ}
    (Kt : Set ℝ) (Kx : Set (Phase d)) (hKt : IsCompact Kt) (hKx : IsCompact Kx)
    (hsub : Kt ×ˢ Kx ⊆ I ×ˢ D)
    (hw : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w) :
    ∀ᵐ t ∂(volume.restrict Kt), MemLp (fun x => w (t,x)) 2 (volume.restrict Kx) := by
  let instKtFact : Fact (volume Kt < (∞ : ℝ≥0∞)) := ⟨hKt.measure_lt_top⟩
  let instKxFact : Fact (volume Kx < (∞ : ℝ≥0∞)) := ⟨hKx.measure_lt_top⟩
  have hmem := hw (Kt ×ˢ Kx) (hKt.prod hKx) hsub
  have hprod : MemLp w 2 ((volume.restrict Kt).prod (volume.restrict Kx)) := by
    rw [Measure.prod_restrict]
    exact hmem
  have hsquare : Integrable (fun z => w z ^ 2)
      ((volume.restrict Kt).prod (volume.restrict Kx)) := hprod.integrable_sq
  let instProdFinite : IsFiniteMeasure ((volume.restrict Kt).prod (volume.restrict Kx)) := inferInstance
  have h1 : Integrable w ((volume.restrict Kt).prod (volume.restrict Kx)) := by
    exact (memLp_one_iff_integrable.mp (hprod.mono_exponent (by norm_num)))
  filter_upwards [h1.prod_right_ae, hsquare.prod_right_ae] with t ht hs
  exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).2 hs

private noncomputable def openExhaustion {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (U : Set X) (hU : IsOpen U) : CompactExhaustion U := by
  letI instLocallyCompact : LocallyCompactSpace U := hU.locallyCompactSpace
  exact CompactExhaustion.choice U

private noncomputable def openCompactSeq {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (U : Set X) (hU : IsOpen U) (n : ℕ) : Set X :=
  ((↑) : U → X) '' openExhaustion U hU n

private theorem openCompactSeq_isCompact {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (U : Set X) (hU : IsOpen U) (n : ℕ) :
    IsCompact (openCompactSeq U hU n) := by
  exact (openExhaustion U hU).isCompact n |>.image continuous_subtype_val

private theorem openCompactSeq_subset {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (U : Set X) (hU : IsOpen U) (n : ℕ) :
    openCompactSeq U hU n ⊆ U := by
  rintro x ⟨⟨y, hy⟩, -, rfl⟩
  exact hy

private theorem openCompactSeq_iUnion {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (U : Set X) (hU : IsOpen U) :
    ⋃ n, openCompactSeq U hU n = U := by
  ext x
  simp only [Set.mem_iUnion, openCompactSeq, Set.mem_image]
  constructor
  · rintro ⟨n, y, hy, rfl⟩
    exact y.property
  · intro hx
    obtain ⟨n, hn⟩ := (openExhaustion U hU).exists_mem ⟨x, hx⟩
    exact ⟨n, ⟨x, hx⟩, hn, rfl⟩

private theorem exists_openCompactSeq_superset {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [SecondCountableTopology X]
    (U : Set X) (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ n, K ⊆ openCompactSeq U hU n := by
  let K' : Set U := Subtype.val ⁻¹' K
  have himage : ((↑) '' K' : Set X) = K := by
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, hx, rfl⟩
      exact hx
    · intro hx
      exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
  have hK' : IsCompact K' := by
    rw [Subtype.isCompact_iff, himage]
    exact hK
  obtain ⟨n, hn⟩ := (openExhaustion U hU).exists_superset_of_isCompact hK'
  refine ⟨n, ?_⟩
  intro x hx
  have hx' : (⟨x, hKU hx⟩ : U) ∈ K' := hx
  exact ⟨⟨x, hKU hx⟩, hn hx', rfl⟩

private theorem ae_locallyMemLpOn_timeSlice {d : ℕ} {I : Set ℝ} {D : Set (Phase d)}
    {w : ℝ × Phase d → ℝ} (hI : IsOpen I) (hD : IsOpen D)
    (hw : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w) :
    ∀ᵐ t ∂(volume.restrict I), LocallyMemLpOn volume D (fun x => w (t,x)) := by
  have hAll : ∀ᵐ t ∂volume, ∀ m n,
      t ∈ openCompactSeq I hI m →
        MemLp (fun x => w (t,x)) 2 (volume.restrict (openCompactSeq D hD n)) := by
    rw [ae_all_iff]
    intro m
    rw [ae_all_iff]
    intro n
    let Kt := openCompactSeq I hI m
    let Kx := openCompactSeq D hD n
    have hKt := openCompactSeq_isCompact I hI m
    have hKx := openCompactSeq_isCompact D hD n
    have hsub : Kt ×ˢ Kx ⊆ I ×ˢ D := by
      rintro ⟨t,x⟩ ⟨ht,hx⟩
      exact ⟨openCompactSeq_subset I hI m ht, openCompactSeq_subset D hD n hx⟩
    have hrect := ae_memLp_on_compact_rectangle Kt Kx hKt hKx hsub hw
    rw [ae_restrict_iff' hKt.measurableSet] at hrect
    exact hrect
  apply (ae_restrict_iff' hI.measurableSet).2
  filter_upwards [hAll] with t ht hti
  intro K hK hKD
  have hti' : t ∈ ⋃ m : ℕ, openCompactSeq I hI m := by
    rw [openCompactSeq_iUnion I hI]
    exact hti
  obtain ⟨m, htm⟩ := Set.mem_iUnion.mp hti'
  obtain ⟨n, hKn⟩ := exists_openCompactSeq_superset D hD K hK hKD
  exact (ht m n htm).mono_measure (Measure.restrict_mono_set (μ := volume) hKn)

private theorem integral_mul_translateKernel_swap (f g k : Phase d → ℝ)
    (hf : Integrable f volume) (hg : Integrable g volume)
    (hkcont : Continuous k) (hkcompact : HasCompactSupport k) :
    ∫ x, g x * (∫ y, f y * k (x-y) ∂volume) ∂volume =
      ∫ y, f y * (∫ x, g x * k (x-y) ∂volume) ∂volume := by
  have hbase : Integrable (fun z : Phase d × Phase d => g z.1 * f z.2)
      (volume.prod volume) := hg.mul_prod hf
  have hkernel : Continuous (fun z : Phase d × Phase d => k (z.1-z.2)) := by
    exact hkcont.comp (continuous_fst.sub continuous_snd)
  obtain ⟨C, hC⟩ := hkcont.bounded_above_of_compact_support hkcompact
  have hdouble : Integrable (fun z : Phase d × Phase d =>
      g z.1 * f z.2 * k (z.1-z.2)) (volume.prod volume) := by
    apply hbase.mul_bdd hkernel.aestronglyMeasurable
    exact ae_of_all _ fun z => by simpa using hC (z.1-z.2)
  calc
    ∫ x, g x * (∫ y, f y * k (x-y) ∂volume) ∂volume =
        ∫ x, ∫ y, g x * f y * k (x-y) ∂volume ∂volume := by
      congr 1 with x
      rw [← integral_const_mul (g x)]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = ∫ y, ∫ x, g x * f y * k (x-y) ∂volume ∂volume :=
      integral_integral_swap hdouble
    _ = ∫ y, f y * (∫ x, g x * k (x-y) ∂volume) ∂volume := by
      congr 1 with y
      rw [← integral_const_mul (f y)]
      apply integral_congr_ae
      exact ae_of_all _ fun x => by ring

private theorem phaseMollify_contDiff_integrable (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hcompact := phaseMollifier_hasCompactSupport φ hφ δ
  rw [show phaseMollify φ δ f = f ⋆[L, volume] phaseMollifier φ δ by
    funext x
    rfl]
  exact hcompact.contDiff_convolution_right L hf.locallyIntegrable
    (phaseMollifier_contDiff φ hφ δ)

private theorem phaseMollify_eq_convolution (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) :
    phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
  funext x
  rfl

private theorem phaseMollifyTest_tsupport_subset_sum (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    tsupport (phaseMollify φ δ ψ) ⊆
      tsupport ψ + Metric.closedBall 0 δ.1 := by
  have hkcompact := phaseMollifier_hasCompactSupport φ hφ δ
  let S := tsupport ψ + tsupport (phaseMollifier φ δ)
  have hScompact : IsCompact S := hψ.2.isCompact.add hkcompact.isCompact
  have hconv : phaseMollify φ δ ψ =
      ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ :=
    phaseMollify_eq_convolution φ δ ψ
  rw [hconv]
  have hsupport : Function.support
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ) ⊆ S := by
    exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (add_subset_add (subset_tsupport ψ)
        (subset_tsupport (phaseMollifier φ δ)))
  have htsupport : tsupport
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ) ⊆ S := by
    change closure (Function.support
      (ψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ)) ⊆ S
    exact closure_minimal hsupport hScompact.isClosed
  intro x hx
  obtain ⟨y, hy, z, hz, rfl⟩ := htsupport hx
  exact ⟨y, hy, z, phaseMollifier_tsupport_subset φ hφ δ hz, rfl⟩

private theorem exists_buffered_compact_test_neighborhood (D : Set (Phase d))
    (hD : IsOpen D) (δ : {δ : ℝ // 0 < δ}) (ψ : Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ)
    (hψD : tsupport ψ ⊆ phaseδInterior D δ.1) :
    ∃ r, 0 < r ∧ ∃ K₀ K, IsCompact K ∧ K ⊆ D ∧
      tsupport ψ ⊆ K₀ ∧ (∀ x ∈ tsupport ψ, Metric.closedBall x δ.1 ⊆ K₀) ∧
      K = Metric.cthickening r K₀ := by
  let K₀ : Set (Phase d) := tsupport ψ + Metric.closedBall 0 δ.1
  have hK₀ : IsCompact K₀ := hψ.2.isCompact.add (isCompact_closedBall 0 δ.1)
  have hK₀D : K₀ ⊆ D := by
    rintro y ⟨x, hx, z, hz, rfl⟩
    have hball : Metric.closedBall x δ.1 ⊆ D := hψD hx
    apply hball
    rw [Metric.mem_closedBall]
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
  have hψK₀ : tsupport ψ ⊆ K₀ := by
    intro x hx
    exact ⟨x, hx, 0, Metric.mem_closedBall.mpr (by simp [δ.2.le]), by simp⟩
  have hballs₀ : ∀ x ∈ tsupport ψ, Metric.closedBall x δ.1 ⊆ K₀ := by
    intro x hx y hy
    refine ⟨x, hx, y-x, ?_, ?_⟩
    · rw [Metric.mem_closedBall]
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp hy
    · abel_nf
  obtain ⟨r, hr, hrK⟩ := hK₀.exists_cthickening_subset_open hD hK₀D
  exact ⟨r, hr, K₀, Metric.cthickening r K₀, hK₀.cthickening, hrK,
    hψK₀, hballs₀, rfl⟩

private theorem integrable_indicator_of_locallyMemLpOn {D K : Set (Phase d)}
    {f : Phase d → ℝ} (hf : LocallyMemLpOn volume D f)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    Integrable (K.indicator f) volume := by
  let instCauchyKineticCommutatorCompactFinite : Fact (volume K < (∞ : ℝ≥0∞)) :=
    ⟨hK.measure_lt_top⟩
  have hmem : MemLp f 2 (volume.restrict K) := hf K hK hKD
  have hmem1 : MemLp f 1 (volume.restrict K) := hmem.mono_exponent (by norm_num)
  have hint : Integrable f (volume.restrict K) := memLp_one_iff_integrable.mp hmem1
  rw [integrable_indicator_iff hK.measurableSet, IntegrableOn]
  exact hint

private theorem gradient_neg_comp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    gradient (fun y => f (-y)) x = -gradient f (-x) := by
  have hfun : (fun y : E => f (-y)) = fun y => f ((-1 : ℝ) • y) := by
    funext y
    simp
  rw [hfun, gradient, gradient, fderiv_comp_smul]
  simp

private theorem phaseMollifier_even (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    phaseMollifier φ δ (-x) = phaseMollifier φ δ x := by
  simp [phaseMollifier, hφ.2.2.1]

private theorem linearDrift_neg (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (x : Phase d) :
    linearDrift direction γ (-x) = -linearDrift direction γ x := by
  rw [show -x = (-1 : ℝ) • x by simp, linearDrift_smul]
  simp

private theorem commutatorKernel_even (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    commutatorKernel direction γ φ δ (-x) = commutatorKernel direction γ φ δ x := by
  have heven (z : Phase d) :
      phaseMollifier φ δ (-z) = phaseMollifier φ δ z :=
    phaseMollifier_even φ hφ δ z
  have hgrad : gradient (phaseMollifier φ δ) (-x) =
      -gradient (phaseMollifier φ δ) x := by
    have hfun : (fun y : Phase d => phaseMollifier φ δ (-y)) =
        phaseMollifier φ δ := funext heven
    have h := gradient_neg_comp (phaseMollifier φ δ) x
    rw [hfun] at h
    simpa using (congrArg Neg.neg h).symm
  change inner ℝ (linearDrift direction γ (-x))
      (gradient (phaseMollifier φ δ) (-x)) -
        γ * (d : ℝ) * phaseMollifier φ δ (-x) =
      inner ℝ (linearDrift direction γ x)
        (gradient (phaseMollifier φ δ) x) -
        γ * (d : ℝ) * phaseMollifier φ δ x
  rw [linearDrift_neg, hgrad, heven]
  simp

private theorem phaseMollifyTest_fderiv (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) (y v : Phase d) :
    fderiv ℝ (phaseMollify φ δ ψ) y v =
      ∫ x, fderiv ℝ ψ x v * phaseMollifier φ δ (x-y) ∂volume := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  let L' := ContinuousLinearMap.precompL (Phase d) L
  let k := phaseMollifier φ δ
  have hkcont : Continuous k := (phaseMollifier_contDiff φ hφ δ).continuous
  have hkint : LocallyIntegrable k volume :=
    (hkcont.integrable_of_hasCompactSupport (phaseMollifier_hasCompactSupport φ hφ δ)).locallyIntegrable
  have hψ1 : ContDiff ℝ 1 ψ := hψ.1.of_le (by norm_num)
  have hder := hψ.2.hasFDerivAt_convolution_left L hψ1 hkint y
  have hconv : phaseMollify φ δ ψ = ψ ⋆[L, volume] k := by
    funext x
    rfl
  have hderiv : fderiv ℝ (phaseMollify φ δ ψ) y =
      (fderiv ℝ ψ ⋆[L', volume] k) y := by
    rw [hconv]
    exact hder.fderiv
  have hfdcont : Continuous (fderiv ℝ ψ) := hψ.1.continuous_fderiv (by simp)
  have hfdcompact : HasCompactSupport (fderiv ℝ ψ) := hψ.2.fderiv ℝ
  have hconvExists := hfdcompact.convolutionExists_left L' hfdcont hkint y
  rw [hderiv]
  change ((fderiv ℝ ψ ⋆[L', volume] k) y) v = _
  rw [convolution_def, ContinuousLinearMap.integral_apply hconvExists]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    have harg : y-x = -(x-y) := by abel_nf
    simp only [ContinuousLinearMap.precompL_apply, L', L, k]
    rw [harg, phaseMollifier_even φ hφ δ (x-y)]
    change fderiv ℝ ψ x v * phaseMollifier φ δ (x-y) = _
    rfl

private theorem phaseMollifyTest_linearDrift (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (y : Phase d) :
    inner ℝ (linearDrift direction γ y)
        (gradient (phaseMollify φ δ ψ) y) =
      ∫ x, inner ℝ (linearDrift direction γ y) (gradient ψ x) *
        phaseMollifier φ δ (x-y) ∂volume := by
  rw [real_inner_comm, inner_gradient_left,
    phaseMollifyTest_fderiv φ hφ δ ψ hψ y (linearDrift direction γ y)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change fderiv ℝ ψ x (linearDrift direction γ y) *
        phaseMollifier φ δ (x-y) =
      inner ℝ (linearDrift direction γ y) (gradient ψ x) *
        phaseMollifier φ δ (x-y)
    rw [real_inner_comm, inner_gradient_left]

private theorem phaseTest_translate_add (ψ : Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) (y : Phase d) :
    GKEK.IsPhaseTest (fun x => ψ (x+y)) := by
  refine ⟨hψ.1.comp (by fun_prop), ?_⟩
  convert hψ.2.comp_homeomorph (Homeomorph.addRight y) using 1
  ext x
  rfl

private theorem commutatorKernel_test_ibp (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (ψ : Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) (y : Phase d) :
    ∫ x, ψ x * commutatorKernel direction γ φ δ (x-y) ∂volume =
      -∫ x, phaseMollifier φ δ (x-y) *
        inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x) ∂volume := by
  let k := phaseMollifier φ δ
  let K := commutatorKernel direction γ φ δ
  let ψy : Phase d → ℝ := fun z => ψ (z+y)
  have hψy : GKEK.IsPhaseTest ψy := phaseTest_translate_add ψ hψ y
  have hk : GKEK.IsPhaseTest k :=
    ⟨phaseMollifier_contDiff φ hφ δ, phaseMollifier_hasCompactSupport φ hφ δ⟩
  have hψyBgrad : Continuous (fun z =>
      ψy z * inner ℝ (linearDrift direction γ z) (gradient k z)) := by
    have hb := linearDrift_continuous (d := d) direction γ
    have hgrad := continuous_gradient_of_contDiff k hk.1
    exact hψy.1.continuous.mul (hb.inner hgrad)
  have hψyBgradInt : Integrable (fun z =>
      ψy z * inner ℝ (linearDrift direction γ z) (gradient k z)) volume :=
    hψyBgrad.integrable_of_hasCompactSupport hψy.2.mul_right
  have htraceInt : Integrable (fun z => ψy z * k z) volume :=
    (hψy.1.continuous.mul hk.1.continuous).integrable_of_hasCompactSupport hψy.2.mul_right
  have hBcont : Continuous (fun z =>
      inner ℝ (linearDrift direction γ z) (gradient ψy z)) := by
    have hb := linearDrift_continuous (d := d) direction γ
    have hgrad := continuous_gradient_of_contDiff ψy hψy.1
    exact hb.inner hgrad
  have hBcompact := kineticCommutatorGradient_hasCompactSupport direction γ ψy hψy
  have hkBInt : Integrable (fun z => k z *
      inner ℝ (linearDrift direction γ z) (gradient ψy z)) volume :=
    (hk.1.continuous.mul hBcont).integrable_of_hasCompactSupport hBcompact.mul_left
  have hparts := kineticCommutatorDriftTestIBP direction γ ψy k hψy hk.1
  have hgradShift (z : Phase d) : gradient ψy z = gradient ψ (z+y) := by
    simp [ψy, gradient, fderiv_comp_add_right]
  have hshiftLeft :
      ∫ x, ψ x * K (x-y) ∂volume = ∫ z, ψy z * K z ∂volume := by
    simpa [ψy, K, sub_add_cancel] using
      (integral_sub_right_eq_self (μ := volume) (fun z => ψy z * K z) y)
  have hshiftRight :
      ∫ x, k (x-y) * inner ℝ (linearDrift direction γ (x-y))
        (gradient ψ x) ∂volume =
        ∫ z, k z * inner ℝ (linearDrift direction γ z) (gradient ψy z) ∂volume := by
    calc
      _ = ∫ x, k (x-y) * inner ℝ (linearDrift direction γ (x-y))
          (gradient ψy (x-y)) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          have heq : gradient ψ x = gradient ψy (x-y) := by
            simpa only [sub_add_cancel] using (hgradShift (x-y)).symm
          change k (x-y) * inner ℝ (linearDrift direction γ (x-y))
            (gradient ψ x) = _
          rw [heq]
      _ = _ := by
        simpa [sub_add_cancel] using
          (integral_sub_right_eq_self (μ := volume)
            (fun z => k z * inner ℝ (linearDrift direction γ z)
              (gradient ψy z)) y)
  rw [hshiftLeft]
  have hkernelPoint (z : Phase d) :
      ψy z * K z = ψy z * inner ℝ (linearDrift direction γ z) (gradient k z) -
        γ * (d : ℝ) * (ψy z * k z) := by
    simp [K, commutatorKernel, linearDriftDerivative, k]
    ring
  calc
    ∫ z, ψy z * K z ∂volume =
        ∫ z, ψy z * inner ℝ (linearDrift direction γ z) (gradient k z) -
          γ * (d : ℝ) * (ψy z * k z) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ hkernelPoint
    _ = ∫ z, ψy z * inner ℝ (linearDrift direction γ z) (gradient k z) ∂volume -
          γ * (d : ℝ) * ∫ z, ψy z * k z ∂volume := by
      rw [integral_sub hψyBgradInt (htraceInt.const_mul (γ * (d : ℝ))), integral_const_mul]
    _ = -∫ z, k z * inner ℝ (linearDrift direction γ z) (gradient ψy z) ∂volume := by
      rw [hparts]
      have hExpand :
          ∫ z, k z * (inner ℝ (linearDrift direction γ z) (gradient ψy z) -
            γ * (d : ℝ) * ψy z) ∂volume =
            ∫ z, k z * inner ℝ (linearDrift direction γ z) (gradient ψy z) ∂volume -
              γ * (d : ℝ) * ∫ z, ψy z * k z ∂volume := by
        calc
          _ = ∫ z, k z * inner ℝ (linearDrift direction γ z) (gradient ψy z) -
                γ * (d : ℝ) * (k z * ψy z) ∂volume := by
            apply integral_congr_ae
            exact ae_of_all _ fun z => by ring
          _ = _ := by
            have htraceInt' : Integrable (fun z => k z * ψy z) volume := by
              simpa [mul_comm] using htraceInt
            rw [integral_sub hkBInt
              (htraceInt'.const_mul (γ * (d : ℝ))), integral_const_mul]
            have htraceEq : (∫ z, k z * ψy z ∂volume) =
                ∫ z, ψy z * k z ∂volume := by
              apply integral_congr_ae
              exact ae_of_all _ fun z => by ring
            rw [htraceEq]
      rw [hExpand]
      ring
    _ = -∫ x, k (x-y) * inner ℝ (linearDrift direction γ (x-y))
          (gradient ψ x) ∂volume := by rw [hshiftRight]

private theorem commutator_as_kernelConvolution
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume) (x : Phase d) :
    commutator (fun z : ℝ × Phase d => f z.2) direction γ φ δ 0 x =
      ∫ y, f y * commutatorKernel direction γ φ δ (x-y) ∂volume := by
  let k := commutatorKernel direction γ φ δ
  have hkcont := commutatorKernel_continuous direction γ φ hφ δ
  have hkcompact := commutatorKernel_hasCompactSupport direction γ φ hφ δ
  have hkmean : ∫ y, k y ∂volume = 0 :=
    commutatorKernel_meanZero direction γ φ hφ δ
  obtain ⟨Ck, hCk⟩ := hkcont.bounded_above_of_compact_support hkcompact
  have hfirst : Integrable (fun y => f y * k (x-y)) volume := by
    apply hf.mul_bdd
    · exact (hkcont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    · filter_upwards with y
      simpa using hCk (x-y)
  let kt : Phase d → ℝ := fun y => k (x-y)
  have htcont : Continuous kt := hkcont.comp (continuous_const.sub continuous_id)
  have htcompact : HasCompactSupport kt := by
    let S := (fun z : Phase d => x-z) '' tsupport k
    have hScompact : IsCompact S := hkcompact.isCompact.image
      (continuous_const.sub continuous_id)
    have hsupp : tsupport kt ⊆ S := by
      change closure (Function.support kt) ⊆ S
      apply closure_minimal _ hScompact.isClosed
      intro y hy
      have hky : k (x-y) ≠ 0 := Function.mem_support.mp hy
      exact ⟨x-y, subset_tsupport k hky, by abel_nf⟩
    change IsCompact (tsupport kt)
    exact hScompact.of_isClosed_subset (isClosed_tsupport kt) hsupp
  have htint : Integrable kt volume := htcont.integrable_of_hasCompactSupport htcompact
  have hsecond : Integrable (fun y => f x * k (x-y)) volume := htint.const_mul (f x)
  have hshift : ∫ y, k (x-y) ∂volume = ∫ y, k y ∂volume := by
    calc
      ∫ y, k (x-y) ∂volume = ∫ y, k (y-x) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          calc
            k (x-y) = k (-(y-x)) := congrArg k (by abel_nf)
            _ = k (y-x) := by
              simpa [k] using commutatorKernel_even direction γ φ hφ δ (y-x)
      _ = ∫ y, k y ∂volume := integral_sub_right_eq_self k x
  calc
    commutator (fun z : ℝ × Phase d => f z.2) direction γ φ δ 0 x =
        ∫ y, f y * k (x-y) - f x * k (x-y) ∂volume := by
      unfold commutator
      apply integral_congr_ae
      exact ae_of_all _ fun y => by ring
    _ = ∫ y, f y * k (x-y) ∂volume - ∫ y, f x * k (x-y) ∂volume :=
      integral_sub hfirst hsecond
    _ = ∫ y, f y * k (x-y) ∂volume := by
      rw [integral_const_mul, hshift, hkmean]
      ring

private theorem integrable_mul_of_continuous_hasCompactSupport
    {f g : Phase d → ℝ} (hf : Integrable f volume)
    (hgcont : Continuous g) (hgcompact : HasCompactSupport g) :
    Integrable (fun x => f x * g x) volume := by
  obtain ⟨C, hC⟩ := hgcont.bounded_above_of_compact_support hgcompact
  apply hf.mul_bdd hgcont.aestronglyMeasurable
  filter_upwards with x
  simpa using hC x

private theorem kineticCommutatorPairing_integrable
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : Integrable f volume)
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ) :
    ∫ x, ψ x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume =
      ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
        (gradient (phaseMollify φ δ f) x) ∂volume -
      linearDriftDistributionPairing direction γ f
        (fun y => ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume) := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  let K : Phase d → ℝ := commutatorKernel direction γ φ δ
  let Bψ : Phase d → ℝ := fun x =>
    inner ℝ (linearDrift direction γ x) (gradient ψ x)
  let Hψ : Phase d → ℝ := fun x => Bψ x - γ * (d : ℝ) * ψ x
  let g : Phase d → ℝ := phaseMollify φ δ ψ
  let B_g : Phase d → ℝ := fun y =>
    inner ℝ (linearDrift direction γ y) (gradient g y)
  let Q : Phase d → ℝ := phaseMollify φ δ Hψ
  let T : Phase d → ℝ := fun y =>
    ∫ x, k (x-y) * inner ℝ (linearDrift direction γ (x-y))
      (gradient ψ x) ∂volume
  have hkcont : Continuous k := phaseMollifier_contDiff φ hφ δ |>.continuous
  have hkcompact : HasCompactSupport k := phaseMollifier_hasCompactSupport φ hφ δ
  have hψcont : Continuous ψ := hψ.1.continuous
  have hBψcont : Continuous Bψ := by
    have hb := linearDrift_continuous (d := d) direction γ
    have hgrad := continuous_gradient_of_contDiff ψ hψ.1
    exact hb.inner hgrad
  have hBψcompact : HasCompactSupport Bψ :=
    kineticCommutatorGradient_hasCompactSupport direction γ ψ hψ
  have hHψcont : Continuous Hψ := by
    exact hBψcont.sub (hψcont.const_mul (γ * (d : ℝ)))
  have hHψcompact : HasCompactSupport Hψ := by
    let S := tsupport Bψ ∪ tsupport ψ
    have hS : IsCompact S := hBψcompact.isCompact.union hψ.2.isCompact
    apply hS.of_isClosed_subset (isClosed_tsupport Hψ)
    change closure (Function.support Hψ) ⊆ S
    apply closure_minimal _ hS.isClosed
    intro x hx
    have hx' : Hψ x ≠ 0 := Function.mem_support.mp hx
    by_contra hxS
    have hnotB : x ∉ tsupport Bψ := fun hb => hxS (Or.inl hb)
    have hnotψ : x ∉ tsupport ψ := fun hψx => hxS (Or.inr hψx)
    have hBzero : Bψ x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnotB).eq_of_nhds
    have hψzero : ψ x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hnotψ).eq_of_nhds
    exact hx' (by simp [Hψ, hBzero, hψzero])
  have hHψint : Integrable Hψ volume :=
    hHψcont.integrable_of_hasCompactSupport hHψcompact
  have hψint : Integrable ψ volume := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2
  have hgcd : ContDiff ℝ ∞ g :=
    phaseMollify_contDiff_integrable φ hφ δ ψ hψint
  have hgcompact : HasCompactSupport g := by
    let S := tsupport ψ + Metric.closedBall 0 δ.1
    have hS : IsCompact S := hψ.2.isCompact.add (isCompact_closedBall 0 δ.1)
    apply hS.of_isClosed_subset (isClosed_tsupport g)
    simpa [S, g] using phaseMollifyTest_tsupport_subset_sum φ hφ δ ψ hψ
  have hg : GKEK.IsPhaseTest g := ⟨hgcd, hgcompact⟩
  have hBgcont : Continuous B_g := by
    have hb := linearDrift_continuous (d := d) direction γ
    have hgrad := continuous_gradient_of_contDiff g hgcd
    exact hb.inner hgrad
  have hBgcompact : HasCompactSupport B_g :=
    kineticCommutatorGradient_hasCompactSupport direction γ g hg
  have hBgint : Integrable (fun y => f y * B_g y) volume :=
    integrable_mul_of_continuous_hasCompactSupport hf hBgcont hBgcompact
  have hfgint : Integrable (fun y => f y * g y) volume :=
    integrable_mul_of_continuous_hasCompactSupport hf hgcd.continuous hgcompact
  have hQcd : ContDiff ℝ ∞ Q := phaseMollify_contDiff_integrable φ hφ δ Hψ hHψint
  have hQcompact : HasCompactSupport Q := by
    let S := tsupport Hψ + tsupport k
    have hS : IsCompact S := hHψcompact.isCompact.add hkcompact.isCompact
    apply hS.of_isClosed_subset (isClosed_tsupport Q)
    have hconv : Q = Hψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k := by
      simpa [Q, k] using phaseMollify_eq_convolution φ δ Hψ
    rw [hconv]
    change closure (Function.support
      (Hψ ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] k)) ⊆ S
    apply closure_minimal _ hS.isClosed
    exact (support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (add_subset_add (subset_tsupport Hψ) (subset_tsupport k))
  have hQcont : Continuous Q := hQcd.continuous
  have hfQint : Integrable (fun y => f y * Q y) volume :=
    integrable_mul_of_continuous_hasCompactSupport hf hQcont hQcompact
  have hInnerKernel (y : Phase d) :
      (∫ x, ψ x * K (x-y) ∂volume) = -T y := by
    simpa [K, k, T] using
      commutatorKernel_test_ibp direction γ φ hφ δ ψ hψ y
  have hQval (y : Phase d) : Q y =
      ∫ x, Hψ x * k (x-y) ∂volume := by
    unfold Q phaseMollify
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change Hψ x * phaseMollifier φ δ (y-x) = Hψ x * k (x-y)
      have harg : y-x = -(x-y) := by abel_nf
      rw [harg, phaseMollifier_even φ hφ δ (x-y)]
  have hgval (y : Phase d) : g y =
      ∫ x, ψ x * k (x-y) ∂volume := by
    unfold g phaseMollify
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ψ x * phaseMollifier φ δ (y-x) = ψ x * k (x-y)
      have harg : y-x = -(x-y) := by abel_nf
      rw [harg, phaseMollifier_even φ hφ δ (x-y)]
  have hTestEq : g = fun y => ∫ x, ψ x * k (x-y) ∂volume := by
    funext y
    exact hgval y
  have hTestEqFinal : g = fun y =>
      ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume := by
    funext y
    simpa [k] using hgval y
  have hBgval (y : Phase d) : B_g y =
      ∫ x, inner ℝ (linearDrift direction γ y) (gradient ψ x) *
        k (x-y) ∂volume := by
    simpa [B_g, g, k] using
      phaseMollifyTest_linearDrift direction γ φ hφ δ ψ hψ y
  have hswap := integral_mul_translateKernel_swap f Hψ k hf hHψint hkcont hkcompact
  have huH :
      ∫ x, phaseMollify φ δ f x * Hψ x ∂volume =
        ∫ y, f y * Q y ∂volume := by
    calc
      ∫ x, phaseMollify φ δ f x * Hψ x ∂volume =
          ∫ x, Hψ x * (∫ y, f y * k (x-y) ∂volume) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change phaseMollify φ δ f x * Hψ x =
            Hψ x * (∫ y, f y * k (x-y) ∂volume)
          unfold phaseMollify k
          ring
      _ = ∫ y, f y * (∫ x, Hψ x * k (x-y) ∂volume) ∂volume := hswap
      _ = ∫ y, f y * Q y ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change f y * (∫ x, Hψ x * k (x-y) ∂volume) = f y * Q y
          rw [hQval y]
  have hIBP := kineticCommutatorDriftTestIBP direction γ ψ
    (phaseMollify φ δ f) hψ (phaseMollify_contDiff_integrable φ hφ δ f hf)
  have hPair : linearDriftDistributionPairing direction γ f g =
      -(∫ y, f y * B_g y ∂volume) +
        γ * (d : ℝ) * ∫ y, f y * g y ∂volume := by
    unfold linearDriftDistributionPairing
    have hIntegral :
        ∫ y, f y * (B_g y - γ * (d : ℝ) * g y) ∂volume =
          (∫ y, f y * B_g y ∂volume) -
            γ * (d : ℝ) * ∫ y, f y * g y ∂volume := by
      calc
        ∫ y, f y * (B_g y - γ * (d : ℝ) * g y) ∂volume =
            ∫ y, f y * B_g y - γ * (d : ℝ) * (f y * g y) ∂volume := by
          apply integral_congr_ae
          exact ae_of_all _ fun y => by ring_nf
        _ = (∫ y, f y * B_g y ∂volume) -
              γ * (d : ℝ) * ∫ y, f y * g y ∂volume := by
          rw [integral_sub hBgint (hfgint.const_mul (γ * (d : ℝ))), integral_const_mul]
    calc
      -∫ y, f y * (B_g y - γ * (d : ℝ) * g y) ∂volume =
          -((∫ y, f y * B_g y ∂volume) -
            γ * (d : ℝ) * ∫ y, f y * g y ∂volume) := by
        rw [hIntegral]
      _ = _ := by ring
  have hInside (y : Phase d) :
      -Q y + B_g y - γ * (d : ℝ) * g y = -T y := by
    let hshift : Phase d → ℝ := fun x => k (x-y)
    have hkshift : Continuous hshift := by fun_prop
    have hHk : Integrable (fun x => Hψ x * hshift x) volume := by
      exact (hHψcont.mul hkshift).integrable_of_hasCompactSupport (hHψcompact.mul_right)
    have hBk : Integrable (fun x =>
        inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x) volume := by
      have hVcont : Continuous (fun x =>
          inner ℝ (linearDrift direction γ y) (gradient ψ x)) := by
        exact continuous_const.inner (continuous_gradient_of_contDiff ψ hψ.1)
      have hVcompact : HasCompactSupport (fun x =>
          inner ℝ (linearDrift direction γ y) (gradient ψ x)) := by
        have hEq : (fun x => inner ℝ (linearDrift direction γ y) (gradient ψ x)) =
            fun x => fderiv ℝ ψ x (linearDrift direction γ y) := by
          funext x
          rw [real_inner_comm, inner_gradient_left]
        rw [hEq]
        exact hψ.2.fderiv_apply (𝕜 := ℝ) (linearDrift direction γ y)
      exact (hVcont.mul hkshift).integrable_of_hasCompactSupport (hVcompact.mul_right)
    have hψk : Integrable (fun x => ψ x * hshift x) volume := by
      exact (hψ.1.continuous.mul hkshift).integrable_of_hasCompactSupport (hψ.2.mul_right)
    have hT : Integrable (fun x => hshift x *
        inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x)) volume := by
      have hVcont : Continuous (fun x =>
          inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x)) := by
        have hb := linearDrift_continuous (d := d) direction γ
        exact (hb.comp (continuous_id.sub continuous_const)).inner
          (continuous_gradient_of_contDiff ψ hψ.1)
      have hVcompact : HasCompactSupport (fun x =>
          inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x)) := by
        apply hψ.2.isCompact.of_isClosed_subset (isClosed_tsupport _)
        change closure (Function.support
          (fun x => inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x))) ⊆ tsupport ψ
        apply closure_minimal _ hψ.2.isClosed
        intro x hx
        by_contra hnot
        have hfd : fderiv ℝ ψ x = 0 := fderiv_of_notMem_tsupport ℝ hnot
        have hgrad : gradient ψ x = 0 := by simp [gradient, hfd]
        exact (Function.mem_support.mp hx) (by simp [hgrad])
      have hVProdCont : Continuous (fun x => k (x-y) *
          inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x)) :=
        (hkcont.comp (continuous_id.sub continuous_const)).mul hVcont
      exact hVProdCont.integrable_of_hasCompactSupport (hVcompact.mul_left)
    have hcomb :
        -∫ x, Hψ x * hshift x ∂volume +
            ∫ x, inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x ∂volume -
            γ * (d : ℝ) * ∫ x, ψ x * hshift x ∂volume =
          ∫ x, -(Hψ x * hshift x) +
            inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x -
            γ * (d : ℝ) * (ψ x * hshift x) ∂volume := by
      have hsum : Integrable (fun x => -(Hψ x * hshift x) +
          inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x) volume :=
        hHk.neg.add hBk
      have hAdd :
          ∫ x, -(Hψ x * hshift x) +
              inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x ∂volume =
            -∫ x, Hψ x * hshift x ∂volume +
              ∫ x, inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x ∂volume := by
        calc
          _ = (∫ x, -(Hψ x * hshift x) ∂volume) +
                ∫ x, inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x ∂volume :=
            integral_add hHk.neg hBk
          _ = _ := by rw [integral_neg]
      have hScale :
          ∫ x, γ * (d : ℝ) * (ψ x * hshift x) ∂volume =
            γ * (d : ℝ) * ∫ x, ψ x * hshift x ∂volume := integral_const_mul _ _
      have hSub := integral_sub hsum (hψk.const_mul (γ * (d : ℝ)))
      calc
        _ = (∫ x, -(Hψ x * hshift x) +
              inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x ∂volume) -
              ∫ x, γ * (d : ℝ) * (ψ x * hshift x) ∂volume := by
          rw [hAdd, hScale]
        _ = _ := hSub.symm
    have hpoint (x : Phase d) :
        -(Hψ x * hshift x) +
          inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x -
          γ * (d : ℝ) * (ψ x * hshift x) =
        -(hshift x * inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x)) := by
      have hlin : linearDrift direction γ y - linearDrift direction γ x =
          -linearDrift direction γ (x-y) := by
        calc
          linearDrift direction γ y - linearDrift direction γ x =
              linearDrift direction γ (y-x) := linearDrift_sub direction γ y x
          _ = -linearDrift direction γ (x-y) := by
            rw [show y-x = -(x-y) by abel, linearDrift_neg]
      have hinner :
          inner ℝ (linearDrift direction γ y) (gradient ψ x) -
              inner ℝ (linearDrift direction γ x) (gradient ψ x) =
            -inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x) := by
        rw [← inner_sub_left, hlin, inner_neg_left]
      simp only [Hψ, Bψ, hshift]
      calc
        _ = (inner ℝ (linearDrift direction γ y) (gradient ψ x) -
              inner ℝ (linearDrift direction γ x) (gradient ψ x)) * k (x-y) := by ring
        _ = -(k (x-y) * inner ℝ (linearDrift direction γ (x-y))
              (gradient ψ x)) := by rw [hinner]; ring
    calc
      -Q y + B_g y - γ * (d : ℝ) * g y =
          -∫ x, Hψ x * hshift x ∂volume +
            ∫ x, inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x ∂volume -
            γ * (d : ℝ) * ∫ x, ψ x * hshift x ∂volume := by
        rw [hQval y, hBgval y, hgval y]
      _ = ∫ x, -(Hψ x * hshift x) +
          inner ℝ (linearDrift direction γ y) (gradient ψ x) * hshift x -
          γ * (d : ℝ) * (ψ x * hshift x) ∂volume := hcomb
      _ = -∫ x, hshift x *
          inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x) ∂volume := by
        calc
          _ = ∫ x, -(hshift x *
                inner ℝ (linearDrift direction γ (x-y)) (gradient ψ x)) ∂volume := by
            apply integral_congr_ae
            exact ae_of_all _ hpoint
          _ = _ := by rw [← integral_neg]
      _ = -T y := by rfl
  calc
    ∫ x, ψ x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume =
      ∫ x, ψ x * (∫ y, f y * K (x-y) ∂volume) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun x => by
          change ψ x * commutator (fun z : ℝ × Phase d => f z.2)
              direction γ φ δ 0 x = ψ x * (∫ y, f y * K (x-y) ∂volume)
          rw [commutator_as_kernelConvolution direction γ φ hφ δ f hf x]
    _ = ∫ y, f y * (∫ x, ψ x * K (x-y) ∂volume) ∂volume := by
      exact integral_mul_translateKernel_swap f ψ K hf
        (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2)
        (commutatorKernel_continuous direction γ φ hφ δ)
        (commutatorKernel_hasCompactSupport direction γ φ hφ δ)
    _ = -∫ y, f y * T y ∂volume := by
      calc
        ∫ y, f y * (∫ x, ψ x * K (x-y) ∂volume) ∂volume =
            ∫ y, f y * (-T y) ∂volume := by
          apply integral_congr_ae
          exact ae_of_all _ fun y => by
            change f y * (∫ x, ψ x * K (x-y) ∂volume) = f y * (-T y)
            rw [hInnerKernel y]
        _ = -∫ y, f y * T y ∂volume := by
          rw [← integral_neg]
          apply integral_congr_ae
          exact ae_of_all _ fun y => by ring
    _ = ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
          (gradient (phaseMollify φ δ f) x) ∂volume -
        linearDriftDistributionPairing direction γ f g := by
      have hRhs :
          ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
              (gradient (phaseMollify φ δ f) x) ∂volume -
            linearDriftDistributionPairing direction γ f g = -∫ y, f y * T y ∂volume := by
        rw [hIBP, huH, hPair]
        have hsum : Integrable (fun y => -(f y * Q y) + f y * B_g y) volume :=
          hfQint.neg.add hBgint
        have hAdd :
            ∫ y, -(f y * Q y) + f y * B_g y ∂volume =
              -∫ y, f y * Q y ∂volume + ∫ y, f y * B_g y ∂volume := by
          calc
            _ = (∫ y, -(f y * Q y) ∂volume) + ∫ y, f y * B_g y ∂volume :=
              integral_add hfQint.neg hBgint
            _ = _ := by rw [integral_neg]
        have hScale :
            ∫ y, γ * (d : ℝ) * (f y * g y) ∂volume =
              γ * (d : ℝ) * ∫ y, f y * g y ∂volume := integral_const_mul _ _
        have hSub := integral_sub hsum (hfgint.const_mul (γ * (d : ℝ)))
        calc
          -(∫ y, f y * Q y ∂volume) -
              (-(∫ y, f y * B_g y ∂volume) +
                γ * (d : ℝ) * ∫ y, f y * g y ∂volume) =
              ∫ y, f y * (-Q y + B_g y - γ * (d : ℝ) * g y) ∂volume := by
            calc
              _ = (-∫ y, f y * Q y ∂volume + ∫ y, f y * B_g y ∂volume) -
                    γ * (d : ℝ) * ∫ y, f y * g y ∂volume := by ring
              _ = (∫ y, -(f y * Q y) + f y * B_g y ∂volume) -
                    ∫ y, γ * (d : ℝ) * (f y * g y) ∂volume := by
                rw [← hAdd, ← hScale]
              _ = _ := hSub.symm
              _ = _ := by
                apply integral_congr_ae
                exact ae_of_all _ fun y => by ring
          _ = -∫ y, f y * T y ∂volume := by
            calc
              _ = ∫ y, f y * (-T y) ∂volume := by
                apply integral_congr_ae
                exact ae_of_all _ fun y => by
                  change f y * (-Q y + B_g y - γ * (d : ℝ) * g y) = f y * (-T y)
                  rw [hInside y]
              _ = -∫ y, f y * T y ∂volume := by
                rw [← integral_neg]
                apply integral_congr_ae
                exact ae_of_all _ fun y => by ring
      exact hRhs.symm
    _ = (∫ x, ψ x * inner ℝ (linearDrift direction γ x)
          (gradient (phaseMollify φ δ f) x) ∂volume) -
        linearDriftDistributionPairing direction γ f
          (fun y => ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume) := by
      exact congrArg (fun χ : Phase d → ℝ =>
        (∫ x, ψ x * inner ℝ (linearDrift direction γ x)
          (gradient (phaseMollify φ δ f) x) ∂volume) -
          linearDriftDistributionPairing direction γ f χ) hTestEqFinal

private theorem kineticCommutatorPairingOnSlice {d : ℕ}
    (_hd : 1 ≤ d) (γ : ℝ) (_hγ : 0 < γ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (direction : GKEK.KineticOperatorDirection)
    (δ : {δ : ℝ // 0 < δ}) (D : Set (Phase d)) (hD : IsOpen D)
    (f : Phase d → ℝ) (hf : LocallyMemLpOn volume D f)
    (ψ : Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (hψD : tsupport ψ ⊆ phaseδInterior D δ.1) :
    ∫ x, ψ x * commutator (fun z : ℝ × Phase d => f z.2)
        direction γ φ δ 0 x ∂volume =
      ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
        (gradient (phaseMollify φ δ f) x) ∂volume -
      linearDriftDistributionPairing direction γ f
        (fun y => ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume) := by
  obtain ⟨r, hr, K₀, K, hK, hKD, hψK₀, hballs₀, hKdef⟩ :=
    exists_buffered_compact_test_neighborhood D hD δ ψ hψ hψD
  have hψK : tsupport ψ ⊆ K := by
    rw [hKdef]
    exact hψK₀.trans (Metric.self_subset_cthickening K₀)
  have hballs : ∀ x ∈ tsupport ψ, Metric.closedBall x δ.1 ⊆ K := by
    intro x hx y hy
    rw [hKdef]
    exact Metric.self_subset_cthickening K₀ (hballs₀ x hx hy)
  let fK : Phase d → ℝ := K.indicator f
  have hfK : Integrable fK volume := integrable_indicator_of_locallyMemLpOn hf hK hKD
  have hfK_eq (y : Phase d) (hy : y ∈ K) : fK y = f y := by simp [fK, hy]
  have hconvEq (x : Phase d) (hx : x ∈ tsupport ψ)
      (z : Phase d) (hz : z ∈ Metric.ball x r) :
      phaseMollify φ δ fK z = phaseMollify φ δ f z := by
    have hdistzx : dist z x < r := Metric.mem_ball.mp hz
    unfold phaseMollify
    apply integral_congr_ae
    apply ae_of_all
    intro y
    by_cases hk : phaseMollifier φ δ (z-y) = 0
    · simp [hk]
    · have hy' : z-y ∈ tsupport (phaseMollifier φ δ) :=
        subset_tsupport _ (Function.mem_support.mpr hk)
      have hdistzy : dist (z-y) 0 ≤ δ.1 :=
        Metric.mem_closedBall.mp (phaseMollifier_tsupport_subset φ hφ δ hy')
      let y₀ : Phase d := x - (z-y)
      have hy₀ball : y₀ ∈ Metric.closedBall x δ.1 := by
        rw [Metric.mem_closedBall]
        have heq : dist y₀ x = dist (z-y) 0 := by
          rw [dist_eq_norm, dist_eq_norm]
          have hy₀x : y₀ - x = -(z-y) := by
            dsimp [y₀]
            abel_nf
          rw [hy₀x, norm_neg]
          simp
        rw [heq]
        exact hdistzy
      have hy₀K₀ : y₀ ∈ K₀ := hballs₀ x hx hy₀ball
      have hy₀dist : dist y y₀ < r := by
        have heq : dist y y₀ = dist z x := by
          rw [dist_eq_norm, dist_eq_norm]
          have hyy₀ : y-y₀ = z-x := by
            dsimp [y₀]
            abel
          rw [hyy₀]
        rw [heq]
        exact hdistzx
      have hyThick : y ∈ Metric.cthickening r K₀ :=
        Metric.mem_cthickening_of_dist_le y y₀ r K₀ hy₀K₀ hy₀dist.le
      have hyK : y ∈ K := by simpa [hKdef] using hyThick
      change fK y * phaseMollifier φ δ (z-y) =
        f y * phaseMollifier φ δ (z-y)
      rw [hfK_eq y hyK]
  have hgradEq (x : Phase d) (hx : x ∈ tsupport ψ) :
      gradient (phaseMollify φ δ fK) x = gradient (phaseMollify φ δ f) x := by
    have hevent : phaseMollify φ δ fK =ᶠ[nhds x] phaseMollify φ δ f := by
      filter_upwards [Metric.ball_mem_nhds x hr] with z hz
      exact hconvEq x hx z hz
    have hdiff : DifferentiableAt ℝ (phaseMollify φ δ fK) x :=
      (phaseMollify_contDiff_integrable φ hφ δ fK hfK).differentiable
        (by norm_num) x
    have hder := hdiff.hasFDerivAt.congr_of_eventuallyEq hevent.symm
    simp only [gradient, hder.fderiv]
  have hgradPair :
      ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
        (gradient (phaseMollify φ δ fK) x) ∂volume =
      ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
        (gradient (phaseMollify φ δ f) x) ∂volume := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ tsupport ψ
      · change ψ x * inner ℝ (linearDrift direction γ x)
            (gradient (phaseMollify φ δ fK) x) = _
        rw [hgradEq x hx]
      · have hψzero : ψ x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
        simp [hψzero]
  let g : Phase d → ℝ := phaseMollify φ δ ψ
  have hg : GKEK.IsPhaseTest g := by
    refine ⟨phaseMollify_contDiff_integrable φ hφ δ ψ
      (hψ.1.continuous.integrable_of_hasCompactSupport hψ.2), ?_⟩
    let S := tsupport ψ + Metric.closedBall 0 δ.1
    have hS : IsCompact S := hψ.2.isCompact.add (isCompact_closedBall 0 δ.1)
    apply hS.of_isClosed_subset (isClosed_tsupport g)
    exact phaseMollifyTest_tsupport_subset_sum φ hφ δ ψ hψ
  have hgsupp : tsupport g ⊆ K := by
    intro y hy
    obtain ⟨x, hx, z, hz, rfl⟩ :=
      phaseMollifyTest_tsupport_subset_sum φ hφ δ ψ hψ hy
    apply hballs x hx
    rw [Metric.mem_closedBall]
    simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
  have hpairEq : linearDriftDistributionPairing direction γ fK g =
      linearDriftDistributionPairing direction γ f g := by
    unfold linearDriftDistributionPairing
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      by_cases hy : y ∈ tsupport g
      · change fK y * (inner ℝ (linearDrift direction γ y) (gradient g y) -
            γ * (d : ℝ) * g y) =
          f y * (inner ℝ (linearDrift direction γ y) (gradient g y) -
            γ * (d : ℝ) * g y)
        rw [← hfK_eq y (hgsupp hy)]
      · have hgzero : g y = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
        have hfdzero : fderiv ℝ g y = 0 := fderiv_of_notMem_tsupport ℝ hy
        have hgradzero : gradient g y = 0 := by simp [gradient, hfdzero]
        simp [hgzero, hgradzero]
  have hcommEq (x : Phase d) (hx : x ∈ tsupport ψ) :
      commutator (fun z : ℝ × Phase d => f z.2) direction γ φ δ 0 x =
        commutator (fun z : ℝ × Phase d => fK z.2) direction γ φ δ 0 x := by
    have hxK : x ∈ K := hψK hx
    unfold commutator
    apply integral_congr_ae
    exact ae_of_all _ fun y => by
      by_cases hker : commutatorKernel direction γ φ δ (x-y) = 0
      · simp [hker]
      · have hy' : x-y ∈ tsupport (commutatorKernel direction γ φ δ) :=
          subset_tsupport _ (Function.mem_support.mpr hker)
        have hdist : dist (x-y) 0 ≤ δ.1 :=
          Metric.mem_closedBall.mp
            (commutatorKernel_tsupport_subset direction γ φ hφ δ hy')
        have hyball : y ∈ Metric.closedBall x δ.1 := by
          rw [Metric.mem_closedBall]
          simpa [dist_eq_norm, norm_sub_rev] using hdist
        have hyK : y ∈ K := hballs x hx hyball
        change (f y - f x) * commutatorKernel direction γ φ δ (x-y) =
          (fK y - fK x) * commutatorKernel direction γ φ δ (x-y)
        rw [← hfK_eq y hyK, ← hfK_eq x hxK]
  have hcommPair :
      ∫ x, ψ x * commutator (fun z : ℝ × Phase d => f z.2)
          direction γ φ δ 0 x ∂volume =
        ∫ x, ψ x * commutator (fun z : ℝ × Phase d => fK z.2)
          direction γ φ δ 0 x ∂volume := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ tsupport ψ
      · change ψ x * commutator (fun z : ℝ × Phase d => f z.2)
            direction γ φ δ 0 x = _
        rw [hcommEq x hx]
      · have hψzero : ψ x = 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
        simp [hψzero]
  have htestEq : g = fun y => ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume := by
    funext y
    change phaseMollify φ δ ψ y = _
    rw [phaseMollify_eq_convolution φ δ ψ, convolution_def]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      change ψ x * phaseMollifier φ δ (y-x) =
        ψ x * phaseMollifier φ δ (x-y)
      have harg : y-x = -(x-y) := by abel
      rw [harg, phaseMollifier_even φ hφ δ (x-y)]
  calc
    _ = ∫ x, ψ x * commutator (fun z : ℝ × Phase d => fK z.2)
          direction γ φ δ 0 x ∂volume := hcommPair
    _ = ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
          (gradient (phaseMollify φ δ fK) x) ∂volume -
        linearDriftDistributionPairing direction γ fK
          (fun y => ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume) :=
      kineticCommutatorPairing_integrable direction γ φ hφ δ fK hfK ψ hψ
    _ = ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
          (gradient (phaseMollify φ δ f) x) ∂volume -
        linearDriftDistributionPairing direction γ f
          (fun y => ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume) := by
      rw [← htestEq, hgradPair, hpairEq]

/-- The kinetic commutator has a mean-zero, compactly supported kernel with a uniform `L¹` bound,
and its spatial pairing is the drift derivative minus the distributional drift pairing (equation
(ca:eq:kinetic-commutator)). -/
theorem kineticCommutator {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (direction : GKEK.KineticOperatorDirection) (δ : {δ : ℝ // 0 < δ}),
        (∫ y, commutatorKernel direction γ φ δ y ∂volume = 0) ∧
        tsupport (commutatorKernel direction γ φ δ) ⊆ Metric.closedBall 0 δ.1 ∧
        ∫ y, |commutatorKernel direction γ φ δ y| ∂volume ≤ C₀ ∧
        ∀ I : Set ℝ, IsOpen I → ∀ D : Set (Phase d), IsOpen D →
          ∀ w : ℝ × Phase d → ℝ,
            LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w →
              ∀ᵐ t ∂(volume.restrict I), ∀ ψ : Phase d → ℝ,
                GKEK.IsPhaseTest ψ → tsupport ψ ⊆ phaseδInterior D δ.1 →
                  ∫ x, ψ x * commutator w direction γ φ δ t x ∂volume =
                    ∫ x, ψ x * inner ℝ (linearDrift direction γ x)
                      (gradient (phaseMollify φ δ (fun y => w (t,y))) x) ∂volume -
                    linearDriftDistributionPairing direction γ
                      (fun y => w (t,y))
                      (fun y => ∫ x, ψ x * phaseMollifier φ δ (x-y) ∂volume) := by
  obtain ⟨C₀, hC₀, hL1⟩ := commutatorKernel_uniformL1 γ φ hφ
  refine ⟨C₀, hC₀, ?_⟩
  intro direction δ
  refine ⟨commutatorKernel_meanZero direction γ φ hφ δ,
    commutatorKernel_support direction γ φ hφ δ, hL1 direction δ, ?_⟩
  intro I hI D hD w hw
  filter_upwards [ae_locallyMemLpOn_timeSlice hI hD hw] with t ht
  intro ψ hψ hψD
  exact kineticCommutatorPairingOnSlice hd γ hγ φ hφ direction δ D hD
    (fun y => w (t,y)) ht ψ hψ hψD

end GKEK.Internal.Cauchy

end
