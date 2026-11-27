/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.EqPoissonLogEquation
public import GeometricKineticEK.Helper.Wells.EqPoissonCutoffProperties
public import GeometricKineticEK.Helper.Cauchy.CaLemWeightedTests
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest.CutoffSquareData
public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest.MollifiedFluxLimits
public import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
public import TauCeti.Analysis.Sobolev.Mollification.Basic
public import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-! # Weighted weak form of the regularized logarithmic equation -/

@[expose] public noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Wells

private theorem poissonWeightedLogTest_gibbsDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hU_lip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hU_lip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  change Continuous (fun x : GKEK.Phase d =>
    Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact Real.continuous_exp.comp ((continuous_neg.div_const ε).comp (hUq.add hkin))

private theorem poissonWeightedLogTest_mollifier {d : ℕ} :
    ∃ ϑ : GKEK.Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
        (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
        ∫ q, ϑ q ∂volume = 1 := by
  let b : ContDiffBump (0 : GKEK.Pos d) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : GKEK.Pos d → ℝ := b.normed volume
  refine ⟨ϑ, b.contDiff_normed, b.hasCompactSupport_normed, ?_, ?_, ?_, b.integral_normed⟩
  · exact b.nonneg_normed
  · exact b.normed_neg
  · change tsupport (b.normed volume) ⊆ Metric.closedBall 0 1
    rw [b.tsupport_normed_eq]

private def poissonWeightedLogTestScaledKernel {d : ℕ}
    (ϑ : GKEK.Pos d → ℝ) (j : ℕ) : GKEK.Pos d → ℝ :=
  fun y => ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y)

private theorem poissonWeightedLogTest_smoothedPotential_contDiff {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ϑ : GKEK.Pos d → ℝ) (hϑ_smooth : ContDiff ℝ ∞ ϑ)
    (hϑ_support : tsupport ϑ ⊆ Metric.closedBall 0 1) (j : ℕ) :
    ContDiff ℝ ∞
      (GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) := by
  let η := poissonWeightedLogTestScaledKernel ϑ j
  let A : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  have hη_smooth : ContDiff ℝ ∞ η := by
    change ContDiff ℝ ∞ (fun y : GKEK.Pos d =>
      ((j : ℝ) + 1) ^ d * ϑ (((j : ℝ) + 1) • y))
    have hscale : ContDiff ℝ ∞ (fun y : GKEK.Pos d => ((j : ℝ) + 1) • y) :=
      ContDiff.const_smul _ contDiff_id
    exact (contDiff_const.mul (hϑ_smooth.comp hscale))
  have hη_support : Function.support η ⊆ Metric.closedBall 0 (1 / ((j : ℝ) + 1)) := by
    intro y hy
    have hθ : ϑ (((j : ℝ) + 1) • y) ≠ 0 := by
      intro hz
      apply hy
      simp [η, poissonWeightedLogTestScaledKernel, hz]
    have hts : ((j : ℝ) + 1) • y ∈ tsupport ϑ :=
      subset_tsupport ϑ (Function.mem_support.mpr hθ)
    have hball := hϑ_support hts
    have hn : 0 < (j : ℝ) + 1 := by positivity
    have hnorm : ‖((j : ℝ) + 1) • y‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hnorm' : ((j : ℝ) + 1) * ‖y‖ ≤ 1 := by
      simpa [norm_smul, Real.norm_of_nonneg hn.le] using hnorm
    have hy' : ‖y‖ ≤ 1 / ((j : ℝ) + 1) :=
      (le_div_iff₀ hn).2 (by nlinarith [hnorm'])
    simpa [Metric.mem_closedBall, dist_zero_right] using hy'
  have hη_compact : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : GKEK.Pos d) (1 / ((j : ℝ) + 1)))
      (fun y hy => hη_support hy)
  have hconv : ContDiff ℝ ∞ (η ⋆[A, volume] U) :=
    hη_compact.contDiff_convolution_left A hη_smooth
      hU_lip.continuous.locallyIntegrable
  have hEq : η ⋆[A, volume] U =
      GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ := by
    funext q
    simp [η, poissonWeightedLogTestScaledKernel, A,
      GKEK.Internal.Cauchy.smoothedPotential, convolution_def,
      smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
  simpa only [hEq] using hconv

private theorem poissonWeightedLogTest_weightedTest_isPhaseTest {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (ϑ : GKEK.Pos d → ℝ) (hϑ_smooth : ContDiff ℝ ∞ ϑ)
    (hϑ_support : tsupport ϑ ⊆ Metric.closedBall 0 1)
    (j : ℕ) (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.IsPhaseTest
      (GKEK.GibbsWeightedPhaseTest
        (GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩)
        ε .negativeExponent φ) := by
  let Uj := GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  have hUj : ContDiff ℝ ∞ Uj :=
    poissonWeightedLogTest_smoothedPotential_contDiff U hU_lip ϑ hϑ_smooth
      hϑ_support j
  have hq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
    have hq' : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
        WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x) :=
      (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    simpa [GKEK.Phase.q] using hq'
  have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
    have hp' : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
        WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d) x) :=
      (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    simpa [GKEK.Phase.p] using hp'
  have hkin : ContDiff ℝ ∞ (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) := by
    exact (contDiff_norm_sq ℝ).comp hp |>.div_const 2
  have hham : ContDiff ℝ ∞ (fun x : GKEK.Phase d => GKEK.ham Uj x) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d => Uj x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUj.comp hq).add hkin
  have hexp : ContDiff ℝ ∞
      (fun x : GKEK.Phase d => Real.exp ((-1 : ℝ) * GKEK.ham Uj x / ε)) := by
    exact Real.contDiff_exp.comp ((contDiff_const.mul hham).div_const ε)
  have hval : ContDiff ℝ ∞
      (GKEK.GibbsWeightedPhaseTest Uj ε .negativeExponent φ) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      φ x * Real.exp ((-1 : ℝ) * GKEK.ham Uj x / ε))
    exact hφ.1.mul hexp
  have htsupport : tsupport
      (GKEK.GibbsWeightedPhaseTest Uj ε .negativeExponent φ) ⊆ tsupport φ := by
    change tsupport (fun x : GKEK.Phase d =>
      φ x * Real.exp ((-1 : ℝ) * GKEK.ham Uj x / ε)) ⊆ tsupport φ
    exact tsupport_mul_subset_left
  have hcompact : HasCompactSupport
      (GKEK.GibbsWeightedPhaseTest Uj ε .negativeExponent φ) :=
    HasCompactSupport.of_support_subset_isCompact hφ.2
      (fun x hx => htsupport (subset_tsupport _ hx))
  exact ⟨hval, hcompact⟩

private noncomputable def poissonWeightedLogTestMomentumEmbedding {d : ℕ} :
    GKEK.Pos d →L[ℝ] GKEK.Phase d := by
  let E := WithLp.prodContinuousLinearEquiv (2 : ℝ≥0∞) ℝ
    (GKEK.Pos d) (GKEK.Pos d)
  exact E.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private theorem poissonWeightedLogTestMomentumEmbedding_apply {d : ℕ}
    (p : GKEK.Pos d) :
    poissonWeightedLogTestMomentumEmbedding p = GKEK.Phase.mk 0 p := by
  simp [poissonWeightedLogTestMomentumEmbedding, GKEK.Phase.mk,
    WithLp.prodContinuousLinearEquiv_symm_apply]

private theorem poissonWeightedLogTestMomentumSlice_hasFDeriv {d : ℕ}
    (q p : GKEK.Pos d) :
    HasFDerivAt (fun y : GKEK.Pos d => GKEK.Phase.mk q y)
      poissonWeightedLogTestMomentumEmbedding p := by
  have h := (poissonWeightedLogTestMomentumEmbedding (d := d)).hasFDerivAt (x := p)
  convert h.add_const (GKEK.Phase.mk q 0) using 1
  funext y
  rw [poissonWeightedLogTestMomentumEmbedding_apply]
  simp only [GKEK.Phase.mk]
  change WithLp.toLp 2 (q, y) =
    WithLp.toLp 2 (0, y) + WithLp.toLp 2 (q, 0)
  rw [← WithLp.toLp_add]
  congr 1
  ext <;> simp

private theorem poissonWeightedLogTest_phaseMomentumPartial_eq_fderiv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d)
    (hφ : DifferentiableAt ℝ φ x) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hE := poissonWeightedLogTestMomentumSlice_hasFDeriv x.q x.p
  have hpoint : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hφx : DifferentiableAt ℝ φ (GKEK.Phase.mk x.q x.p) := by
    simpa only [hpoint] using hφ
  have hcomp := hφx.hasFDerivAt.comp x.p hE
  have hderiv := hcomp.fderiv
  have hderiv' :
      fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p =
        fderiv ℝ φ (GKEK.Phase.mk x.q x.p) ∘L
          poissonWeightedLogTestMomentumEmbedding := by
    simpa only [Function.comp_def] using hderiv
  calc
    GKEK.phaseMomentumPartial φ i x =
        fderiv ℝ (fun p : GKEK.Pos d => φ (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := rfl
    _ = fderiv ℝ φ (GKEK.Phase.mk x.q x.p)
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      rw [hderiv']
      simp [poissonWeightedLogTestMomentumEmbedding_apply]

private theorem poissonWeightedLogTest_phaseMomentumPartial_contDiff {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ 1 (GKEK.phaseMomentumPartial φ i) := by
  have hF : ContDiff ℝ 1 (fun z : GKEK.Phase d × GKEK.Phase d =>
      fderiv ℝ φ z.1 z.2) := hφ.contDiff_fderiv_apply (m := 1) (by norm_num)
  let v := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hmap : ContDiff ℝ 1 (fun x : GKEK.Phase d => (x, v)) :=
    contDiff_id.prodMk contDiff_const
  have hright : ContDiff ℝ 1 (fun x : GKEK.Phase d => fderiv ℝ φ x v) := by
    simpa [Function.comp_def, v] using hF.comp hmap
  have heq : GKEK.phaseMomentumPartial φ i =
      fun x => fderiv ℝ φ x v := by
    funext x
    exact poissonWeightedLogTest_phaseMomentumPartial_eq_fderiv φ i x
      ((hφ.differentiable (by norm_num)).differentiableAt)
  rw [heq]
  exact hright

private theorem poissonWeightedLogTest_phaseMomentumPartial_contDiff_smooth {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (GKEK.phaseMomentumPartial φ i) := by
  have hF : ContDiff ℝ ∞
      (fun z : GKEK.Phase d × GKEK.Phase d => fderiv ℝ φ z.1 z.2) :=
    hφ.contDiff_fderiv_apply (m := ∞) (by simp)
  let v := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have hmap : ContDiff ℝ ∞ (fun x : GKEK.Phase d => (x, v)) :=
    contDiff_id.prodMk contDiff_const
  have hright : ContDiff ℝ ∞ (fun x : GKEK.Phase d => fderiv ℝ φ x v) := by
    simpa [Function.comp_def, v] using hF.comp hmap
  have heq : GKEK.phaseMomentumPartial φ i = fun x => fderiv ℝ φ x v := by
    funext x
    exact poissonWeightedLogTest_phaseMomentumPartial_eq_fderiv φ i x
      ((hφ.differentiable (by simp)).differentiableAt)
  rw [heq]
  exact hright

private theorem poissonWeightedLogTest_lapP_eq_sum_secondMomentumPartial {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : GKEK.Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d,
        GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial φ i) i x := by
  let f : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hmk : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm ∘
        fun p : GKEK.Pos d => (x.q, p))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff).comp
      (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ ∞ f := by
    exact hφ.comp hmk
  rw [GKEK.lapP]
  change Laplacian.laplacian f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    f (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x.p :=
    (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) x.p
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  have happ := fderiv_clm_apply (c := fun y : GKEK.Pos d => fderiv ℝ f y)
    (u := fun _ : GKEK.Pos d => e) hfd (differentiableAt_const e)
  have heval := congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L e) happ
  have hsecond :
      fderiv ℝ (fun y => fderiv ℝ f y e) x.p e =
        fderiv ℝ (fderiv ℝ f) x.p e e := by
    simpa using heval
  have hslice (p : GKEK.Pos d) :
      GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk x.q p) =
        fderiv ℝ f p e := by
    simp [GKEK.phaseMomentumPartial, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, f, e]
  change (fderiv ℝ (fderiv ℝ f) x.p e) e = _
  rw [← hsecond]
  have hfun :
      (fun p : GKEK.Pos d =>
        GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk x.q p)) =
        (fun p => fderiv ℝ f p e) := by
    funext p
    exact hslice p
  change fderiv ℝ
      (fun p : GKEK.Pos d => GKEK.phaseMomentumPartial φ i (GKEK.Phase.mk x.q p))
      x.p e = GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial φ i) i x
  rw [hfun]
  rfl

private theorem poissonWeightedLogTest_gradP_coordinate {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => φ z.2) (0, x) i =
      GKEK.phaseMomentumPartial φ i x := by
  rw [GKEK.gradP]
  let f : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  change gradient f x.p i = _
  calc
    gradient f x.p i = inner ℝ (gradient f x.p)
        (EuclideanSpace.single i (1 : ℝ)) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x.p (EuclideanSpace.single i 1) := inner_gradient_left
    _ = GKEK.phaseMomentumPartial φ i x := rfl

private theorem poissonWeightedLogTest_inner_eq_sum_coordinate_products {d : ℕ}
    (v w : GKEK.Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  let b : OrthonormalBasis (Fin d) ℝ (GKEK.Pos d) :=
    EuclideanSpace.basisFun (Fin d) ℝ
  calc
    inner ℝ v w = inner ℝ v (∑ i, inner ℝ (b i) w • b i) := by
      exact (congrArg (inner ℝ v) (b.sum_repr' w)).symm
    _ = ∑ i, inner ℝ (b i) w * inner ℝ v (b i) := by
      simp [inner_sum, inner_smul_right]
    _ = ∑ i, v i * w i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
        real_inner_comm]
      ring

private theorem poissonWeightedLogTest_locallyMemLpOn_to_locallyIntegrableOn
    {d : ℕ} (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (f : GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) :
    MeasureTheory.LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : volume K < (⊤ : ℝ≥0∞) := hK.measure_lt_top
  letI instPoissonWeightedLogTestFiniteMeasure :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

private theorem poissonWeightedLogTest_phaseMomentumPartial_tsupport {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (i : Fin d) :
    tsupport (GKEK.phaseMomentumPartial f i) ⊆ tsupport f := by
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  have heq : GKEK.phaseMomentumPartial f i = fun x => fderiv ℝ f x v := by
    funext x
    exact poissonWeightedLogTest_phaseMomentumPartial_eq_fderiv f i x
      ((hf.differentiable (by norm_num)).differentiableAt)
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ v

private theorem poissonWeightedLogTest_uniformlyConverges_tendstoUniformly
    {α : Type*} [PseudoMetricSpace α] (f : ℕ → α → ℝ) (g : α → ℝ)
    (h : GKEK.Internal.Cauchy.UniformlyConverges f g) :
    TendstoUniformly f g atTop := by
  dsimp [GKEK.Internal.Cauchy.UniformlyConverges] at h
  apply Metric.tendstoUniformly_iff.2
  intro η hη
  filter_upwards [h η hη] with n hn
  intro x
  simpa [Real.dist_eq, abs_sub_comm] using hn x

private theorem poissonWeightedLogTest_weightedPhaseMomentumFormula {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (a : GKEK.Phase d → ℝ)
    (ha : ContDiff ℝ 1 a) (i : Fin d) (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial
        (GKEK.GibbsWeightedPhaseTest U ε .negativeExponent a) i x =
      (GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε)) *
        Real.exp (-GKEK.ham U x / ε) := by
  let f : GKEK.Pos d → ℝ := fun p => a (GKEK.Phase.mk x.q p)
  let g : GKEK.Pos d → ℝ := fun p =>
    Real.exp ((-1 : ℝ) * GKEK.ham U (GKEK.Phase.mk x.q p) / ε)
  have hmk : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm ∘
        fun p : GKEK.Pos d => (x.q, p))
    exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff).comp
      (contDiff_const.prodMk contDiff_id)
  have hf : DifferentiableAt ℝ f x.p := by
    dsimp [f]
    exact (ha.differentiable (by norm_num)).differentiableAt.comp x.p
      (hmk.differentiable (by norm_num)).differentiableAt
  have hkin : HasFDerivAt (fun p : GKEK.Pos d => ‖p‖ ^ 2 / 2)
      (innerSL ℝ x.p) x.p := by
    convert (hasStrictFDerivAt_norm_sq x.p).hasFDerivAt.mul_const (2⁻¹) using 1
    · ext p
      simp [div_eq_mul_inv, mul_comm]
    · ext v
      simp only [smul_apply, smul_eq_mul]
      ring
  have hham : HasFDerivAt (fun p : GKEK.Pos d =>
      GKEK.ham U (GKEK.Phase.mk x.q p)) (innerSL ℝ x.p) x.p := by
    rw [show (fun p : GKEK.Pos d => GKEK.ham U (GKEK.Phase.mk x.q p)) =
        (fun p => U x.q + ‖p‖ ^ 2 / 2) by
      funext p
      simp [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]]
    exact hkin.const_add (U x.q)
  have harg : HasFDerivAt (fun p : GKEK.Pos d =>
      (-1 : ℝ) * GKEK.ham U (GKEK.Phase.mk x.q p) / ε)
      ((-ε⁻¹) • innerSL ℝ x.p) x.p := by
    convert (hham.const_mul (-ε⁻¹)) using 1
    · ext p
      simp [GKEK.ham, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      ring
  have hg' := harg.exp
  have hg : DifferentiableAt ℝ g x.p := by
    dsimp [g]
    exact hg'.differentiableAt
  rw [GKEK.phaseMomentumPartial]
  simp only [GKEK.GibbsWeightedPhaseTest, GKEK.GibbsTestSign.exponent]
  change fderiv ℝ (fun p : GKEK.Pos d =>
      a (GKEK.Phase.mk x.q p) *
        g p) x.p
      (EuclideanSpace.single i 1) = _
  change fderiv ℝ (fun p : GKEK.Pos d => f p * g p) x.p
      (EuclideanSpace.single i 1) = _
  rw [fderiv_fun_mul hf hg, hg'.fderiv]
  have hxmk : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp (2 : ℝ≥0∞) x
  have hval : f x.p = a x := by simpa [f] using congrArg a hxmk
  have hhamVal : GKEK.ham U (GKEK.Phase.mk x.q x.p) = GKEK.ham U x :=
    congrArg (GKEK.ham U) hxmk
  have hgval : g x.p = Real.exp (-GKEK.ham U x / ε) := by
    dsimp [g]
    rw [hhamVal]
    congr 1
    ring
  have hpartial : fderiv ℝ f x.p (EuclideanSpace.single i 1) =
      GKEK.phaseMomentumPartial a i x := rfl
  rw [hval, hgval, hhamVal]
  change _ + Real.exp (-GKEK.ham U x / ε) *
      fderiv ℝ f x.p (EuclideanSpace.single i 1) = _
  rw [hpartial]
  simp only [ContinuousLinearMap.coe_coe, smul_apply,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, one_mul,
    starRingEnd_apply, star_trivial]
  ring_nf

private theorem poissonWeightedLogTest_gibbsIntegralDensity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hU_lip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : MeasurableSet K)
    (f : GKEK.Phase d → ℝ) :
    (∫ x in K, f x ∂GKEK.gibbs U ε) =
      ∫ x in K, GKEK.gibbsDensity U ε x * f x ∂volume := by
  let ρ : GKEK.Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)
  have hρcont := poissonWeightedLogTest_gibbsDensityContinuous U ε hU_lip
  have hρ : AEMeasurable ρ (volume.restrict K) := by
    exact (hρcont.measurable.ennreal_ofReal).aemeasurable
  rw [GKEK.gibbs]
  change (∫ x in K, f x ∂volume.withDensity ρ) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρ
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top) f hK]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK] with x hx
  have hpositive : 0 < GKEK.gibbsDensity U ε x := by
    simp [GKEK.gibbsDensity, Real.exp_pos]
  change (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal • f x = _
  rw [ENNReal.toReal_ofReal hpositive.le]
  simp [smul_eq_mul]

private theorem poissonWeightedLogTest_integrable_gibbs_of_compact
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (hU_lip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) (f : GKEK.Phase d → ℝ)
    (hf : Integrable f (volume.restrict K)) (hzero : ∀ x ∉ K, f x = 0) :
    Integrable f (GKEK.gibbs U ε) := by
  let ρ := GKEK.gibbsDensity U ε
  have hρcont := poissonWeightedLogTest_gibbsDensityContinuous U ε hU_lip
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hρcont.continuousOn
  let C : ℝ := |B| + 1
  have hρbound : ∀ x ∈ K, ‖ρ x‖ ≤ C := by
    intro x hx
    exact le_trans (hB x hx) (by dsimp [C]; linarith [le_abs_self B])
  have hρfK : Integrable (fun x => ρ x * f x) (volume.restrict K) := by
    have hmul := hf.bdd_mul (c := C)
      (hρcont.measurable.aestronglyMeasurable.restrict) ?_
    · simpa [mul_comm] using hmul
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact hρbound x hx
  have hρf : Integrable (fun x => ρ x * f x) volume := by
    have hInd : Integrable (K.indicator (fun x => ρ x * f x)) volume :=
      (integrable_indicator_iff hK.measurableSet).2 hρfK
    have heq : K.indicator (fun x => ρ x * f x) = fun x => ρ x * f x := by
      funext x
      by_cases hx : x ∈ K
      · simp [hx]
      · simp [hx, hzero x hx]
    rw [heq] at hInd
    exact hInd
  have hρmeas : Measurable (fun x : GKEK.Phase d => ENNReal.ofReal (ρ x)) :=
    hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  rw [GKEK.gibbs]
  apply (integrable_withDensity_iff hρmeas hρtop).2
  have heq : (fun x : GKEK.Phase d => f x * (ENNReal.ofReal (ρ x)).toReal) =
      fun x => ρ x * f x := by
    funext x
    have hρnn : 0 ≤ ρ x := by
      simp only [ρ, GKEK.gibbsDensity]
      exact (Real.exp_pos _).le
    rw [ENNReal.toReal_ofReal hρnn]
    ring
  rw [heq]
  exact hρf

private theorem poissonWeightedLogTest_sourceIntegralLimit {d : ℕ}
    {D K : Set (GKEK.Phase d)} {S : GKEK.Phase d → ℝ}
    (hS : MeasureTheory.LocallyIntegrableOn S D volume)
    (hD : MeasurableSet D) (hK : IsCompact K) (hKD : K ⊆ D)
    (v : ℕ → GKEK.Phase d → ℝ) (hv_cont : ∀ j, Continuous (v j))
    (hvsupport : ∀ j, tsupport (v j) ⊆ K)
    (g : GKEK.Phase d → ℝ) (hg : Continuous g)
    (hconv : TendstoUniformly v g atTop) :
    Tendsto (fun j => ∫ x in D, S x * v j x ∂volume) atTop
      (𝓝 (∫ x in K, S x * g x ∂volume)) := by
  have hSint : Integrable S (volume.restrict K) :=
    hS.integrableOn_compact_subset hKD hK
  have hSnorm : Integrable (fun x => ‖S x‖) (volume.restrict K) := hSint.norm
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let C : ℝ := |B| + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hgBound : ∀ x ∈ K, ‖g x‖ ≤ C := by
    intro x hx
    exact le_trans (hB x hx) (by dsimp [C]; linarith [le_abs_self B])
  have hclose : ∀ᶠ j in atTop, ∀ x, dist (g x) (v j x) < 1 :=
    (Metric.tendstoUniformly_iff.1 hconv) 1 (by norm_num)
  let F : ℕ → GKEK.Phase d → ℝ := fun j x => S x * v j x
  let f : GKEK.Phase d → ℝ := fun x => S x * g x
  have hFmeas : ∀ᶠ j in atTop,
      AEStronglyMeasurable (F j) (volume.restrict K) := by
    filter_upwards [] with j
    exact hSint.aestronglyMeasurable.mul
      (hv_cont j).measurable.aestronglyMeasurable
  have hFbound : ∀ᶠ j in atTop, ∀ᵐ x ∂(volume.restrict K),
      ‖F j x‖ ≤ (fun x => ‖S x‖ * (C + 1)) x := by
    filter_upwards [hclose] with j hj
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hxK
    have hdiff : ‖v j x - g x‖ < 1 := by
      simpa [dist_eq_norm, norm_sub_rev] using hj x
    have hvbound : ‖v j x‖ ≤ ‖g x‖ + 1 := by
      calc
        ‖v j x‖ = ‖g x + (v j x - g x)‖ := by congr 1; abel
        _ ≤ ‖g x‖ + ‖v j x - g x‖ := norm_add_le _ _
        _ ≤ ‖g x‖ + 1 := by linarith
    calc
      ‖F j x‖ = ‖S x‖ * ‖v j x‖ := norm_mul _ _
      _ ≤ ‖S x‖ * (‖g x‖ + 1) := mul_le_mul_of_nonneg_left hvbound (norm_nonneg _)
      _ ≤ ‖S x‖ * (C + 1) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        nlinarith [hgBound x hxK]
  have hboundInt : Integrable (fun x : GKEK.Phase d => ‖S x‖ * (C + 1))
      (volume.restrict K) := by
    simpa [mul_assoc] using hSnorm.mul_const (C + 1)
  have hpoint : ∀ x, Tendsto (fun j => v j x) atTop (𝓝 (g x)) := by
    intro x
    apply Metric.tendsto_nhds.2
    intro η hη
    filter_upwards [(Metric.tendstoUniformly_iff.1 hconv) η hη] with j hj
    simpa [dist_comm] using hj x
  have hFlimit : ∀ᵐ x ∂(volume.restrict K), Tendsto (fun j => F j x) atTop (𝓝 (f x)) :=
    Filter.Eventually.of_forall fun x => by
      simpa [F, f] using (tendsto_const_nhds.mul (hpoint x))
  have hint := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => ‖S x‖ * (C + 1)) hFmeas hFbound hboundInt hFlimit
  have hrestrict (j : ℕ) :
      (∫ x in D, S x * v j x ∂volume) = ∫ x in K, S x * v j x ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD hKD
    intro x hx
    have hzero : v j x = 0 := by
      by_contra hne
      have hxTs : x ∈ tsupport (v j) := subset_tsupport (v j) (Function.mem_support.mpr hne)
      exact hx.2 (hvsupport j hxTs)
    simp [hzero]
  have hint' : Tendsto (fun j => ∫ x in K, S x * v j x ∂volume) atTop
      (𝓝 (∫ x in K, S x * g x ∂volume)) := by
    simpa [F, f] using hint
  simpa only [hrestrict] using hint'

private theorem poissonWeightedLogTest_weightedWeakMomentumIntegrationByParts
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (hε : 0 < ε) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (ψ : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D ψ G)
    (a : GKEK.Phase d → ℝ) (ha : GKEK.IsPhaseTest a)
    (haD : tsupport a ⊆ D) (i : Fin d) :
    ∫ x in D, ψ x *
        (GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε))
        ∂GKEK.gibbs U ε =
      -∫ x in D, G x i * a x ∂GKEK.gibbs U ε := by
  let K : Set (GKEK.Phase d) := tsupport a
  have hK : IsCompact K := ha.2
  have hKD : K ⊆ D := haD
  have hψloc := poissonWeightedLogTest_locallyMemLpOn_to_locallyIntegrableOn
    D hD ψ hG.2.2.1
  have hGcoordLp : GKEK.LocallyMemLpOn volume D (fun x => G x i) := by
    intro K' hK' hK'D
    exact (hG.2.2.2.1 K' hK' hK'D).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hGiloc := poissonWeightedLogTest_locallyMemLpOn_to_locallyIntegrableOn
    D hD (fun x => G x i) hGcoordLp
  obtain ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑint⟩ :=
    poissonWeightedLogTest_mollifier (d := d)
  have hϑ : ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1 :=
    ⟨hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑint⟩
  have hULip : LocallyLipschitzOn (GKEK.Phase.q '' D) U := hU_lip.locallyLipschitzOn
  have haC2 : GKEK.IsPhaseC2Test a :=
    ⟨ha.1.of_le (by norm_num), ha.2⟩
  let vj : ℕ → GKEK.Phase d → ℝ := fun j =>
    GKEK.GibbsWeightedPhaseTest
      (GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩)
      ε .negativeExponent a
  let v : GKEK.Phase d → ℝ := fun x =>
    a x * Real.exp
      (GKEK.GibbsTestSign.exponent .negativeExponent * GKEK.ham U x / ε)
  have hvSupport (j : ℕ) : tsupport (vj j) ⊆ K := by
    have h : tsupport (vj j) ⊆ tsupport a := by
      change tsupport (fun x : GKEK.Phase d =>
        a x * Real.exp
          (GKEK.GibbsTestSign.exponent .negativeExponent *
            GKEK.ham
              (GKEK.Internal.Cauchy.smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) x / ε))
        ⊆ tsupport a
      exact tsupport_mul_subset_left
    simpa [K] using h
  obtain ⟨N, happrox⟩ :=
    (((GKEK.Internal.Cauchy.weightedTests U 1 ε (by norm_num) hε).2.2.2.2)
      D hD K hK hKD hULip ϑ hϑ a haC2 haD .negativeExponent)
  have hvjTest (j : ℕ) : GKEK.IsPhaseTest (vj j) := by
    exact poissonWeightedLogTest_weightedTest_isPhaseTest U hU_lip ε ϑ
      hϑsmooth hϑsupport j a ha
  have hvjContinuous (j : ℕ) : Continuous (vj j) := (hvjTest j).1.continuous
  have hpartialSmooth (j : ℕ) :
      ContDiff ℝ 1 (GKEK.phaseMomentumPartial (vj j) i) := by
    exact poissonWeightedLogTest_phaseMomentumPartial_contDiff (vj j)
      (hvjTest j).1 i
  have hpartialContinuousSeq (j : ℕ) :
      Continuous (GKEK.phaseMomentumPartial (vj j) i) :=
    (hpartialSmooth j).continuous
  have hconvValue : GKEK.Internal.Cauchy.UniformlyConverges vj v := by
    exact happrox.2.1
  have hconvPartial : GKEK.Internal.Cauchy.UniformlyConverges
      (fun j x => GKEK.phaseMomentumPartial (vj j) i x)
      (fun x => GKEK.phaseMomentumPartial v i x) := by
    exact happrox.2.2.1 i
  have hpartialTendsto := poissonWeightedLogTest_uniformlyConverges_tendstoUniformly
    (fun j x => GKEK.phaseMomentumPartial (vj j) i x)
    (fun x => GKEK.phaseMomentumPartial v i x) hconvPartial
  have hpartialLimitContinuous :
      Continuous (fun x => GKEK.phaseMomentumPartial v i x) :=
    hpartialTendsto.continuous
      (Filter.Eventually.frequently (Filter.Eventually.of_forall hpartialContinuousSeq))
  have hlimitFormula (x : GKEK.Phase d) :
      GKEK.phaseMomentumPartial v i x =
        (GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε)) *
          GKEK.gibbsDensity U ε x := by
    have hvEq : v = GKEK.GibbsWeightedPhaseTest U ε .negativeExponent a := by
      funext y
      rfl
    rw [hvEq]
    simpa [GKEK.gibbsDensity] using
      poissonWeightedLogTest_weightedPhaseMomentumFormula U ε a
        (ha.1.of_le (by norm_num)) i x
  have hderivativeSupport (j : ℕ) :
      tsupport (GKEK.phaseMomentumPartial (vj j) i) ⊆ K :=
    (poissonWeightedLogTest_phaseMomentumPartial_tsupport (vj j)
      ((hvjTest j).1.of_le (by norm_num)) i).trans (hvSupport j)
  have hvalueTendsto := poissonWeightedLogTest_uniformlyConverges_tendstoUniformly
    vj v hconvValue
  have hweakSeq (j : ℕ) :
      (∫ x in D, ψ x * GKEK.phaseMomentumPartial (vj j) i x ∂volume) =
        -∫ x in D, G x i * vj j x ∂volume :=
    hG.2.2.2.2 (vj j) (hvjTest j) ((hvSupport j).trans hKD) i
  have hleftLimit := poissonWeightedLogTest_sourceIntegralLimit hψloc
    hD.measurableSet hK hKD
    (fun j x => GKEK.phaseMomentumPartial (vj j) i x)
    hpartialContinuousSeq hderivativeSupport
    (fun x => GKEK.phaseMomentumPartial v i x) hpartialLimitContinuous
    hpartialTendsto
  have hρcont := poissonWeightedLogTest_gibbsDensityContinuous U ε hU_lip
  have hvEqρ : v = fun x => a x * GKEK.gibbsDensity U ε x := by
    funext x
    dsimp [v, GKEK.gibbsDensity, GKEK.GibbsTestSign.exponent]
    congr 2
    ring
  have hvCont : Continuous v := by
    rw [hvEqρ]
    exact ha.1.continuous.mul hρcont
  have hrightLimit := poissonWeightedLogTest_sourceIntegralLimit hGiloc
    hD.measurableSet hK hKD vj hvjContinuous hvSupport v hvCont
    hvalueTendsto
  have hleftOnD : Tendsto
      (fun j => ∫ x in D, ψ x * GKEK.phaseMomentumPartial (vj j) i x ∂volume)
      atTop (𝓝 (∫ x in K, ψ x * GKEK.phaseMomentumPartial v i x ∂volume)) := hleftLimit
  have hrightOnD : Tendsto
      (fun j => -(∫ x in D, G x i * vj j x ∂volume))
      atTop (𝓝 (-(∫ x in K, G x i * v x ∂volume))) := by
    simpa using hrightLimit.neg
  have hseqEq : (fun j => ∫ x in D,
      ψ x * GKEK.phaseMomentumPartial (vj j) i x ∂volume) =
      (fun j => -(∫ x in D, G x i * vj j x ∂volume)) := by
    funext j
    exact hweakSeq j
  rw [hseqEq] at hleftOnD
  have hlimitEq :
      (∫ x in K, ψ x * GKEK.phaseMomentumPartial v i x ∂volume) =
        -∫ x in K, G x i * v x ∂volume :=
    tendsto_nhds_unique hleftOnD hrightOnD
  have hpartialASupport :
      tsupport (GKEK.phaseMomentumPartial a i) ⊆ K := by
    exact (poissonWeightedLogTest_phaseMomentumPartial_tsupport a
      (ha.1.of_le (by norm_num)) i).trans (by rfl)
  have hcoefSupport :
      tsupport (fun x : GKEK.Phase d =>
        GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε)) ⊆ K := by
    apply closure_minimal
    · intro x hx
      by_contra hxK
      have hxnotPartial : x ∉ tsupport (GKEK.phaseMomentumPartial a i) :=
        fun hxs => hxK (hpartialASupport hxs)
      have hxnotA : x ∉ tsupport a := by simpa [K] using hxK
      have hzeroPartial : GKEK.phaseMomentumPartial a i x = 0 :=
        Function.notMem_support.mp (fun hxs =>
          hxnotPartial (subset_tsupport _ hxs))
      have hzeroa : a x = 0 :=
        Function.notMem_support.mp (fun hxs => hxnotA (subset_tsupport a hxs))
      exact hx (by simp [hzeroPartial, hzeroa])
    · exact hK.isClosed
  letI instPoissonWeightedLogTestKMeasurable : MeasurableSet K := hK.isClosed.measurableSet
  have hleftKtoD :
      (∫ x in D, ψ x *
          (GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε))
          ∂GKEK.gibbs U ε) =
        ∫ x in K, ψ x *
          (GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε))
          ∂GKEK.gibbs U ε := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD
    intro x hx
    have hzero : GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε) = 0 := by
      by_contra hne
      have hxTs : x ∈ tsupport (fun y : GKEK.Phase d =>
          GKEK.phaseMomentumPartial a i y - a y * (y.p i / ε)) :=
        subset_tsupport _ (Function.mem_support.mpr hne)
      exact hx.2 (hcoefSupport hxTs)
    simp [hzero]
  have hrightKtoD :
      (∫ x in D, G x i * a x ∂GKEK.gibbs U ε) =
        ∫ x in K, G x i * a x ∂GKEK.gibbs U ε := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD
    intro x hx
    have hzero : a x = 0 := by
      by_contra hne
      have hxTs := subset_tsupport a (Function.mem_support.mpr hne)
      exact hx.2 (by simpa [K] using hxTs)
    simp [hzero]
  rw [hleftKtoD, hrightKtoD]
  rw [poissonWeightedLogTest_gibbsIntegralDensity U ε hU_lip
      instPoissonWeightedLogTestKMeasurable
      (fun x => ψ x * (GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε))),
    poissonWeightedLogTest_gibbsIntegralDensity U ε hU_lip
      instPoissonWeightedLogTestKMeasurable (fun x => G x i * a x)]
  calc
    (∫ x in K, GKEK.gibbsDensity U ε x *
        (ψ x * (GKEK.phaseMomentumPartial a i x - a x * (x.p i / ε))) ∂volume) =
      ∫ x in K, ψ x * GKEK.phaseMomentumPartial v i x ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem instPoissonWeightedLogTestKMeasurable] with x hx
        rw [hlimitFormula x]
        ring
    _ = -∫ x in K, GKEK.gibbsDensity U ε x * (G x i * a x) ∂volume := by
      calc
        (∫ x in K, ψ x * GKEK.phaseMomentumPartial v i x ∂volume) =
            -∫ x in K, G x i * v x ∂volume := hlimitEq
        _ = -∫ x in K, GKEK.gibbsDensity U ε x * (G x i * a x) ∂volume := by
          apply congrArg Neg.neg
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem instPoissonWeightedLogTestKMeasurable] with x hx
          rw [hvEqρ]
          ring

private theorem poissonWeightedLogTest_locallyFiniteDensity
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} (f : α → ℝ) (hf : LocallyIntegrable f μ) :
    IsLocallyFiniteMeasure (μ.withDensity fun x => ENNReal.ofReal |f x|) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨s, hs, hsInt⟩ := hf x
  obtain ⟨V, ⟨hxV, hVopen⟩, hVs⟩ := (nhds_basis_opens x).mem_iff.mp hs
  refine ⟨V, hVopen.mem_nhds hxV, ?_⟩
  rw [withDensity_apply _ hVopen.measurableSet]
  have hfinite := (hsInt.mono_set hVs).hasFiniteIntegral
  change (∫⁻ y, ‖f y‖ₑ ∂μ.restrict V) < ⊤ at hfinite
  have heq : (fun y => ENNReal.ofReal |f y|) = fun y => ‖f y‖ₑ := by
    funext y
    exact (Real.eNorm_eq_ofReal_abs (f y)).symm
  calc
    ∫⁻ y in V, ENNReal.ofReal |f y| ∂μ = ∫⁻ y in V, ‖f y‖ₑ ∂μ := by rw [heq]
    _ < ⊤ := hfinite

private noncomputable def poissonWeightedLogTestSourceDensityMeasure {d : ℕ}
    (D : Set (GKEK.Phase d)) (S ρ : GKEK.Phase d → ℝ) :
    Measure {x // x ∈ D} :=
  (Measure.comap Subtype.val volume).withDensity
    (fun x => ENNReal.ofReal (S x.val * ρ x.val))

private noncomputable def poissonWeightedLogTestSourceSignedMeasure {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (S ρ : GKEK.Phase d → ℝ)
    (hS : MeasureTheory.LocallyIntegrableOn S D volume)
    (hρ : ContinuousOn ρ D)
    (hNonneg : ∀ x ∈ D, 0 ≤ S x * ρ x) :
    GKEK.SignedRadonMeasureOn D := by
  let μ₀ : Measure {x // x ∈ D} := Measure.comap Subtype.val volume
  let f : {x // x ∈ D} → ℝ := fun x => S x.val * ρ x.val
  letI instPoissonWeightedLogTestSubtypeLocallyCompact :
      LocallyCompactSpace {x // x ∈ D} := hD.locallyCompactSpace
  have hρsub : Continuous (fun x : {x // x ∈ D} => ρ x.val) := by
    have hcont : ContinuousOn (fun x : {x // x ∈ D} => ρ x.val) Set.univ := by
      apply hρ.comp continuous_subtype_val.continuousOn
      intro x hx
      exact x.property
    simpa only [continuousOn_univ] using hcont
  have hSsub : LocallyIntegrable (fun x : {x // x ∈ D} => S x.val) μ₀ :=
    (locallyIntegrable_comap hD.measurableSet).2 hS
  have hfLoc : LocallyIntegrable f μ₀ := by
    dsimp [f]
    exact hSsub.mul_continuous hρsub
  have hNonneg' (x : {x // x ∈ D}) : 0 ≤ f x := hNonneg x.val x.property
  let μ : Measure {x // x ∈ D} := poissonWeightedLogTestSourceDensityMeasure D S ρ
  have hμlocal : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    rw [poissonWeightedLogTestSourceDensityMeasure]
    have hEq : (fun x : {x // x ∈ D} => ENNReal.ofReal (f x)) =
        fun x => ENNReal.ofReal |f x| := by
      funext x
      rw [abs_of_nonneg (hNonneg' x)]
    rw [hEq]
    exact poissonWeightedLogTest_locallyFiniteDensity f hfLoc
  letI : IsLocallyFiniteMeasure μ := hμlocal
  have hμregular : Measure.Regular μ := by
    dsimp [μ]
    infer_instance
  refine ⟨μ, 0, hμregular, ?_, ?_⟩
  · infer_instance
  · exact Measure.MutuallySingular.zero_right

private theorem poissonWeightedLogTest_sourceDensityIntegral {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (S ρ : GKEK.Phase d → ℝ)
    (hS : MeasureTheory.LocallyIntegrableOn S D volume)
    (hρ : ContinuousOn ρ D) (hNonneg : ∀ x ∈ D, 0 ≤ S x * ρ x)
    (φ : GKEK.Phase d → ℝ) :
    (∫ x : {x // x ∈ D}, φ x.val ∂
        poissonWeightedLogTestSourceDensityMeasure D S ρ) =
      ∫ x in D, S x * ρ x * φ x ∂volume := by
  let μ₀ : Measure {x // x ∈ D} := Measure.comap Subtype.val volume
  let f : {x // x ∈ D} → ℝ := fun x => S x.val * ρ x.val
  haveI instPoissonWeightedLogTestSubtypeLocallyCompact :
      LocallyCompactSpace {x // x ∈ D} := hD.locallyCompactSpace
  have hρsub : Continuous (fun x : {x // x ∈ D} => ρ x.val) := by
    have hcont : ContinuousOn (fun x : {x // x ∈ D} => ρ x.val) Set.univ := by
      apply hρ.comp continuous_subtype_val.continuousOn
      intro x hx
      exact x.property
    simpa only [continuousOn_univ] using hcont
  have hSsub : LocallyIntegrable (fun x : {x // x ∈ D} => S x.val) μ₀ :=
    (locallyIntegrable_comap hD.measurableSet).2 hS
  have hfLoc : LocallyIntegrable f μ₀ := by
    dsimp [f]
    exact hSsub.mul_continuous hρsub
  have hdenMeas : AEMeasurable (fun x : {x // x ∈ D} => ENNReal.ofReal (f x)) μ₀ :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable hfLoc.aestronglyMeasurable).aemeasurable
  change (∫ x : {x // x ∈ D}, φ x.val ∂
      μ₀.withDensity (fun x => ENNReal.ofReal (f x))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdenMeas
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hconvert :
      (∫ x : {x // x ∈ D}, f x * φ x.val ∂μ₀) =
        ∫ x in D, S x * ρ x * φ x ∂volume := by
    rw [integral_subtype_comap hD.measurableSet (fun x => S x * ρ x * φ x)]
  calc
    (∫ x : {x // x ∈ D}, (ENNReal.ofReal (f x)).toReal • φ x.val ∂μ₀) =
        ∫ x : {x // x ∈ D}, f x * φ x.val ∂μ₀ := by
      apply integral_congr_ae
      filter_upwards [] with x
      have hnonneg := hNonneg x.val x.property
      change (ENNReal.ofReal (f x)).toReal * φ x.val = f x * φ x.val
      rw [ENNReal.toReal_ofReal hnonneg]
    _ = ∫ x in D, S x * ρ x * φ x ∂volume := hconvert

private theorem poissonWeightedLogTest_sourcePairings {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (ε : ℝ) (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (S : GKEK.Phase d → ℝ) (hS : MeasureTheory.LocallyIntegrableOn S D volume)
    (hS_nonneg : ∀ x ∈ D, 0 ≤ S x)
    (φ : GKEK.Phase d → ℝ) :
    let ρ := GKEK.gibbsDensity U ε
    let hρ : ContinuousOn ρ D :=
      (poissonWeightedLogTest_gibbsDensityContinuous U ε hU_lip).continuousOn
    let σ := poissonWeightedLogTestSourceSignedMeasure D hD S ρ hS hρ
      (fun x hx => mul_nonneg (hS_nonneg x hx) (le_of_lt (Real.exp_pos _)))
    GKEK.OrdinaryPhaseSourcePairing σ U ε φ = ∫ x in D, S x * φ x ∂volume ∧
      GKEK.signedRadonPairing σ φ = ∫ x in D, S x * φ x ∂GKEK.gibbs U ε := by
  dsimp
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρ : ContinuousOn ρ D :=
    (poissonWeightedLogTest_gibbsDensityContinuous U ε hU_lip).continuousOn
  have hρpos (x : GKEK.Phase d) : 0 < ρ x := by
    simp [ρ, GKEK.gibbsDensity, Real.exp_pos]
  have hnonneg : ∀ x ∈ D, 0 ≤ S x * ρ x := by
    intro x hx
    exact mul_nonneg (hS_nonneg x hx) (hρpos x).le
  let σ := poissonWeightedLogTestSourceSignedMeasure D hD S ρ hS hρ hnonneg
  constructor
  · change GKEK.signedRadonPairing σ
      (fun x => φ x / GKEK.gibbsDensity U ε x) = _
    change (∫ x : {x // x ∈ D},
        (φ x.val / GKEK.gibbsDensity U ε x.val) ∂
          poissonWeightedLogTestSourceDensityMeasure D S ρ) -
      (∫ x : {x // x ∈ D},
        (φ x.val / GKEK.gibbsDensity U ε x.val) ∂(0 : Measure {x // x ∈ D})) = _
    simp only [integral_zero_measure, sub_zero]
    rw [poissonWeightedLogTest_sourceDensityIntegral D hD S ρ hS hρ hnonneg
      (fun x => φ x / ρ x)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hρx : ρ x ≠ 0 := ne_of_gt (hρpos x)
    field_simp [hρx]
  · change GKEK.signedRadonPairing σ φ = _
    change (∫ x : {x // x ∈ D}, φ x.val ∂
        poissonWeightedLogTestSourceDensityMeasure D S ρ) -
      (∫ x : {x // x ∈ D}, φ x.val ∂(0 : Measure {x // x ∈ D})) = _
    simp only [integral_zero_measure, sub_zero]
    rw [poissonWeightedLogTest_sourceDensityIntegral D hD S ρ hS hρ hnonneg φ]
    calc
      ∫ x in D, S x * ρ x * φ x ∂volume =
          ∫ x in D, GKEK.gibbsDensity U ε x * (S x * φ x) ∂volume := by
            apply integral_congr_ae
            filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
            simp only [ρ]
            ring
      _ = ∫ x in D, S x * φ x ∂GKEK.gibbs U ε :=
        (poissonWeightedLogTest_gibbsIntegralDensity U ε hU_lip
          hD.measurableSet (fun x => S x * φ x)).symm

private theorem poissonWeightedLogTest_smoothTestFluxIdentity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD : IsOpen D)
    (ψ : GKEK.Phase d → ℝ) (_hψ_localBound : ∀ K, IsCompact K → K ⊆ D →
      Bornology.IsBounded (ψ '' K)) (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D ψ G)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (hφD : tsupport φ ⊆ D) :
    GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε ψ φ =
      γ * ε * ∫ x in D,
        inner ℝ (G x) (GKEK.gradP (fun z => φ z.2) (0, x)) ∂GKEK.gibbs U ε +
      ∫ x in D, ψ x *
        (inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
          inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ z.2) (0, x)))
        ∂GKEK.gibbs U ε := by
  classical
  let K : Set (GKEK.Phase d) := tsupport φ
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.gibbsAdjointTestOperator .forward U γ ε (fun z => φ z.2) (0, x)
  let B : GKEK.Phase d → ℝ := fun x =>
    inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
      inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ z.2) (0, x))
  let a : Fin d → GKEK.Phase d → ℝ := fun i x =>
    GKEK.phaseMomentumPartial φ i x
  let c : Fin d → GKEK.Phase d → ℝ := fun i x =>
    (-γ * ε) * (GKEK.phaseMomentumPartial (a i) i x -
      a i x * (x.p i / ε))
  have hK : IsCompact K := hφ.2
  have hKD : K ⊆ D := hφD
  haveI instPoissonWeightedLogTestFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hψK : MemLp ψ 2 (volume.restrict K) := hG.2.2.1 K hK hKD
  have hψloc := poissonWeightedLogTest_locallyMemLpOn_to_locallyIntegrableOn
    D hD ψ hG.2.2.1
  have hρcont := poissonWeightedLogTest_gibbsDensityContinuous U ε hU_lip
  have hdata := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε D hD hU_lip.locallyLipschitzOn .forward φ hφ hφD
  obtain ⟨C, hC0, hC⟩ := hdata.2.2.2.2
  have hOmem : MemLp O 2 (volume.restrict K) := by
    apply MemLp.of_bound (hdata.1.aestronglyMeasurable.restrict) C
    filter_upwards [hC] with x hx
    simpa [O] using hx.1
  have hψOvol : Integrable (fun x => ψ x * O x) (volume.restrict K) :=
    hψK.integrable_mul hOmem
  have hOzero : ∀ x ∉ K, O x = 0 := by
    intro x hx
    have hxφ : x ∉ tsupport φ := by simpa [K] using hx
    have hxO : x ∉ tsupport O := by
      intro hxO
      exact hxφ (hdata.2.2.1 hxO)
    have hxO' : x ∉ Function.support O := fun hxS =>
      hxO (subset_tsupport O hxS)
    exact Function.notMem_support.mp hxO'
  have hψOgibbs : Integrable (fun x => ψ x * O x) μ :=
    poissonWeightedLogTest_integrable_gibbs_of_compact U ε hU_lip hK
      (fun x => ψ x * O x) hψOvol (fun x hx => by simp [hOzero x hx])
  have hpartialSmooth (i : Fin d) : ContDiff ℝ ∞ (a i) := by
    exact poissonWeightedLogTest_phaseMomentumPartial_contDiff_smooth φ hφ.1 i
  have hpartialSupport (i : Fin d) : tsupport (a i) ⊆ K := by
    exact poissonWeightedLogTest_phaseMomentumPartial_tsupport φ
      (hφ.1.of_le (by norm_num)) i
  have hsecondSmooth (i : Fin d) :
      ContDiff ℝ ∞ (GKEK.phaseMomentumPartial (a i) i) :=
    poissonWeightedLogTest_phaseMomentumPartial_contDiff_smooth (a i)
      (hpartialSmooth i) i
  have hpartialContinuous (i : Fin d) : Continuous (a i) := (hpartialSmooth i).continuous
  have hsecondContinuous (i : Fin d) :
      Continuous (GKEK.phaseMomentumPartial (a i) i) := (hsecondSmooth i).continuous
  have hpiContinuous (i : Fin d) : Continuous (fun x : GKEK.Phase d => x.p i) := by
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      have hp' : ContDiff ℝ 1 (fun x : GKEK.Phase d => (WithLp.ofLp x).2) := by
        let E := WithLp.prodContinuousLinearEquiv 2 ℝ
          (GKEK.Pos d) (GKEK.Pos d)
        exact ((ContinuousLinearMap.snd ℝ (GKEK.Pos d) (GKEK.Pos d)).comp
          E.toContinuousLinearMap).contDiff
      simpa [GKEK.Phase.p] using hp'.continuous
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hp
  have hcContinuous (i : Fin d) : Continuous (c i) := by
    apply continuous_const.mul
    apply (hsecondContinuous i).sub
    exact (hpartialContinuous i).mul (hpiContinuous i |>.div_const ε)
  have hczero (i : Fin d) : ∀ x ∉ K, c i x = 0 := by
    intro x hx
    have hxφ : x ∉ tsupport φ := by simpa [K] using hx
    have hzeroa : a i x = 0 := by
      apply Function.notMem_support.mp
      intro hxS
      exact hxφ ((hpartialSupport i) (subset_tsupport (a i) hxS))
    have hzeroaa : GKEK.phaseMomentumPartial (a i) i x = 0 := by
      apply Function.notMem_support.mp
      intro hxS
      have hsecondSupp := poissonWeightedLogTest_phaseMomentumPartial_tsupport
        (a i) ((hpartialSmooth i).of_le (by norm_num)) i
      exact hxφ ((hsecondSupp.trans (hpartialSupport i)) (subset_tsupport _ hxS))
    simp [c, hzeroa, hzeroaa]
  have hciψVol (i : Fin d) : Integrable (fun x => ψ x * c i x)
      (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hcContinuous i).continuousOn
    let C' := |C| + 1
    have hcBound : ∀ᵐ x ∂(volume.restrict K), ‖c i x‖ ≤ C' := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact le_trans (hC x hx) (by dsimp [C']; linarith [le_abs_self C])
    have hcMem : MemLp (c i) 2 (volume.restrict K) :=
      MemLp.of_bound ((hcContinuous i).aestronglyMeasurable.restrict) C' hcBound
    exact hψK.integrable_mul hcMem
  have hciψ (i : Fin d) : Integrable (fun x => ψ x * c i x) μ :=
    poissonWeightedLogTest_integrable_gibbs_of_compact U ε hU_lip hK
      (fun x => ψ x * c i x) (hciψVol i) (fun x hx => by
        rw [hczero i x hx]
        simp)
  have hψcSum : Integrable (fun x => ∑ i : Fin d, ψ x * c i x) μ := by
    apply MeasureTheory.integrable_finsetSum (Finset.univ : Finset (Fin d))
    intro i hi
    exact hciψ i
  have hψDiff : Integrable (fun x => ψ x * (∑ i : Fin d, c i x)) μ :=
    hψcSum.congr (Filter.Eventually.of_forall fun x => by
      exact (Finset.mul_sum (Finset.univ : Finset (Fin d))
        (fun i => c i x) (ψ x)).symm)
  have hOperatorFormula (x : GKEK.Phase d) :
      O x = B x + ∑ i : Fin d, c i x := by
    dsimp [O, B, GKEK.gibbsAdjointTestOperator, GKEK.adjOp]
    rw [inner_sub_left, inner_smul_left]
    rw [poissonWeightedLogTest_inner_eq_sum_coordinate_products
      (x.p : GKEK.Pos d) (GKEK.gradP (fun z => φ z.2) (0, x))]
    simp_rw [poissonWeightedLogTest_gradP_coordinate]
    rw [poissonWeightedLogTest_lapP_eq_sum_secondMomentumPartial φ
      (hφ.1.of_le (by norm_num)) x]
    simp only [c, a, starRingEnd_apply, star_trivial]
    rw [Finset.mul_sum, Finset.mul_sum]
    ring_nf
    let f : Fin d → ℝ := fun i => γ * (x.p i) * GKEK.phaseMomentumPartial φ i x
    let g : Fin d → ℝ := fun i =>
      γ * ε * GKEK.phaseMomentumPartial (GKEK.phaseMomentumPartial φ i) i x
    have hsumDiff : (∑ i : Fin d, (f i - g i)) =
        (∑ i : Fin d, f i) - (∑ i : Fin d, g i) := by
      simp [f, g, Finset.sum_sub_distrib]
    rw [add_sub_assoc, ← hsumDiff]
    have hsum : (∑ i : Fin d, (f i - g i)) =
        ∑ i : Fin d,
          (-γ * ε * GKEK.phaseMomentumPartial
            (GKEK.phaseMomentumPartial φ i) i x +
            γ * GKEK.phaseMomentumPartial φ i x * (x.p i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [f, g]
      field_simp [ne_of_gt hε]
      ring
    rw [hsum]
    field_simp [ne_of_gt hε]
  have hBψ : Integrable (fun x => ψ x * B x) μ := by
    have hop : Integrable (fun x => ψ x * O x) μ := hψOgibbs
    have hsub := hop.sub hψDiff
    have hpoint (x : GKEK.Phase d) : ψ x * B x =
        ψ x * O x - ψ x * (∑ i : Fin d, c i x) := by
      rw [hOperatorFormula x]
      ring
    exact hsub.congr (Filter.Eventually.of_forall fun x => (hpoint x).symm)
  have hGcoord (i : Fin d) : GKEK.LocallyMemLpOn volume D (fun x => G x i) := by
    intro K' hK' hK'D
    exact (hG.2.2.2.1 K' hK' hK'D).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hGcoordMem (i : Fin d) : MemLp (fun x => G x i) 2 (volume.restrict K) := by
    exact (hG.2.2.2.1 K hK hKD).continuousLinearMap_comp
      (EuclideanSpace.proj (𝕜 := ℝ) i)
  have hGaiVol (i : Fin d) : Integrable (fun x => G x i * a i x)
      (volume.restrict K) := by
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
      (hpartialContinuous i).continuousOn
    let C' := |C| + 1
    have haBound : ∀ᵐ x ∂(volume.restrict K), ‖a i x‖ ≤ C' := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      exact le_trans (hC x hx) (by dsimp [C']; linarith [le_abs_self C])
    have haMem : MemLp (a i) 2 (volume.restrict K) :=
      MemLp.of_bound ((hpartialContinuous i).aestronglyMeasurable.restrict) C' haBound
    exact hGcoordMem i |>.integrable_mul haMem
  have hGai (i : Fin d) : Integrable (fun x => G x i * a i x) μ :=
    poissonWeightedLogTest_integrable_gibbs_of_compact U ε hU_lip hK
      (fun x => G x i * a i x) (hGaiVol i) (by
        intro x hx
        have hzeroa : a i x = 0 := by
          apply Function.notMem_support.mp
          intro hxS
          exact hx ((hpartialSupport i) (subset_tsupport (a i) hxS))
        simp [hzeroa])
  have hGaiSum : Integrable (fun x => ∑ i : Fin d, G x i * a i x) μ := by
    apply MeasureTheory.integrable_finsetSum (Finset.univ : Finset (Fin d))
    intro i hi
    exact hGai i
  have hφIsTest (i : Fin d) : GKEK.IsPhaseTest (a i) := by
    refine ⟨hpartialSmooth i, ?_⟩
    exact HasCompactSupport.of_support_subset_isCompact hK
      (fun x hx => hpartialSupport i (subset_tsupport (a i) hx))
  have hIBP (i : Fin d) :
      ∫ x in D, ψ x *
        (GKEK.phaseMomentumPartial (a i) i x - a i x * (x.p i / ε)) ∂μ =
      -∫ x in D, G x i * a i x ∂μ := by
    exact poissonWeightedLogTest_weightedWeakMomentumIntegrationByParts
      U hU_lip ε hε D hD ψ G hG (a i) (hφIsTest i)
      ((hpartialSupport i).trans hKD) i
  have hciIBP (i : Fin d) :
      ∫ x in D, ψ x * c i x ∂μ =
        γ * ε * ∫ x in D, G x i * a i x ∂μ := by
    calc
      ∫ x in D, ψ x * c i x ∂μ =
          (-γ * ε) * ∫ x in D, ψ x *
            (GKEK.phaseMomentumPartial (a i) i x - a i x * (x.p i / ε)) ∂μ := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
        ring
      _ = (-γ * ε) * (-∫ x in D, G x i * a i x ∂μ) := by rw [hIBP i]
      _ = γ * ε * ∫ x in D, G x i * a i x ∂μ := by ring
  have hsumIBP :
      ∫ x in D, ψ x * (∑ i : Fin d, c i x) ∂μ =
        γ * ε * ∫ x in D, ∑ i : Fin d, G x i * a i x ∂μ := by
    have hleft : ∫ x in D, ψ x * (∑ i : Fin d, c i x) ∂μ =
        ∑ i : Fin d, ∫ x in D, ψ x * c i x ∂μ := by
      rw [show (fun x => ψ x * (∑ i : Fin d, c i x)) =
        fun x => ∑ i : Fin d, ψ x * c i x by funext x; rw [Finset.mul_sum]]
      have hh := MeasureTheory.integral_finsetSum (μ := μ.restrict D)
        (Finset.univ : Finset (Fin d))
        (f := fun i x => ψ x * c i x)
        (fun i hi => (hciψ i).mono_measure (Measure.restrict_le_self))
      simpa using hh
    have hright : ∫ x in D, (∑ i : Fin d, G x i * a i x) ∂μ =
        ∑ i : Fin d, ∫ x in D, G x i * a i x ∂μ := by
      have hh := MeasureTheory.integral_finsetSum (μ := μ.restrict D)
        (Finset.univ : Finset (Fin d))
        (f := fun i x => G x i * a i x)
        (fun i hi => (hGai i).mono_measure (Measure.restrict_le_self))
      simpa using hh
    rw [hleft, hright]
    simp_rw [hciIBP]
    rw [Finset.mul_sum]
  have hpairOp : GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε ψ φ =
      ∫ x in D, ψ x * O x ∂μ := by rfl
  have hoperatorSplit :
      ∫ x in D, ψ x * O x ∂μ =
        ∫ x in D, ψ x * B x ∂μ +
          ∫ x in D, ψ x * (∑ i : Fin d, c i x) ∂μ := by
    have hB_D := hBψ.mono_measure
      (Measure.restrict_le_self (μ := μ) (s := D))
    have hSum_D := hψDiff.mono_measure
      (Measure.restrict_le_self (μ := μ) (s := D))
    rw [← integral_add hB_D hSum_D]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    have hOp := hOperatorFormula x
    rw [hOp]
    ring
  have htargetG (x : GKEK.Phase d) :
      inner ℝ (G x) (GKEK.gradP (fun z => φ z.2) (0, x)) =
        ∑ i : Fin d, G x i * a i x := by
    rw [poissonWeightedLogTest_inner_eq_sum_coordinate_products]
    simp_rw [poissonWeightedLogTest_gradP_coordinate]
    rfl
  calc
    GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε ψ φ =
        ∫ x in D, ψ x * O x ∂μ := hpairOp
    _ = ∫ x in D, ψ x * B x ∂μ +
          ∫ x in D, ψ x * (∑ i : Fin d, c i x) ∂μ := hoperatorSplit
    _ = ∫ x in D, ψ x * B x ∂μ +
          γ * ε * ∫ x in D, ∑ i : Fin d, G x i * a i x ∂μ := by
        rw [hsumIBP]
    _ = γ * ε * ∫ x in D,
          inner ℝ (G x) (GKEK.gradP (fun z => φ z.2) (0, x)) ∂μ +
        ∫ x in D, ψ x * B x ∂μ := by
        have hGint : Integrable (fun x => ∑ i : Fin d, G x i * a i x)
            (μ.restrict D) := hGaiSum.mono_measure (Measure.restrict_le_self)
        have htarget : (fun x => inner ℝ (G x)
            (GKEK.gradP (fun z => φ z.2) (0, x))) =
            fun x => ∑ i : Fin d, G x i * a i x := by
          funext x
          exact htargetG x
        rw [show (∫ x in D, inner ℝ (G x)
            (GKEK.gradP (fun z => φ z.2) (0, x)) ∂μ) =
            ∫ x in D, ∑ i : Fin d, G x i * a i x ∂μ by rw [htarget]]
        ring
    _ = γ * ε * ∫ x in D,
          inner ℝ (G x) (GKEK.gradP (fun z => φ z.2) (0, x)) ∂μ +
        ∫ x in D, ψ x *
          (inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
            inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ z.2) (0, x))) ∂μ := rfl

/-- The ordinary logarithmic equation yields its Gibbs-weighted distributional formulation (the
weighted log test step in the proof of Theorem (thm:poisson-flatness)). This is the transfer step
before the momentum integration-by-parts identity. -/
theorem poisson_flatness_weighted_log_test_weighted_equation {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ) (hT_nonneg : ∀ x ∈ D, 0 ≤ T x)
    (δ : ℝ) (hδ : 0 < δ)
    (ψ : GKEK.Phase d → ℝ)
    (G : GKEK.Phase d → GKEK.Pos d) (S : GKEK.Phase d → ℝ)
    (hS : ∀ x ∈ D, S x = 1 / (T x + δ) + γ * ε * ‖G x‖ ^ 2)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε ψ S) :
    ∀ φ : GKEK.Phase d → ℝ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      ∫ x in D, φ x * S x ∂GKEK.gibbs U ε =
        GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε ψ φ := by
  have hS_nonneg : ∀ x ∈ D, 0 ≤ S x := by
    intro x hx
    rw [hS x hx]
    have hden : 0 < T x + δ := add_pos_of_nonneg_of_pos (hT_nonneg x hx) hδ
    positivity
  have hS_loc : MeasureTheory.LocallyIntegrableOn S D volume := hEq.2.2.1
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hρ : ContinuousOn ρ D :=
    (poissonWeightedLogTest_gibbsDensityContinuous U ε hU_lip).continuousOn
  have hρ_nonneg : ∀ x ∈ D, 0 ≤ S x * ρ x := by
    intro x hx
    exact mul_nonneg (hS_nonneg x hx) (le_of_lt (by
      simp [ρ, GKEK.gibbsDensity, Real.exp_pos]))
  let σ := poissonWeightedLogTestSourceSignedMeasure D hD_open S ρ hS_loc hρ hρ_nonneg
  have hpair := poissonWeightedLogTest_sourcePairings U hU_lip ε D hD_open S hS_loc
    hS_nonneg
  have hord : GKEK.OrdinaryDistributionEquationOn .forward D U γ ε ψ σ := by
    refine ⟨hD_open, hEq.2.1, ?_⟩
    intro φ hφ hφD
    rw [show GKEK.OrdinaryPhaseTestPairing .forward D U γ ε ψ φ =
      ∫ x in D, ψ x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume
        by rfl]
    rw [hEq.2.2.2 φ hφ hφD]
    have hsource := hpair φ
    exact hsource.1.symm
  have hUloc : LocallyLipschitzOn (GKEK.Phase.q '' D) U :=
    hU_lip.locallyLipschitzOn
  have hweighted := ((GKEK.Internal.Cauchy.weightedTests U γ ε hγ hε).1
    .forward D hD_open hUloc ψ hEq.2.1 σ).1.mpr hord
  intro φ hφ hφD
  have hsource := hpair φ
  calc
    ∫ x in D, φ x * S x ∂GKEK.gibbs U ε =
        ∫ x in D, S x * φ x ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hx
      ring
    _ = GKEK.signedRadonPairing σ φ := hsource.2.symm
    _ = GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε ψ φ :=
      (hweighted.2.2 φ hφ hφD).symm

/-- The smooth-test conjunct of the weighted log test step in the proof of Theorem
(thm:poisson-flatness), obtained from the ordinary logarithmic equation and the momentum integration
by parts formula. -/
theorem poisson_flatness_weighted_log_test_smooth_identity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ) (hT_nonneg : ∀ x ∈ D, 0 ≤ T x)
    (δ : ℝ) (hδ : 0 < δ)
    (ψ : GKEK.Phase d → ℝ) (_hψ : ∀ x ∈ D, ψ x = Real.log (T x + δ))
    (hψ_localBound : ∀ K, IsCompact K → K ⊆ D →
      Bornology.IsBounded (ψ '' K))
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D ψ G)
    (S : GKEK.Phase d → ℝ)
    (hS : ∀ x ∈ D, S x = 1 / (T x + δ) + γ * ε * ‖G x‖ ^ 2)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε ψ S) :
    ∀ φ : GKEK.Phase d → ℝ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      ∫ x in D, φ x * S x ∂GKEK.gibbs U ε =
        γ * ε * ∫ x in D,
          inner ℝ (G x) (GKEK.gradP (fun z => φ z.2) (0, x)) ∂GKEK.gibbs U ε +
        ∫ x in D, ψ x *
          (inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
            inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ z.2) (0, x)))
          ∂GKEK.gibbs U ε := by
  intro φ hφ hφD
  calc
    ∫ x in D, φ x * S x ∂GKEK.gibbs U ε =
        GKEK.GibbsWeightedPhaseTestPairing .forward D U γ ε ψ φ :=
      poisson_flatness_weighted_log_test_weighted_equation U hU_lip γ ε hγ hε
        D hD_open T hT_nonneg δ hδ ψ G S hS hEq φ hφ hφD
    _ = _ := poissonWeightedLogTest_smoothTestFluxIdentity U hU_lip γ ε hγ hε
      D hD_open ψ hψ_localBound G hG φ hφ hφD

/-- The weighted identity extends from smooth compact tests to the square of the compact Lipschitz
cutoff (the weighted log test step in the proof of Theorem (thm:poisson-flatness)). -/
theorem poisson_flatness_weighted_log_test {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ) (hT_nonneg : ∀ x ∈ D, 0 ≤ T x)
    (δ : ℝ) (hδ : 0 < δ)
    (ψ : GKEK.Phase d → ℝ) (hψ : ∀ x ∈ D, ψ x = Real.log (T x + δ))
    (hψ_localBound : ∀ K, IsCompact K → K ⊆ D → Bornology.IsBounded (ψ '' K))
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D ψ G)
    (S : GKEK.Phase d → ℝ)
    (hS : ∀ x ∈ D, S x = 1 / (T x + δ) + γ * ε * ‖G x‖ ^ 2)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε ψ S)
    (χ : GKEK.Phase d → ℝ) (Lχ : ℝ) (hLχ : 0 ≤ Lχ)
    (hχ_lipschitz : ∀ x y, |χ x - χ y| ≤ Lχ * dist x y)
    (hχ_compact : HasCompactSupport χ) (hχ_support : tsupport χ ⊆ D)
    (_hχ_fiber : ∀ q, ContDiff ℝ ∞ (fun p => χ (GKEK.Phase.mk q p)))
    (H : GKEK.Phase d → GKEK.Pos d)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ χ H)
    (hχ_transport : ∀ᵐ x ∂volume,
      (fderiv ℝ χ x) (GKEK.Phase.mk x.p (-gradient U x.q)) = 0) :
    (∀ φ : GKEK.Phase d → ℝ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      ∫ x in D, φ x * S x ∂GKEK.gibbs U ε =
        γ * ε * ∫ x in D,
          inner ℝ (G x) (GKEK.gradP (fun z => φ z.2) (0, x)) ∂GKEK.gibbs U ε +
        ∫ x in D, ψ x *
          (inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
            inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ z.2) (0, x)))
          ∂GKEK.gibbs U ε) ∧
      ∫ x in D, χ x ^ 2 * S x ∂GKEK.gibbs U ε =
        2 * γ * ε * ∫ x in D,
          χ x * inner ℝ (G x) (H x) ∂GKEK.gibbs U ε := by
  classical
  let LχNN : NNReal := ⟨Lχ, hLχ⟩
  have hχLip : LipschitzWith LχNN χ := LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq]
    change |χ x - χ y| ≤ (LχNN : ℝ) * dist x y
    rw [show (LχNN : ℝ) = Lχ by rfl]
    exact hχ_lipschitz x y
  refine ⟨?_, ?_⟩
  · exact poisson_flatness_weighted_log_test_smooth_identity U hU_lip γ ε hγ hε
      D hD_open T hT_nonneg δ hδ ψ hψ hψ_localBound G hG S hS hEq
  · let f : GKEK.Phase d → ℝ := fun x => χ x ^ 2
    have hSquare := GKEK.Internal.Wells.poisson_cutoff_square_data U hU_lip ε hε
      χ hχLip hχ_compact H hH hχ_transport
    change (∃ Lf : NNReal, LipschitzWith Lf f) ∧ HasCompactSupport f ∧
      tsupport f ⊆ tsupport χ ∧
      (∀ᵐ x ∂GKEK.gibbs U ε,
        (∀ v : GKEK.Pos d,
          fderiv ℝ f x (GKEK.Phase.mk 0 v) = 2 * (χ x * inner ℝ v (H x))) ∧
          fderiv ℝ f x (GKEK.Phase.mk x.p (-gradient U x.q)) = 0) at hSquare
    rcases hSquare with ⟨⟨Lf, hfLip⟩, hfcompact, hfsupport, hfderiv⟩
    have hfD : tsupport f ⊆ D := hfsupport.trans hχ_support
    have hSloc : LocallyIntegrableOn S D volume := hEq.2.2.1
    have hψloc : LocallyIntegrableOn ψ D volume :=
      poissonWeightedLogTest_locallyMemLpOn_to_locallyIntegrableOn D hD_open ψ
        hG.2.2.1
    have hψmeas : AEStronglyMeasurable ψ (volume.restrict D) :=
      hψloc.aestronglyMeasurable
    have hGlocal : GKEK.LocallyMemLpOn volume D G := hG.2.2.2.1
    obtain ⟨φ, hφdata, hsource, hdiff, htransport⟩ :=
      GKEK.Internal.Wells.exists_poisson_mollified_flux_limits U hU_lip ε hε D
        hD_open S hSloc ψ hψmeas hψ_localBound G hGlocal f hfLip hfcompact hfD
    have hidentity (n : ℕ) :
        (∫ x in D, φ n x * S x ∂GKEK.gibbs U ε) =
          γ * ε * (∫ x in D,
            inner ℝ (G x) (GKEK.gradP (fun z => φ n z.2) (0, x))
              ∂GKEK.gibbs U ε) +
            ∫ x in D, ψ x *
              (inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
                inner ℝ (gradient U x.q) (GKEK.gradP (fun z => φ n z.2) (0, x)))
              ∂GKEK.gibbs U ε :=
      poisson_flatness_weighted_log_test_smooth_identity U hU_lip γ ε hγ hε D
        hD_open T hT_nonneg δ hδ ψ hψ hψ_localBound G hG S hS hEq (φ n)
        (hφdata n).1 (hφdata n).2
    have hsum : Tendsto (fun n => γ * ε *
        (∫ x in D, inner ℝ (G x)
          (GKEK.gradP (fun z => φ n z.2) (0, x)) ∂GKEK.gibbs U ε) +
          ∫ x in D, ψ x *
            (inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
              inner ℝ (gradient U x.q)
                (GKEK.gradP (fun z => φ n z.2) (0, x)))
            ∂GKEK.gibbs U ε) atTop
        (𝓝 (γ * ε * (∫ x in D,
          fderiv ℝ f x (GKEK.Phase.mk 0 (G x)) ∂GKEK.gibbs U ε) +
          ∫ x in D, ψ x * fderiv ℝ f x
            (GKEK.Phase.mk x.p (-gradient U x.q)) ∂GKEK.gibbs U ε)) :=
      (tendsto_const_nhds.mul hdiff).add htransport
    have hsequence :
        (fun n => ∫ x in D, φ n x * S x ∂GKEK.gibbs U ε) =
          (fun n => γ * ε * (∫ x in D,
            inner ℝ (G x) (GKEK.gradP (fun z => φ n z.2) (0, x))
              ∂GKEK.gibbs U ε) +
            ∫ x in D, ψ x *
              (inner ℝ x.p (GKEK.gradQ (fun z => φ n z.2) (0, x)) -
                inner ℝ (gradient U x.q)
                  (GKEK.gradP (fun z => φ n z.2) (0, x)))
              ∂GKEK.gibbs U ε) := funext hidentity
    rw [hsequence] at hsource
    have hlimit := tendsto_nhds_unique hsource hsum
    have hdiffLimit :
        (∫ x in D, fderiv ℝ f x (GKEK.Phase.mk 0 (G x))
          ∂GKEK.gibbs U ε) =
          2 * (∫ x in D, χ x * inner ℝ (G x) (H x)
            ∂GKEK.gibbs U ε) := by
      calc
        _ = ∫ x in D, 2 * (χ x * inner ℝ (G x) (H x))
            ∂GKEK.gibbs U ε := by
              apply integral_congr_ae
              filter_upwards [ae_restrict_of_ae hfderiv] with x hx
              exact hx.1 (G x)
        _ = _ := by rw [integral_const_mul]
    have htransportZero :
        (∫ x in D, ψ x * fderiv ℝ f x
          (GKEK.Phase.mk x.p (-gradient U x.q)) ∂GKEK.gibbs U ε) = 0 := by
      calc
        _ = ∫ x in D, ψ x * 0 ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_of_ae hfderiv] with x hx
          rw [hx.2]
        _ = 0 := by simp
    rw [hdiffLimit, htransportZero] at hlimit
    calc
      ∫ x in D, χ x ^ 2 * S x ∂GKEK.gibbs U ε =
          γ * ε * (2 * ∫ x in D, χ x * inner ℝ (G x) (H x)
            ∂GKEK.gibbs U ε) + 0 := by simpa only [f] using hlimit
      _ = 2 * γ * ε * ∫ x in D, χ x * inner ℝ (G x) (H x)
          ∂GKEK.gibbs U ε := by ring


end GKEK.Internal.Wells

end
