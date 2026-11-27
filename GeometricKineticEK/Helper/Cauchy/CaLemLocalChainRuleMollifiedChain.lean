/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation
public import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightIdentities
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.Cutoffs
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CutoffKernels
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CutoffTimeTest
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.PrimitivePhaseJets
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.PrimitiveTime
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.PrimitiveAgreement
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CompactEquation
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.CompactLp
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.ScalarSourceLp
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.ForceLp
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.WeightedTime
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.WeightedSpace
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain.WeightedBalance

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Mollified local chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff ENNReal Convolution Pointwise Distributions Laplacian

namespace GKEK.Internal.Cauchy

private instance localChainRuleMollifiedChainCompactBallCompactSpace {d n : ℕ} :
    CompactSpace {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)} :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Phase d) (n : ℝ))

private instance localChainRuleMollifiedChainCompactBallNonempty {d n : ℕ} :
    Nonempty {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)} :=
  ⟨⟨0, by simp [Metric.mem_closedBall]⟩⟩

private theorem localChainRulePhaseMollifyCutoff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (χ f : Phase d → ℝ) (x : Phase d)
    (hχ : ∀ y ∈ Metric.closedBall x δ.1, χ y = 1) :
    phaseMollify φ δ (fun y => χ y * f y) x = phaseMollify φ δ f x := by
  unfold phaseMollify phaseMollifier
  apply MeasureTheory.integral_congr_ae
  filter_upwards with y
  by_cases hk : φ ((δ.1⁻¹) • (x - y)) = 0
  · simp [hk]
  · have hkernel : (δ.1⁻¹) ^ (2 * d) * φ ((δ.1⁻¹) • (x - y)) ≠ 0 := by
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero (ne_of_gt δ.2))) hk
    have hxSupport : (δ.1⁻¹) • (x - y) ∈ Function.support φ := by
      simpa only [Function.mem_support, ne_eq] using hk
    have hxTsupport : (δ.1⁻¹) • (x - y) ∈ tsupport φ := subset_tsupport φ hxSupport
    have hnorm : ‖(δ.1⁻¹) • (x - y)‖ ≤ 1 := by
      have := hφ.2.2.2.1 hxTsupport
      simpa only [Metric.mem_closedBall, dist_zero_right] using this
    have hscaled : ‖x - y‖ ≤ δ.1 := by
      have hinv : 0 < δ.1⁻¹ := inv_pos.mpr δ.2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hinv] at hnorm
      have hmul := mul_le_mul_of_nonneg_right hnorm δ.2.le
      have hinvδ : δ.1⁻¹ * δ.1 = 1 := inv_mul_cancel₀ δ.2.ne'
      nlinarith
    have hyball : y ∈ Metric.closedBall x δ.1 := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      calc
        ‖y - x‖ = ‖x - y‖ := norm_sub_rev _ _
        _ ≤ δ.1 := hscaled
    have hχy := hχ y hyball
    simp [hχy]

private theorem localChainRuleMollifierSpatialCutoff {d : ℕ}
    (D : Set (Phase d)) (hD : IsOpen D) (K₁ : Set (ℝ × Phase d))
    (hK₁ : IsCompact K₁) (δ : {δ : ℝ // 0 < δ})
    (hδ : ∀ z ∈ K₁, Metric.closedBall z.2 δ.1 ⊆ D) :
    ∃ χ : Phase d → ℝ,
      ContDiff ℝ ∞ χ ∧ Set.range χ ⊆ Icc (0 : ℝ) 1 ∧
        HasCompactSupport χ ∧ Function.support χ ⊆ D ∧
        tsupport χ ⊆ D ∧
        ∀ z ∈ K₁, ∀ y ∈ Metric.closedBall z.2 δ.1, χ y = 1 := by
  classical
  let P : Set (Phase d) := Prod.snd '' K₁
  have hPcompact : IsCompact P := hK₁.image continuous_snd
  let B : Set (Phase d) := Metric.cthickening δ.1 P
  have hBcompact : IsCompact B := hPcompact.cthickening
  have hBD : B ⊆ D := by
    intro y hy
    change Metric.infEDist y P ≤ ENNReal.ofReal δ.1 at hy
    by_cases hP : P.Nonempty
    · obtain ⟨x, hxP, hmin⟩ := hPcompact.exists_infEDist_eq_edist hP y
      have hdist : dist y x ≤ δ.1 := by
        rw [hmin] at hy
        rw [edist_dist] at hy
        exact (ENNReal.ofReal_le_ofReal_iff δ.2.le).1 hy
      change ∃ z ∈ K₁, z.2 = x at hxP
      rcases hxP with ⟨z, hz, hzx⟩
      apply hδ z hz
      rw [Metric.mem_closedBall]
      simpa [hzx] using hdist
    · have hPempty : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hP
      simp [hPempty] at hy
  obtain ⟨r, hrpos, hrD⟩ := hBcompact.exists_cthickening_subset_open hD hBD
  let O : Set (Phase d) := Metric.thickening r B
  have hOopen : IsOpen O := Metric.isOpen_thickening
  have hBsubsetO : B ⊆ O := by
    exact (subset_closure : B ⊆ closure B).trans (Metric.closure_subset_thickening hrpos B)
  have hBclosed : IsClosed B := Metric.isClosed_cthickening
  obtain ⟨χ, hχcd, hχrange, hχsupp, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hOopen hBclosed hBsubsetO
  have hRcompact : IsCompact (Metric.cthickening r B) := hBcompact.cthickening
  have hclosureO : closure O ⊆ Metric.cthickening r B :=
    Metric.closure_thickening_subset_cthickening r B
  have hclosureCompact : IsCompact (closure O) :=
    hRcompact.of_isClosed_subset isClosed_closure hclosureO
  have hχcompact : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact hclosureCompact (by
      rw [hχsupp]
      exact subset_closure)
  have hχD : Function.support χ ⊆ D := by
    rw [hχsupp]
    exact (Metric.thickening_subset_cthickening r B).trans hrD
  have hχtsupportD : tsupport χ ⊆ D := by
    change closure (Function.support χ) ⊆ D
    rw [hχsupp]
    exact hclosureO.trans hrD
  refine ⟨χ, hχcd, hχrange, hχcompact, hχD, ?_⟩
  refine ⟨hχtsupportD, ?_⟩
  intro z hz y hy
  apply hχone y |>.mp
  apply Metric.mem_cthickening_of_dist_le y z.2 δ.1 P ⟨z, hz, rfl⟩
  exact Metric.mem_closedBall.mp hy

set_option linter.style.haveILetI false in
set_option maxHeartbeats 350000 in
-- The compact-slice Fubini and convolution smoothness argument exceeds the default heartbeat cap.
/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): for fixed `δ`, a
compact spatial cutoff gives a representative agreeing a.e. with the phase convolution on `K₁` and
smooth in phase at every time. This supplies the spatial clauses of the mollified-chain witness. -/
theorem localChainRuleSpatialRepresentativeOnCompact {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (K₁ : Set (ℝ × Phase d)) (hK₁ : IsCompact K₁)
    (hK₁D : K₁ ⊆ I ×ˢ D)
    (u : ℝ × Phase d → ℝ)
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume)
      (I ×ˢ D) u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ})
    (hδ : ∀ z ∈ K₁, Metric.closedBall z.2 δ.1 ⊆ D) :
    ∃ uδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict K₁),
        uδ z = spacetimePhaseMollify φ δ u z.1 z.2) ∧
      ∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x)) := by
  classical
  obtain ⟨χ, hχcd, hχrange, hχcompact, _, hχtsupportD, hχone⟩ :=
    localChainRuleMollifierSpatialCutoff D hD K₁ hK₁ δ hδ
  let Kt : Set ℝ := Prod.fst '' K₁
  let C : Set (Phase d) := tsupport χ
  have hKtcompact : IsCompact Kt := hK₁.image continuous_fst
  have hKtI : Kt ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hK₁D hz).1
  obtain ⟨r, hrpos, hrI⟩ := hKtcompact.exists_cthickening_subset_open hI hKtI
  let J : Set ℝ := Metric.cthickening r Kt
  have hJcompact : IsCompact J := hKtcompact.cthickening
  have hJI : J ⊆ I := hrI
  have hKtJ : Kt ⊆ J := by
    exact Metric.self_subset_cthickening (δ := r) Kt
  have hK₁JC : K₁ ⊆ J ×ˢ C := by
    intro z hz
    refine ⟨hKtJ ⟨z, hz, rfl⟩, ?_⟩
    have hcenter : z.2 ∈ Metric.closedBall z.2 δ.1 := by
      rw [Metric.mem_closedBall, dist_self]
      exact δ.2.le
    have hχz : χ z.2 = 1 := hχone z hz z.2 hcenter
    exact subset_tsupport χ (Function.mem_support.mpr (by rw [hχz]; norm_num))
  have hCcompact : IsCompact C := hχcompact
  have hCsub : C ⊆ D := hχtsupportD
  have hJCcompact : IsCompact (J ×ˢ C) := hJcompact.prod hCcompact
  have hJCD : J ×ˢ C ⊆ I ×ˢ D := fun z hz => ⟨hJI hz.1, hCsub hz.2⟩
  let μt : Measure ℝ := volume.restrict J
  let μx : Measure (Phase d) := volume.restrict C
  have hJCfinite : (volume.prod volume) (J ×ˢ C) < ⊤ :=
    IsFiniteMeasureOnCompacts.lt_top_of_isCompact hJCcompact
  letI localChainRuleSpatialRepresentativeFiniteJC :
      IsFiniteMeasure ((volume.prod volume).restrict (J ×ˢ C)) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hJCfinite⟩
  have huMem : MemLp u 2
      ((volume.prod volume).restrict (J ×ˢ C)) := by
    have huLinf : MemLp u (⊤ : ℝ≥0∞)
        ((volume.prod volume).restrict (J ×ˢ C)) :=
      hbounded (J ×ˢ C) hJCcompact hJCD
    exact huLinf.mono_exponent (by norm_num)
  have huIntegrable : Integrable u
      ((volume.prod volume).restrict (J ×ˢ C)) :=
    huMem.integrable (by norm_num)
  have huProd : Integrable u (μt.prod μx) := by
    change Integrable u
      ((volume.restrict J).prod (volume.restrict C))
    rw [Measure.prod_restrict]
    exact huIntegrable
  have hχmeas : AEStronglyMeasurable (fun z : ℝ × Phase d => χ z.2) (μt.prod μx) :=
    (hχcd.continuous.comp continuous_snd).aestronglyMeasurable
  have hχnorm : ∀ᵐ z ∂(μt.prod μx), ‖χ z.2‖ ≤ 1 := by
    filter_upwards with z
    have hrange : χ z.2 ∈ Icc (0 : ℝ) 1 := hχrange (Set.mem_range_self z.2)
    rw [Real.norm_eq_abs, abs_of_nonneg hrange.1]
    exact hrange.2
  have hχuProd : Integrable (fun z : ℝ × Phase d => χ z.2 * u z) (μt.prod μx) :=
    huProd.bdd_mul hχmeas hχnorm
  have hχuSlice : ∀ᵐ t ∂μt,
      Integrable (fun y : Phase d => χ y * u (t, y)) μx :=
    hχuProd.prod_right_ae
  have hχuSupport (t : ℝ) :
      Function.support (fun y : Phase d => χ y * u (t, y)) ⊆ C := by
    intro y hy
    by_contra hyC
    have hχzero : χ y = 0 := by
      by_contra hχne
      exact hyC (subset_tsupport χ (Function.mem_support.mpr hχne))
    have hval : χ y * u (t, y) ≠ 0 := by
      simpa [Function.mem_support] using hy
    exact hval (by simp [hχzero])
  have hχuGlobal : ∀ᵐ t ∂μt,
      Integrable (fun y : Phase d => χ y * u (t, y)) volume := by
    filter_upwards [hχuSlice] with t ht
    exact (integrableOn_iff_integrable_of_support_subset (hχuSupport t)).mp ht
  let bad₀ : Set ℝ := {t | ¬ Integrable (fun y : Phase d => χ y * u (t, y)) volume}
  have hbadRestr : μt bad₀ = 0 := by
    exact ae_iff.mp hχuGlobal
  let bad : Set ℝ := toMeasurable μt bad₀
  have hbadMeas : MeasurableSet bad := measurableSet_toMeasurable μt bad₀
  have hbadμt : μt bad = 0 := by
    change μt (toMeasurable μt bad₀) = 0
    rw [measure_toMeasurable, hbadRestr]
  have hbadSuperset : bad₀ ⊆ bad := subset_toMeasurable μt bad₀
  have hbadprod : (μt.prod μx) (bad ×ˢ C) = 0 := by
    rw [Measure.prod_prod]
    simp [hbadμt]
  have hbadK₁ : ((volume.prod volume).restrict K₁)
      {z : ℝ × Phase d | z.1 ∈ bad} = 0 := by
    have hbadSetMeas : MeasurableSet {z : ℝ × Phase d | z.1 ∈ bad} :=
      hbadMeas.preimage measurable_fst
    have hbadCMeas : MeasurableSet (bad ×ˢ C) := hbadMeas.prod hCcompact.measurableSet
    rw [Measure.restrict_apply hbadSetMeas]
    apply le_antisymm
    · calc
        (volume.prod volume) ({z : ℝ × Phase d | z.1 ∈ bad} ∩ K₁) ≤
            (volume.prod volume) ((bad ×ˢ C) ∩ (J ×ˢ C)) := by
              apply measure_mono
              rintro z ⟨hzbad, hzK₁⟩
              exact ⟨⟨hzbad, (hK₁JC hzK₁).2⟩, hK₁JC hzK₁⟩
        _ = (μt.prod μx) (bad ×ˢ C) := by
          rw [Measure.prod_restrict, Measure.restrict_apply hbadCMeas]
        _ = 0 := hbadprod
    · exact bot_le
  have hgoodAE : ∀ᵐ z ∂((volume.prod volume).restrict K₁), z.1 ∉ bad := by
    rw [ae_iff]
    simpa using hbadK₁
  let uδ : ℝ × Phase d → ℝ := fun z =>
    if hInt : Integrable (fun y : Phase d => χ y * u (z.1, y)) volume then
      phaseMollify φ δ (fun y => χ y * u (z.1, y)) z.2 else 0
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hKernelCD : ContDiff ℝ ∞ (phaseMollifier φ δ) := by
    have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
      hφ.1.1.comp (by fun_prop)
    change ContDiff ℝ ∞
      (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
    exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp
  have huδSmooth (t : ℝ) : ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x)) := by
    by_cases ht : Integrable (fun y : Phase d => χ y * u (t, y)) volume
    · have hconv : phaseMollify φ δ (fun y => χ y * u (t, y)) =
          (fun y => χ y * u (t, y)) ⋆[ContinuousLinearMap.mul ℝ ℝ,
            volume] phaseMollifier φ δ := by
        funext x
        rfl
      rw [show (fun x : Phase d => uδ (t, x)) =
          phaseMollify φ δ (fun y => χ y * u (t, y)) by
            funext x
            simp [uδ, ht]]
      rw [hconv]
      exact hKernel.1.2.contDiff_convolution_right
        (ContinuousLinearMap.mul ℝ ℝ) ht.locallyIntegrable hKernelCD
    · simpa [uδ, ht] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase d => (0 : ℝ)))
  refine ⟨uδ, ?_, huδSmooth⟩
  filter_upwards [hgoodAE, ae_restrict_mem hK₁.measurableSet] with z hzgood hzK₁
  have hzJ : z.1 ∈ J := (hK₁JC hzK₁).1
  have hzC : z.2 ∈ C := (hK₁JC hzK₁).2
  have hznotbad : z.1 ∉ bad₀ := by
    intro hn
    exact hzgood (hbadSuperset hn)
  have hzInt : Integrable (fun y : Phase d => χ y * u (z.1, y)) volume := by
    by_contra hn
    exact hznotbad hn
  have huδz : uδ z = phaseMollify φ δ (fun y => χ y * u (z.1, y)) z.2 := by
    simp [uδ, hzInt]
  have hcut := localChainRulePhaseMollifyCutoff φ hφ δ χ
    (fun y => u (z.1, y)) z.2 (hχone z hzK₁) 
  change uδ z = phaseMollify φ δ (fun y => u (z.1, y)) z.2
  rw [huδz]
  exact hcut

private theorem localChainRuleIntegrableContinuousMapOfEval {K : Type*} [MetricSpace K]
    [CompactSpace K] [Nonempty K] (F : ℝ → ContinuousMap K ℝ)
    (hEval : ∀ x : K, Measurable (fun t => F t x)) (M : ℝ → ℝ)
    (hM : Integrable M volume)
    (hBound : ∀ᵐ t ∂volume, ∀ x : K, ‖F t x‖ ≤ M t) : Integrable F volume := by
  classical
  let ev : ContinuousMap K ℝ → ℕ → ℝ := fun f n => f (TopologicalSpace.denseSeq K n)
  have hevCont : Continuous ev := continuous_pi fun n => continuous_eval_const _
  have hevInj : Function.Injective ev := by
    intro f g hfg
    apply ContinuousMap.ext
    have hfun : (f : K → ℝ) ∘ TopologicalSpace.denseSeq K =
        (g : K → ℝ) ∘ TopologicalSpace.denseSeq K := hfg
    exact congrFun (DenseRange.equalizer (TopologicalSpace.denseRange_denseSeq K)
      f.continuous g.continuous hfun)
  have hev : MeasurableEmbedding ev := hevCont.measurableEmbedding hevInj
  have hEvalDense : ∀ n : ℕ, Measurable (fun t : ℝ => ev (F t) n) := by
    intro n
    simpa [ev] using hEval (TopologicalSpace.denseSeq K n)
  have hEvalPi : Measurable (ev ∘ F) := Measurable.of_eval hEvalDense
  have hF : Measurable F := hev.measurable_comp_iff.mp (by
    simpa [Function.comp_def] using hEvalPi)
  have hFae : AEStronglyMeasurable F volume := hF.aestronglyMeasurable
  apply hM.mono' hFae
  filter_upwards [hBound] with t ht
  exact (ContinuousMap.norm_le_of_nonempty (F t)).2 ht

private theorem localChainRuleCommonTimePrimitiveDerivative {d : ℕ}
    (D₀ : ℝ × Phase d → ℝ) (hmeas : Measurable D₀)
    (hcontinuous : ∀ t, Continuous (fun x => D₀ (t, x)))
    (hbound : ∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖D₀ (t, x)‖ ≤ M t) :
    ∀ᵐ t ∂volume, ∀ x : Phase d,
      HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, D₀ (τ, x) ∂volume) (D₀ (t, x)) t := by
  classical
  let K (n : ℕ) := {x : Phase d // x ∈ Metric.closedBall (0 : Phase d) (n : ℝ)}
  let F (n : ℕ) (t : ℝ) : ContinuousMap (K n) ℝ :=
    ⟨fun x => D₀ (t, x), (hcontinuous t).comp continuous_subtype_val⟩
  have hEval (n : ℕ) (x : K n) : Measurable (fun t : ℝ => F n t x) := by
    change Measurable (fun t : ℝ => D₀ (t, (x : Phase d)))
    exact hmeas.comp (continuous_id.prodMk continuous_const).measurable
  have hIntegrable (n : ℕ) : Integrable (F n) volume := by
    obtain ⟨M, hM, hBoundM⟩ := hbound n
    apply localChainRuleIntegrableContinuousMapOfEval (F n) (hEval n) M hM
    filter_upwards [hBoundM] with t ht
    intro x
    exact ht x x.property
  have hDerivative (n : ℕ) :
      ∀ᵐ t ∂volume, ∀ c : ℝ,
        HasDerivAt (fun s => ∫ τ in c..s, F n τ ∂volume) (F n t) t := by
    have hLocal : LocallyIntegrable (F n) volume := (hIntegrable n).locallyIntegrable
    exact LocallyIntegrable.ae_hasDerivAt_integral hLocal
  have hAll : ∀ᵐ t ∂volume, ∀ n : ℕ, ∀ x : K n,
      HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, D₀ (τ, x) ∂volume) (D₀ (t, x)) t := by
    rw [ae_all_iff]
    intro n
    filter_upwards [hDerivative n] with t ht
    intro x
    let L : ContinuousMap (K n) ℝ →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have hEvalDerivative :
        HasDerivAt (fun s => L (∫ τ in (0 : ℝ)..s, F n τ ∂volume)) (L (F n t)) t := by
      simpa [Function.comp_def] using (L.hasFDerivAt.comp t (ht 0)).hasDerivAt
    have hIntegralComm (s : ℝ) :
        L (∫ τ in (0 : ℝ)..s, F n τ ∂volume) =
          ∫ τ in (0 : ℝ)..s, D₀ (τ, x) ∂volume := by
      rw [← L.intervalIntegral_comp_comm (hIntegrable n).intervalIntegrable]
      simp [L, F]
    have hScalarDerivative :
        HasDerivAt (fun s => ∫ τ in (0 : ℝ)..s, D₀ (τ, x) ∂volume) (L (F n t)) t :=
      hEvalDerivative.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => (hIntegralComm s).symm)
    have hEvalValue : L (F n t) = D₀ (t, x) := by simp [L, F]
    rw [hEvalValue] at hScalarDerivative
    exact hScalarDerivative
  filter_upwards [hAll] with t ht
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt hn
  exact ht n ⟨x, hx⟩

private theorem localChainRuleTimePrimitiveIntervalFTC {d : ℕ}
    (D₀ : ℝ × Phase d → ℝ) (hmeas : Measurable D₀)
    (hbound : ∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖D₀ (t, x)‖ ≤ M t)
    (c : Phase d → ℝ) (x : Phase d) (a b : ℝ) (hab : a ≤ b) :
    ContinuousOn (fun t => c x + ∫ τ in (0 : ℝ)..t, D₀ (τ, x) ∂volume) (Icc a b) ∧
      IntervalIntegrable (fun t => D₀ (t, x)) volume a b ∧
      c x + ∫ t in (0 : ℝ)..b, D₀ (t, x) ∂volume =
        c x + ∫ t in (0 : ℝ)..a, D₀ (t, x) ∂volume +
          ∫ t in Icc a b, D₀ (t, x) ∂volume := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt hn
  obtain ⟨M, hM, hMbound⟩ := hbound n
  have hD₀meas : Measurable (fun t : ℝ => D₀ (t, x)) :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  have hD₀integrable : Integrable (fun t : ℝ => D₀ (t, x)) volume :=
    hM.mono' hD₀meas.aestronglyMeasurable (hMbound.mono fun t ht => ht x hx)
  have hD₀interval (u v : ℝ) :
      IntervalIntegrable (fun t => D₀ (t, x)) volume u v :=
    hD₀integrable.intervalIntegrable
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hD₀interval 0 a) (hD₀interval a b)
  have hD₀Icc : IntegrableOn (fun t => D₀ (t, x)) (uIcc a b) volume := by
    rw [uIcc_of_le hab]
    exact hD₀integrable.integrableOn.mono_set (subset_univ _)
  have hcontAux : ContinuousOn (fun t => ∫ τ in a..t, D₀ (τ, x) ∂volume) (Icc a b) :=
    by simpa [uIcc_of_le hab] using
      (intervalIntegral.continuousOn_primitive_interval hD₀Icc)
  have hcontShifted : ContinuousOn
      (fun t => (c x + ∫ τ in (0 : ℝ)..a, D₀ (τ, x) ∂volume) +
        ∫ τ in a..t, D₀ (τ, x) ∂volume) (Icc a b) :=
    continuousOn_const.add hcontAux
  have hEqFun :
      (fun t => c x + ∫ τ in (0 : ℝ)..t, D₀ (τ, x) ∂volume) =
        (fun t => (c x + ∫ τ in (0 : ℝ)..a, D₀ (τ, x) ∂volume) +
          ∫ τ in a..t, D₀ (τ, x) ∂volume) := by
    funext t
    have haddt := intervalIntegral.integral_add_adjacent_intervals
      (hD₀interval 0 a) (hD₀interval a t)
    calc
      c x + ∫ τ in (0 : ℝ)..t, D₀ (τ, x) ∂volume =
          c x + (∫ τ in (0 : ℝ)..a, D₀ (τ, x) ∂volume +
            ∫ τ in a..t, D₀ (τ, x) ∂volume) := by rw [haddt]
      _ = (c x + ∫ τ in (0 : ℝ)..a, D₀ (τ, x) ∂volume) +
            ∫ τ in a..t, D₀ (τ, x) ∂volume := by ring
  refine ⟨?_, hD₀interval a b, ?_⟩
  · rw [hEqFun]
    exact hcontShifted
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  calc
    c x + ∫ t in (0 : ℝ)..b, D₀ (t, x) ∂volume =
        c x + (∫ t in (0 : ℝ)..a, D₀ (t, x) ∂volume +
          ∫ t in a..b, D₀ (t, x) ∂volume) := by rw [hadd]
    _ = _ := by ring

private theorem localChainRuleIntegralEqOfTSupportSubset {f : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hfs : tsupport f ⊆ s) :
    ∫ t, f t ∂volume = ∫ t in s, f t ∂volume := by
  have hEq : f =ᵐ[volume] s.indicator f := by
    filter_upwards [] with t
    by_cases ht : t ∈ s
    · simp [ht]
    · have hnot : t ∉ tsupport f := fun h => ht (hfs h)
      have hnotSupport : t ∉ Function.support f := by
        intro h
        exact hnot (subset_tsupport (f := f) h)
      simp [Set.indicator, ht, Function.notMem_support.mp hnotSupport]
  rw [← MeasureTheory.integral_indicator hs]
  exact MeasureTheory.integral_congr_ae hEq

private theorem localChainRuleWeakLineDerivativeOfTestIdentity {a b : ℝ}
    (f g : ℝ → ℝ)
    (hf : LocallyIntegrableOn f (Ioo a b) volume)
    (hg : LocallyIntegrableOn g (Ioo a b) volume)
    (hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ Ioo a b →
      ∫ t in Ioo a b, -(deriv θ t * f t) ∂volume =
        ∫ t in Ioo a b, θ t * g t ∂volume) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1 := by
  classical
  apply TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
  refine ⟨inferInstance, hf, hg, fun ψ => ?_⟩
  let θ : ℝ → ℝ := ψ
  have hθcd : ContDiff ℝ ∞ θ := by simpa [θ] using ψ.contDiff
  have hθcompact : HasCompactSupport θ := by simpa [θ] using ψ.hasCompactSupport
  have hθsupport : tsupport θ ⊆ Ioo a b := by simpa [θ] using ψ.tsupport_subset
  have hDsupport : tsupport (deriv θ) ⊆ Ioo a b :=
    tsupport_deriv_subset.trans hθsupport
  have hprodD : tsupport (fun t => deriv θ t * f t) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hDsupport
  have hprodG : tsupport (fun t => θ t * g t) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hθsupport
  have hD := localChainRuleIntegralEqOfTSupportSubset measurableSet_Ioo hprodD
  have hG := localChainRuleIntegralEqOfTSupportSubset measurableSet_Ioo hprodG
  have htest := hidentity θ hθcd hθcompact hθsupport
  have htest' :
      ∫ t in Ioo a b, deriv θ t * f t ∂volume =
        -(∫ t in Ioo a b, θ t * g t ∂volume) := by
    calc
      _ = -∫ t in Ioo a b, -(deriv θ t * f t) ∂volume := by
        simp [MeasureTheory.integral_neg]
      _ = _ := congrArg Neg.neg htest
  have hline (t : ℝ) : lineDeriv ℝ (ψ : ℝ → ℝ) t 1 = deriv θ t := by
    dsimp [θ, lineDeriv]
    simpa using (deriv_comp_const_add (ψ : ℝ → ℝ) t 0)
  calc
    ∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • f t ∂volume =
        ∫ t, deriv θ t * f t ∂volume := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          rw [hline t]
          simp [smul_eq_mul]
    _ = ∫ t in Ioo a b, deriv θ t * f t ∂volume := hD
    _ = -(∫ t in Ioo a b, θ t * g t ∂volume) := htest'
    _ = -(∫ t, (ψ t) • g t ∂volume) := by
      rw [← hG]
      simp [θ, smul_eq_mul]

private theorem localChainRuleWeakDerivativeContinuousRepresentative
    {a b : ℝ} (f g : ℝ → ℝ)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ f g 1)
    (hg : IntegrableOn g (Ioo a b) volume) (hab : a ≤ b) :
    ∃ v : ℝ → ℝ,
      ContinuousOn v (Icc a b) ∧
      f =ᵐ[volume.restrict (Ioo a b)] v ∧
      ∀ᵐ t ∂(volume.restrict (Ioo a b)), HasDerivAt v (g t) t := by
  obtain ⟨v, hvcont, hveq⟩ := hweak.exists_continuousOn_ae_eq hg
  have hderiv := hweak.ae_hasDerivAt (hvcont.mono Ioo_subset_Icc_self) hveq hab
  have hderiv' : ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      HasDerivAt v (g t) t := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv] with t ht htI
    apply ht
    simpa [uIoc_of_le hab] using
      (show t ∈ Ioc a b from ⟨htI.1, htI.2.le⟩)
  exact ⟨v, hvcont, hveq, hderiv'⟩

private theorem localChainRuleGradientScale {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : ℝ) (f : E → ℝ) (x : E) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => c * f y) x = c • gradient f x := by
  unfold gradient
  rw [fderiv_const_mul hf c]
  simp

private theorem localChainRuleKernelProductAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (θ : ℝ → ℝ) (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (x : Phase d) (t : ℝ) (y : Phase d) :
    GKEK.spacetimeLebesgueAdjointFor direction U γ ε
        (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.phaseLebesgueAdjointFor direction U γ ε
        (fun y₀ => k (x - y₀)) y := by
  have hphaseQ : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q y.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, y.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hphaseP : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk y.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (y.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hargQ : ContDiff ℝ ∞ (fun q : Pos d => x - Phase.mk q y.p) :=
    contDiff_const.sub hphaseQ
  have hargP : ContDiff ℝ ∞ (fun p : Pos d => x - Phase.mk y.q p) :=
    contDiff_const.sub hphaseP
  have hkQ : ContDiff ℝ ∞ (fun q : Pos d => k (x - Phase.mk q y.p)) := hk.comp hargQ
  have hkP : ContDiff ℝ ∞ (fun p : Pos d => k (x - Phase.mk y.q p)) := hk.comp hargP
  have hq : GKEK.gradQ
      (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradQ (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun q : Pos d => θ t * k (x - Phase.mk q y.p)) y.q = _
    exact localChainRuleGradientScale (θ t) _ y.q
      ((hkQ.differentiable (by norm_num)) y.q)
  have hp : GKEK.gradP
      (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    exact localChainRuleGradientScale (θ t) _ y.p
      ((hkP.differentiable (by norm_num)) y.p)
  have hlap : GKEK.lapP
      (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.lapP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change Δ (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ)
      (f := fun p : Pos d => k (x - Phase.mk y.q p)) (x := y.p) (θ t)
      (hkP.contDiffAt.of_le (by simp))
    have hfun : (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) =
        θ t • (fun p : Pos d => k (x - Phase.mk y.q p)) := by
      funext p
      simp
    rw [hfun]
    simpa [GKEK.lapP] using h
  cases direction <;>
    simp only [GKEK.spacetimeLebesgueAdjointFor, GKEK.phaseLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjointFor] <;>
    rw [hq, hp, hlap] <;>
    simp only [real_inner_smul_right, GKEK.spatialLebesgueAdjoint,
      GKEK.spatialLebesgueAdjointOfAdjOp] <;> ring_nf

private theorem localChainRuleProductWeakTest {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθI : tsupport θ ⊆ I) (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D)
    (u s : ℝ × Phase d → ℝ)
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume)) :
    ((GKEK.IsSmoothCompactTimePhaseTest
        (fun z => θ z.1 * phaseMollifier φ δ (x - z.2)) ∧
      tsupport (fun z => θ z.1 * phaseMollifier φ δ (x - z.2)) ⊆ I ×ˢ D) ∧
      tsupport (fun z => θ z.1 * phaseMollifier φ δ (x - z.2)) ⊆
        tsupport θ ×ˢ Metric.closedBall x δ.1) ∧
    (∫ z in I ×ˢ D, u z *
        (-(deriv θ z.1 * phaseMollifier φ δ (x - z.2)) -
          θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε
            (fun y => phaseMollifier φ δ (x - y)) z.2)
        ∂(volume.prod volume) =
      ∫ z in I ×ˢ D,
        s z * (θ z.1 * phaseMollifier φ δ (x - z.2)) ∂(volume.prod volume)) := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  let κ : Phase d → ℝ := fun y => k (x - y)
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * κ z.2
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hk : ContDiff ℝ ∞ k := hKernel.1.1
  have hκ : ContDiff ℝ ∞ κ := hk.comp (by fun_prop)
  have hκSupport : tsupport κ ⊆ Metric.closedBall x δ.1 := by
    change closure (Function.support κ) ⊆ Metric.closedBall x δ.1
    apply closure_minimal
    · intro y hy
      have hyKernel : x - y ∈ Function.support k := by
        simpa [κ] using hy
      have hysupport : x - y ∈ tsupport k := subset_tsupport k hyKernel
      have hyball := hKernel.2.1 hysupport
      have hnorm : ‖x - y‖ ≤ δ.1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hyball
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    · exact Metric.isClosed_closedBall
  have hTcompact : IsCompact (tsupport θ) := hθc
  have hBcompact : IsCompact (Metric.closedBall x δ.1) := isCompact_closedBall x δ.1
  have hProdCompact : IsCompact (tsupport θ ×ˢ Metric.closedBall x δ.1) :=
    hTcompact.prod hBcompact
  have hProdClosed : IsClosed (tsupport θ ×ˢ Metric.closedBall x δ.1) :=
    hProdCompact.isClosed
  have hψSupport : Function.support ψ ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 := by
    intro z hz
    have hzprod : θ z.1 * κ z.2 ≠ 0 := by
      simpa [Function.mem_support, ψ] using hz
    have hθne : θ z.1 ≠ 0 := fun hzero => hzprod (by simp [hzero])
    have hκne : κ z.2 ≠ 0 := fun hzero => hzprod (by simp [hzero])
    exact ⟨subset_tsupport θ (Function.mem_support.mpr hθne),
      hκSupport (subset_tsupport κ (Function.mem_support.mpr hκne))⟩
  have hψtsupport : tsupport ψ ⊆ tsupport θ ×ˢ Metric.closedBall x δ.1 :=
    closure_minimal hψSupport hProdClosed
  have hψc : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact hProdCompact hψSupport
  have hψcd : ContDiff ℝ ∞ ψ := by
    dsimp [ψ, κ]
    exact (hθ.comp (by fun_prop)).mul
      (hκ.comp (by fun_prop))
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := ⟨hψcd, hψc⟩
  have hψD : tsupport ψ ⊆ I ×ˢ D := by
    intro z hz
    have hzProd := hψtsupport hz
    exact ⟨hθI hzProd.1, hx hzProd.2⟩
  have htime (z : ℝ × Phase d) :
      GKEK.dT ψ z = deriv θ z.1 * κ z.2 := by
    simp [GKEK.dT, ψ]
  have hadj (z : ℝ × Phase d) :
      GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ z =
        θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε κ z.2 := by
    rcases z with ⟨t, y⟩
    change GKEK.spacetimeLebesgueAdjointFor direction U γ ε
        (fun z => θ z.1 * k (x - z.2)) (t, y) = _
    simpa [κ] using localChainRuleKernelProductAdjoint U γ ε direction θ k hk x t y
  have htest := hEq ψ hψtest hψD
  refine ⟨⟨⟨hψtest, hψD⟩, hψtsupport⟩, ?_⟩
  calc
    _ = GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ := by
      unfold GKEK.OrdinaryParabolicTestPairing
      apply MeasureTheory.integral_congr_ae
      filter_upwards [] with z
      rw [htime z, hadj z]
    _ = ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume) := htest
    _ = _ := by
      apply MeasureTheory.setIntegral_congr_fun (hI.prod hD).measurableSet
      intro z hz
      simp [ψ, κ, k]

private theorem localChainRuleScalarWeakIdentity {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume))
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D)
    (a b : ℝ)
    (hIab : Icc a b ⊆ I)
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθI : tsupport θ ⊆ Ioo a b) :
    Integrable (fun t => θ t *
      (spacetimePhaseMollify φ δ s t x +
        ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume)) volume ∧
    ∫ t in Ioo a b, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume =
      ∫ t in Ioo a b, θ t *
        (spacetimePhaseMollify φ δ s t x +
          ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) ∂volume := by
  classical
  let T : Set ℝ := tsupport θ
  let B : Set (Phase d) := Metric.closedBall x δ.1
  let K : Set (ℝ × Phase d) := T ×ˢ B
  let k : Phase d → ℝ := phaseMollifier φ δ
  let κ : Phase d → ℝ := fun y => k (x - y)
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * κ z.2
  let S : ℝ × Phase d → ℝ := GKEK.spacetimeLebesgueAdjointFor direction U γ ε ψ
  let P : ℝ × Phase d → ℝ := fun z => -GKEK.dT ψ z - S z
  let Fdt : ℝ × Phase d → ℝ := fun z => u z * (-GKEK.dT ψ z)
  let Fop : ℝ × Phase d → ℝ := fun z => u z * (-S z)
  let Fsrc : ℝ × Phase d → ℝ := fun z => s z * ψ z
  let J : ℝ → ℝ := fun t => ∫ y,
    u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε κ y ∂volume
  let R : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ s t x
  have hTB : IsCompact K := hθc.prod (isCompact_closedBall x δ.1)
  have hθIsub : tsupport θ ⊆ I := fun t ht =>
    hIab ⟨le_of_lt (hθI ht).1, (hθI ht).2.le⟩
  have hKsub : K ⊆ I ×ˢ D := by
    intro z hz
    exact ⟨hθIsub hz.1, hx hz.2⟩
  have hproduct := localChainRuleProductWeakTest U γ ε direction I D hI hD
    φ hφ δ θ hθ hθc hθIsub x hx u s hEq
  have hψtest : GKEK.IsSmoothCompactTimePhaseTest ψ := hproduct.1.1.1
  have hψD : tsupport ψ ⊆ I ×ˢ D := hproduct.1.1.2
  have hψK : tsupport ψ ⊆ K := hproduct.1.2
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hk : ContDiff ℝ ∞ k := hKernel.1.1
  have htime (z : ℝ × Phase d) : GKEK.dT ψ z = deriv θ z.1 * κ z.2 := by
    simp [GKEK.dT, ψ]
  have hadj (z : ℝ × Phase d) :
      S z = θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε κ z.2 := by
    rcases z with ⟨t, y⟩
    change GKEK.spacetimeLebesgueAdjointFor direction U γ ε
      (fun z => θ z.1 * k (x - z.2)) (t, y) = _
    simpa [S, κ] using localChainRuleKernelProductAdjoint U γ ε direction θ k hk x t y
  have hproductIdentity :
      (∫ z in I ×ˢ D,
        u z * (-(GKEK.dT ψ z) - S z) ∂(volume.prod volume)) =
      ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume) := by
    calc
      _ = ∫ z in I ×ˢ D,
          u z * (-(deriv θ z.1 * κ z.2) -
            θ z.1 * GKEK.phaseLebesgueAdjointFor direction U γ ε κ z.2)
            ∂(volume.prod volume) := by
              apply MeasureTheory.integral_congr_ae
              filter_upwards [] with z
              rw [htime z, hadj z]
      _ = _ := hproduct.2
  have hOp := parabolicLebesgueTestOperators_compactData U γ ε hγ hε
    direction D hD hUloc ψ hψtest (by
      intro z hz
      exact ⟨Set.mem_univ _, hψD hz |>.2⟩)
  obtain ⟨Bop, hBop⟩ := hOp.2.2.2.2
  have hKdom : K ⊆ I ×ˢ D := hKsub
  have hSsm : StronglyMeasurable S := hOp.1
  have hSsupport : Function.support S ⊆ K := by
    intro z hz
    have hzt : z ∈ tsupport S := subset_tsupport S
      (Function.mem_support.mpr (by simpa [S] using hz))
    exact hψK (hOp.2.2.1 hzt)
  have hPsupport : Function.support P ⊆ K := by
    intro z hz
    have hzt : z ∈ tsupport P := subset_tsupport P
      (Function.mem_support.mpr (by simpa [P] using hz))
    exact hψK (hOp.2.2.2.1 hzt)
  have hdtData := GKEK.Internal.Wells.thermal_test_derivatives ψ hψtest.1
  have hdtCont : Continuous (GKEK.dT ψ) := hdtData.1.1.continuous
  have hdtSupport : Function.support (GKEK.dT ψ) ⊆ K := by
    intro z hz
    exact hψK (hdtData.1.2 (subset_tsupport _ hz))
  have hψSupport : Function.support ψ ⊆ K :=
    (subset_tsupport ψ).trans hψK
  have hdtBound : ∃ C : ℝ, ∀ z ∈ K, ‖GKEK.dT ψ z‖ ≤ C :=
    hTB.exists_bound_of_continuousOn hdtCont.continuousOn
  have hSBound : ∀ z ∈ K, ‖S z‖ ≤ Bop := fun z _ => (hBop z).1
  have hψBound : ∃ C : ℝ, ∀ z ∈ K, ‖ψ z‖ ≤ C :=
    hTB.exists_bound_of_continuousOn hψtest.1.continuous.continuousOn
  obtain ⟨Bdt, hBdt⟩ := hdtBound
  obtain ⟨Bψ, hBψ⟩ := hψBound
  have hFdtInt : Integrable Fdt (volume.prod volume) := by
    simpa [Fdt] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) u hu (ContinuousLinearMap.mul ℝ ℝ)
      (fun z => -GKEK.dT ψ z) (hdtCont.neg.stronglyMeasurable)
      K hTB hKdom (by
        intro z hz
        have hne : GKEK.dT ψ z ≠ 0 := by
          simpa [Function.mem_support] using hz
        exact hdtSupport (Function.mem_support.mpr hne)) Bdt (fun z hz => by
          simpa [norm_neg] using hBdt z hz)
  have hFopInt : Integrable Fop (volume.prod volume) := by
    simpa [Fop, S] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) u hu (ContinuousLinearMap.mul ℝ ℝ)
      (fun z => -S z) hSsm.neg K hTB hKdom (by
        intro z hz
        have hne : S z ≠ 0 := by
          simpa [Function.mem_support] using hz
        exact hSsupport (Function.mem_support.mpr hne)) Bop (fun z hz => by
          rw [norm_neg]
          exact hSBound z hz)
  have hFsrcInt : Integrable Fsrc (volume.prod volume) := by
    simpa [Fsrc, ψ] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) s hs (ContinuousLinearMap.mul ℝ ℝ)
      ψ hψtest.1.continuous.stronglyMeasurable K hTB hKdom
      (by
        intro z hz
        have hne : ψ z ≠ 0 := by
          simpa [Function.mem_support] using hz
        exact hψSupport (Function.mem_support.mpr hne)) Bψ (fun z hz => hBψ z hz)
  have hFullEq : ∫ z, Fdt z + Fop z ∂(volume.prod volume) =
      ∫ z, Fsrc z ∂(volume.prod volume) := by
    have hleftSupport : Function.support (fun z => u z * P z) ⊆ I ×ˢ D := by
      intro z hz
      have hprodNe : u z * P z ≠ 0 := Function.mem_support.mp hz
      have hPne : P z ≠ 0 := by
        intro hzero
        exact hprodNe (by simp [hzero])
      exact hKsub (hPsupport (Function.mem_support.mpr hPne))
    have hrightSupport : Function.support Fsrc ⊆ I ×ˢ D := by
      intro z hz
      have hsrcNe : Fsrc z ≠ 0 := Function.mem_support.mp hz
      have hψne : ψ z ≠ 0 := by
        intro hzero
        exact hsrcNe (by simp [Fsrc, hzero])
      exact hψD (subset_tsupport ψ (Function.mem_support.mpr hψne))
    have hleftZero : ∀ z, z ∉ I ×ˢ D → u z * P z = 0 := by
      intro z hz
      by_contra hne
      exact hz (hleftSupport (Function.mem_support.mpr hne))
    have hrightZero : ∀ z, z ∉ I ×ˢ D → Fsrc z = 0 := by
      intro z hz
      by_contra hne
      exact hz (hrightSupport (Function.mem_support.mpr hne))
    have hEqUniv : ∫ z, u z * P z ∂(volume.prod volume) =
        ∫ z, Fsrc z ∂(volume.prod volume) := by
      calc
        _ = ∫ z in I ×ˢ D, u z * P z ∂(volume.prod volume) :=
          (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hleftZero).symm
        _ = ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume) := hproductIdentity
        _ = _ := MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hrightZero
    calc
      _ = ∫ z, u z * P z ∂(volume.prod volume) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with z
        simp [P, Fdt, Fop]
        ring
      _ = _ := hEqUniv
  have hSplit : ∫ z, Fdt z ∂(volume.prod volume) +
      ∫ z, Fop z ∂(volume.prod volume) =
        ∫ z, Fsrc z ∂(volume.prod volume) := by
    rw [← MeasureTheory.integral_add hFdtInt hFopInt]
    exact hFullEq
  have hdtFub := MeasureTheory.integral_prod Fdt hFdtInt
  have hopFub := MeasureTheory.integral_prod Fop hFopInt
  have hsrcFub := MeasureTheory.integral_prod Fsrc hFsrcInt
  have hdtInner (t : ℝ) :
      (∫ y, u (t, y) * (-GKEK.dT ψ (t, y)) ∂volume) =
        -(deriv θ t * spacetimePhaseMollify φ δ u t x) := by
    calc
      _ = ∫ y, (-deriv θ t) * (u (t, y) * κ y) ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with y
        rw [htime (t, y)]
        ring
      _ = (-deriv θ t) * ∫ y, u (t, y) * κ y ∂volume :=
        MeasureTheory.integral_const_mul _ _
      _ = _ := by simp [spacetimePhaseMollify, phaseMollify, κ, k]
  have hopInner (t : ℝ) :
      (∫ y, u (t, y) * (-S (t, y)) ∂volume) = -θ t * J t := by
    calc
      _ = ∫ y, (-θ t) *
          (u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε κ y)
          ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with y
        rw [hadj (t, y)]
        ring
      _ = _ := MeasureTheory.integral_const_mul _ _
  have hsrcInner (t : ℝ) :
      (∫ y, s (t, y) * ψ (t, y) ∂volume) = θ t * R t := by
    calc
      _ = ∫ y, θ t * (s (t, y) * κ y) ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with y
        simp [ψ, κ]
        ring
      _ = _ := by simp [R, spacetimePhaseMollify, phaseMollify, κ, k,
        MeasureTheory.integral_const_mul]
  have hdtOuter : ∫ z, Fdt z ∂(volume.prod volume) =
      ∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume := by
    rw [hdtFub]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hdtInner)
  have hopOuter : ∫ z, Fop z ∂(volume.prod volume) =
      ∫ t, -θ t * J t ∂volume := by
    rw [hopFub]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hopInner)
  have hsrcOuter : ∫ z, Fsrc z ∂(volume.prod volume) =
      ∫ t, θ t * R t ∂volume := by
    rw [hsrcFub]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hsrcInner)
  have hOuterEq :
      (∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume) +
          (∫ t, -θ t * J t ∂volume) =
        ∫ t, θ t * R t ∂volume := by
    calc
      _ = (∫ z, Fdt z ∂(volume.prod volume)) +
          (∫ z, Fop z ∂(volume.prod volume)) := by rw [hdtOuter, hopOuter]
      _ = _ := by rw [hSplit, hsrcOuter]
  have hJInt : Integrable (fun t => θ t * J t) volume := by
    have hneg : Integrable (fun t => -θ t * J t) volume :=
      hFopInt.integral_prod_left.congr
        (Filter.Eventually.of_forall hopInner)
    have heq : (fun t => -θ t * J t) = fun t => -(θ t * J t) := by
      funext t
      ring
    rw [heq] at hneg
    exact hneg.neg.congr (Filter.Eventually.of_forall fun t => by simp)
  have hRInt : Integrable (fun t => θ t * R t) volume := by
    exact hFsrcInt.integral_prod_left.congr
      (Filter.Eventually.of_forall hsrcInner)
  have hFullScalar :
      ∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume =
        ∫ t, θ t * (R t + J t) ∂volume := by
    have hsum := hOuterEq
    have hJneg : ∫ t, -θ t * J t ∂volume =
        -(∫ t, θ t * J t ∂volume) := by
      have hEqFun : (fun t => -θ t * J t) = fun t => -(θ t * J t) := by
        funext t
        ring
      rw [hEqFun, MeasureTheory.integral_neg]
    rw [hJneg] at hsum
    have halg :
        (∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume) =
          (∫ t, θ t * R t ∂volume) + (∫ t, θ t * J t ∂volume) := by
      linarith
    calc
      _ = (∫ t, θ t * R t ∂volume) + (∫ t, θ t * J t ∂volume) := halg
      _ = ∫ t, θ t * (R t + J t) ∂volume := by
        rw [← MeasureTheory.integral_add hRInt hJInt]
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with t
        ring
  have hderivSupport : tsupport (deriv θ) ⊆ Ioo a b :=
    tsupport_deriv_subset.trans hθI
  have hleftSupport :
      tsupport (fun t => deriv θ t * spacetimePhaseMollify φ δ u t x) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hderivSupport
  have hrightSupport : tsupport (fun t => θ t * (R t + J t)) ⊆ Ioo a b :=
    tsupport_mul_subset_left.trans hθI
  have hθRJInt : Integrable (fun t => θ t * (R t + J t)) volume := by
    have hsum : Integrable (fun t => θ t * R t + θ t * J t) volume :=
      hRInt.add hJInt
    exact hsum.congr (Filter.Eventually.of_forall fun t => by ring)
  refine ⟨hθRJInt, ?_⟩
  calc
    ∫ t in Ioo a b, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume =
        -∫ t in Ioo a b,
          deriv θ t * spacetimePhaseMollify φ δ u t x ∂volume := by
            simp [MeasureTheory.integral_neg]
    _ = -∫ t, deriv θ t * spacetimePhaseMollify φ δ u t x ∂volume := by
          rw [← localChainRuleIntegralEqOfTSupportSubset measurableSet_Ioo hleftSupport]
    _ = ∫ t, -(deriv θ t * spacetimePhaseMollify φ δ u t x) ∂volume := by
          simp [MeasureTheory.integral_neg]
    _ = ∫ t, θ t * (R t + J t) ∂volume := hFullScalar
    _ = ∫ t in Ioo a b, θ t * (R t + J t) ∂volume := by
          rw [localChainRuleIntegralEqOfTSupportSubset measurableSet_Ioo hrightSupport]
    _ = _ := by simp [R, J, κ, k]

private theorem localChainRuleTimeCutoff {a b : ℝ} (K : Set ℝ)
    (hK : IsCompact K) (hKI : K ⊆ Ioo a b) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ Ioo a b ∧ ∀ t ∈ K, θ t = 1 := by
  obtain ⟨r, hrpos, hrI⟩ := hK.exists_cthickening_subset_open isOpen_Ioo hKI
  let O : Set ℝ := Metric.thickening r K
  have hOopen : IsOpen O := Metric.isOpen_thickening
  have hKsubsetO : K ⊆ O := by
    exact (subset_closure : K ⊆ closure K).trans (Metric.closure_subset_thickening hrpos K)
  have hKclosed : IsClosed K := hK.isClosed
  obtain ⟨θ, hθcd, _hθrange, hθsupp, hθone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hOopen hKclosed hKsubsetO
  have hRcompact : IsCompact (Metric.cthickening r K) := hK.cthickening
  have hclosureO : closure O ⊆ Metric.cthickening r K :=
    Metric.closure_thickening_subset_cthickening r K
  have hθcompact : HasCompactSupport θ :=
    HasCompactSupport.of_support_subset_isCompact
      (hRcompact.of_isClosed_subset isClosed_closure hclosureO) (by
        rw [hθsupp]
        exact subset_closure)
  have hθtsupport : tsupport θ ⊆ Ioo a b := by
    change closure (Function.support θ) ⊆ Ioo a b
    rw [hθsupp]
    exact hclosureO.trans hrI
  refine ⟨θ, hθcd, hθcompact, hθtsupport, ?_⟩
  intro t ht
  exact (hθone t).mp ht

private theorem localChainRuleTimeCutoffOn {O : Set ℝ} (hO : IsOpen O)
    (K : Set ℝ) (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      tsupport θ ⊆ O ∧ ∀ t ∈ K, θ t = 1 := by
  obtain ⟨r, hrpos, hrO⟩ := hK.exists_cthickening_subset_open hO hKO
  let V : Set ℝ := Metric.thickening r K
  have hVopen : IsOpen V := Metric.isOpen_thickening
  have hKsubV : K ⊆ V := by
    exact (subset_closure : K ⊆ closure K).trans (Metric.closure_subset_thickening hrpos K)
  have hKclosed : IsClosed K := hK.isClosed
  obtain ⟨θ, hθcd, _hθrange, hθsupp, hθone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞)) hVopen hKclosed hKsubV
  have hRcompact : IsCompact (Metric.cthickening r K) := hK.cthickening
  have hclosureV : closure V ⊆ Metric.cthickening r K :=
    Metric.closure_thickening_subset_cthickening r K
  have hθcompact : HasCompactSupport θ :=
    HasCompactSupport.of_support_subset_isCompact
      (hRcompact.of_isClosed_subset isClosed_closure hclosureV) (by
        rw [hθsupp]
        exact subset_closure)
  have hθtsupport : tsupport θ ⊆ O := by
    change closure (Function.support θ) ⊆ O
    rw [hθsupp]
    exact hclosureV.trans hrO
  refine ⟨θ, hθcd, hθcompact, hθtsupport, ?_⟩
  intro t ht
  exact (hθone t).mp ht

private theorem localChainRuleScalarMollificationIntegrableOn {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (a b : ℝ)
    (hIab : Icc a b ⊆ I) (u : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D) :
    IntegrableOn (fun t => spacetimePhaseMollify φ δ u t x) (Ioo a b) volume := by
  classical
  let K : Set ℝ := Icc a b
  let B : Set (Phase d) := Metric.closedBall x δ.1
  let κ : Phase d → ℝ := fun y => phaseMollifier φ δ (x - y)
  have hKcompact : IsCompact K := isCompact_Icc
  obtain ⟨θ, hθ, hθc, hθI, hθone⟩ :=
    localChainRuleTimeCutoffOn hI K hKcompact hIab
  let T : Set ℝ := tsupport θ
  let Kprod : Set (ℝ × Phase d) := T ×ˢ B
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * κ z.2
  have hTBI : Kprod ⊆ I ×ˢ D := by
    intro z hz
    exact ⟨hθI hz.1, hx hz.2⟩
  have hTB : IsCompact Kprod := hθc.prod (isCompact_closedBall x δ.1)
  have hKernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hκCont : Continuous κ := hKernel.1.1.continuous.comp (by fun_prop)
  have hκSupport : tsupport κ ⊆ B := by
    change closure (Function.support κ) ⊆ Metric.closedBall x δ.1
    apply closure_minimal
    · intro y hy
      have hyKernel : x - y ∈ Function.support (phaseMollifier φ δ) := by
        simpa [κ] using hy
      have hysupport : x - y ∈ tsupport (phaseMollifier φ δ) :=
        subset_tsupport (phaseMollifier φ δ) hyKernel
      have hyball := hKernel.2.1 hysupport
      have hnorm : ‖x - y‖ ≤ δ.1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hyball
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    · exact Metric.isClosed_closedBall
  have hψSupport : Function.support ψ ⊆ Kprod := by
    intro z hz
    have hzMul : θ z.1 * κ z.2 ≠ 0 := by
      simpa [Function.mem_support, ψ] using hz
    have hθne : θ z.1 ≠ 0 := fun hzero => hzMul (by simp [hzero])
    have hκne : κ z.2 ≠ 0 := fun hzero => hzMul (by simp [hzero])
    exact ⟨subset_tsupport θ (Function.mem_support.mpr hθne),
      hκSupport (subset_tsupport κ (Function.mem_support.mpr hκne))⟩
  have hψSM : StronglyMeasurable ψ := by
    exact ((hθ.continuous.comp continuous_fst).mul (hκCont.comp continuous_snd)).stronglyMeasurable
  obtain ⟨Bθ, hBθ⟩ := hθc.exists_bound_of_continuousOn hθ.continuous.continuousOn
  obtain ⟨Bκ, hBκ⟩ :=
    hKernel.1.1.continuous.bounded_above_of_compact_support hKernel.1.2
  have hψBound : ∀ z ∈ Kprod, ‖ψ z‖ ≤ Bθ * Bκ := by
    intro z hz
    calc
      ‖ψ z‖ = ‖θ z.1‖ * ‖κ z.2‖ := by simp [ψ, norm_mul]
      _ ≤ Bθ * Bκ := mul_le_mul (hBθ z.1 hz.1) (hBκ (x - z.2))
          (norm_nonneg _) (le_trans (norm_nonneg _) (hBθ z.1 hz.1))
  have hProdInt : Integrable (fun z : ℝ × Phase d => u z * ψ z) (volume.prod volume) := by
    simpa [ψ] using integrable_bilinear_of_compact_test
      (volume.prod volume) (I ×ˢ D) u hu (ContinuousLinearMap.mul ℝ ℝ) ψ hψSM
      Kprod hTB hTBI hψSupport (Bθ * Bκ) hψBound
  have hOuterInt : Integrable
      (fun t => ∫ y, u (t, y) * ψ (t, y) ∂volume) volume :=
    hProdInt.integral_prod_left
  have hInner (t : ℝ) :
      (∫ y, u (t, y) * ψ (t, y) ∂volume) =
        θ t * spacetimePhaseMollify φ δ u t x := by
    calc
      _ = ∫ y, θ t * (u (t, y) * phaseMollifier φ δ (x - y)) ∂volume := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards [] with y
        simp only [ψ, κ]
        ring
      _ = θ t * ∫ y, u (t, y) * phaseMollifier φ δ (x - y) ∂volume :=
        MeasureTheory.integral_const_mul _ _
      _ = _ := by simp [spacetimePhaseMollify, phaseMollify]
  have hθfInt : Integrable
      (fun t => θ t * spacetimePhaseMollify φ δ u t x) volume :=
    hOuterInt.congr (Filter.Eventually.of_forall hInner)
  have hθfOn : Integrable
      (fun t => θ t * spacetimePhaseMollify φ δ u t x)
      (volume.restrict (Ioo a b)) := hθfInt.mono_measure Measure.restrict_le_self
  apply hθfOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htK : t ∈ K := ⟨le_of_lt ht.1, ht.2.le⟩
  simp [hθone t htK]

private theorem localChainRuleExpandInterval {I : Set ℝ} (hI : IsOpen I)
    (a b : ℝ) (hab : a ≤ b) (hIab : Icc a b ⊆ I) :
    ∃ a' b', a' < a ∧ b < b' ∧ Icc a' b' ⊆ I := by
  obtain ⟨r, hr, hrI⟩ := isCompact_Icc.exists_cthickening_subset_open hI hIab
  let a' := a - r / 2
  let b' := b + r / 2
  have hleft : a' < a := by dsimp [a']; linarith
  have hright : b < b' := by dsimp [b']; linarith
  have hExpanded : Icc a' b' ⊆ Metric.cthickening r (Icc a b) := by
    intro t ht
    rcases ht with ⟨htlo, htup⟩
    by_cases hta : t < a
    · have hdist : dist t a ≤ r := by
        rw [Real.dist_eq]
        dsimp [a'] at htlo
        rw [abs_of_nonpos (by linarith : t - a ≤ 0)]
        linarith
      exact Metric.mem_cthickening_of_dist_le t a r (Icc a b) ⟨le_rfl, hab⟩ hdist
    · by_cases hbt : b < t
      · have hdist : dist t b ≤ r := by
          rw [Real.dist_eq]
          dsimp [b'] at htup
          rw [abs_of_nonneg (by linarith : 0 ≤ t - b)]
          linarith
        exact Metric.mem_cthickening_of_dist_le t b r (Icc a b) ⟨hab, le_rfl⟩ hdist
      · have htK : t ∈ Icc a b := ⟨le_of_not_gt hta, le_of_not_gt hbt⟩
        exact Metric.mem_cthickening_of_dist_le t t r (Icc a b) htK (by simp [hr.le])
  exact ⟨a', b', hleft, hright, hExpanded.trans hrI⟩

private theorem localChainRuleScalarCandidateIntegrableOn {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume))
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D)
    (a b : ℝ) (hab : a ≤ b) (hIab : Icc a b ⊆ I) :
    IntegrableOn
      (fun t => spacetimePhaseMollify φ δ s t x +
        ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume)
      (Ioo a b) volume := by
  classical
  obtain ⟨a', b', ha'a, hbb', hIab'⟩ :=
    localChainRuleExpandInterval hI a b hab hIab
  let K : Set ℝ := Icc a b
  have hKsubset : K ⊆ Ioo a' b' := by
    intro t ht
    exact ⟨lt_of_lt_of_le ha'a ht.1, lt_of_le_of_lt ht.2 hbb'⟩
  obtain ⟨θ, hθ, hθc, hθIoo, hθone⟩ :=
    localChainRuleTimeCutoff (a := a') (b := b') K isCompact_Icc hKsubset
  have hθg := localChainRuleScalarWeakIdentity U γ ε hγ hε direction
    I D hI hD hUloc φ hφ δ u s hu hs hEq x hx a' b' hIab' θ hθ hθc hθIoo
  have hθgOn : Integrable
      (fun t => θ t * (spacetimePhaseMollify φ δ s t x +
        ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume))
      (volume.restrict (Ioo a b)) :=
    hθg.1.mono_measure Measure.restrict_le_self
  apply hθgOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htK : t ∈ K := ⟨le_of_lt ht.1, ht.2.le⟩
  simp [hθone t htK]

private theorem localChainRuleScalarWeakDerivativeOnInterval {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume))
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D) (a b : ℝ)
    (hab : a ≤ b) (hIab : Icc a b ⊆ I) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩
      (fun t => spacetimePhaseMollify φ δ u t x)
      (fun t => spacetimePhaseMollify φ δ s t x +
        ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
          (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) 1 := by
  let g : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ s t x +
    ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
      (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume
  let f : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ u t x
  have hf : LocallyIntegrableOn f (Ioo a b) volume := by
    have hfOn : IntegrableOn f (Ioo a b) volume := by
      simpa [f] using localChainRuleScalarMollificationIntegrableOn
        φ hφ δ I D hI a b hIab u hu x hx
    exact hfOn.locallyIntegrableOn
  have hgOn : IntegrableOn g (Ioo a b) volume := by
    simpa [g] using localChainRuleScalarCandidateIntegrableOn U γ ε hγ hε
      direction I D hI hD hUloc φ hφ δ u s hu hs hEq x hx a b hab hIab
  have hg : LocallyIntegrableOn g (Ioo a b) volume := by
    exact hgOn.locallyIntegrableOn
  apply localChainRuleWeakLineDerivativeOfTestIdentity f g hf hg
  intro θ hθ hθc hθIoo
  have hidentity := localChainRuleScalarWeakIdentity U γ ε hγ hε direction
    I D hI hD hUloc φ hφ δ u s hu hs hEq x hx a b hIab θ hθ hθc hθIoo
  simpa [f, g] using hidentity.2

private theorem localChainRuleScalarContinuousRepresentativeOnInterval {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u s : ℝ × Phase d → ℝ)
    (hu : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume))
    (hs : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume))
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (x : Phase d) (hx : Metric.closedBall x δ.1 ⊆ D) (a b : ℝ)
    (hab : a ≤ b) (hIab : Icc a b ⊆ I) :
    ∃ v : ℝ → ℝ,
      ContinuousOn v (Icc a b) ∧
      (fun t => spacetimePhaseMollify φ δ u t x) =ᵐ[volume.restrict (Ioo a b)] v ∧
      (∀ᵐ t ∂(volume.restrict (Ioo a b)),
        HasDerivAt v
          (spacetimePhaseMollify φ δ s t x +
            ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
              (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) t) ∧
      IntervalIntegrable
        (fun t => spacetimePhaseMollify φ δ s t x +
          ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume) volume a b ∧
      v b = v a + ∫ t in Icc a b,
        spacetimePhaseMollify φ δ s t x +
          ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
            (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume ∂volume := by
  let f : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ u t x
  let g : ℝ → ℝ := fun t => spacetimePhaseMollify φ δ s t x +
    ∫ y, u (t, y) * GKEK.phaseLebesgueAdjointFor direction U γ ε
      (fun y₀ => phaseMollifier φ δ (x - y₀)) y ∂volume
  have hWeak := localChainRuleScalarWeakDerivativeOnInterval U γ ε hγ hε
    direction I D hI hD hUloc φ hφ δ u s hu hs hEq x hx a b hab hIab
  have hgOn : IntegrableOn g (Ioo a b) volume := by
    simpa [g] using localChainRuleScalarCandidateIntegrableOn U γ ε hγ hε
      direction I D hI hD hUloc φ hφ δ u s hu hs hEq x hx a b hab hIab
  obtain ⟨v, hvcont, hvEq, hvderiv⟩ :=
    localChainRuleWeakDerivativeContinuousRepresentative f g hWeak hgOn hab
  have hFTC := hWeak.integral_eq_sub hgOn hvcont hvEq
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have hIcc : ∫ t in Icc a b, g t ∂volume = ∫ t in a..b, g t ∂volume := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab]
  have hEndpoint : v b = v a + ∫ t in Icc a b, g t ∂volume := by
    rw [hIcc, hFTC]
    ring
  have hInterval : IntervalIntegrable g volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 hgOn
  exact ⟨v, hvcont, by simpa [f] using hvEq,
    by simpa [g] using hvderiv, hInterval, by simpa [g] using hEndpoint⟩

private theorem localChainRuleMemLpOnCompactOfTimeMajorant {d : ℕ}
    (D₀ : ℝ × Phase d → ℝ) (hmeas : Measurable D₀)
    (K : Set (ℝ × Phase d)) (n : ℕ)
    (hKball : K ⊆ Set.univ ×ˢ Metric.closedBall (0 : Phase d) (n : ℝ))
    (M : ℝ → ℝ) (hMmeas : Measurable M) (hM : MemLp M 2 volume)
    (hbound : ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
      ‖D₀ (t, x)‖ ≤ M t) :
    MemLp D₀ 2 ((volume.prod volume).restrict K) := by
  let B : Set (Phase d) := Metric.closedBall (0 : Phase d) (n : ℝ)
  let μ : Measure (ℝ × Phase d) := volume.prod (volume.restrict B)
  have hBfinite : IsFiniteMeasure (volume.restrict B) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall (0 : Phase d) (n : ℝ)).measure_lt_top⟩
  have hboundMeas : MeasurableSet {z : ℝ × Phase d | ‖D₀ z‖ ≤ M z.1} := by
    exact measurableSet_le hmeas.norm (hMmeas.comp measurable_fst)
  have hboundProd : ∀ᵐ z ∂μ, ‖D₀ z‖ ≤ M z.1 := by
    rw [Measure.ae_prod_iff_ae_ae hboundMeas]
    filter_upwards [hbound] with t ht
    rw [ae_restrict_iff' (isCompact_closedBall (0 : Phase d) (n : ℝ)).measurableSet]
    exact Filter.Eventually.of_forall fun x hx => ht x hx
  have hMprod : MemLp (fun z : ℝ × Phase d => M z.1) 2 μ :=
    hM.comp_fst (volume.restrict B)
  have hD₀mem : MemLp D₀ 2 μ := hMprod.mono' hmeas.aestronglyMeasurable hboundProd
  have hKsub : K ⊆ Set.univ ×ˢ B := by simpa [B] using hKball
  have hμeq : μ = (volume.prod volume).restrict (Set.univ ×ˢ B) := by
    dsimp [μ, B]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hRestrict : (volume.prod volume).restrict K ≤ μ := by
    rw [hμeq]
    exact Measure.restrict_mono_set (volume.prod volume) hKsub
  exact hD₀mem.mono_measure hRestrict

private theorem localChainRuleMemLpOnCompactOfSquaredTimeMajorant {d : ℕ}
    (D₀ : ℝ × Phase d → ℝ) (hmeas : Measurable D₀)
    (K : Set (ℝ × Phase d)) (n : ℕ)
    (hKball : K ⊆ Set.univ ×ˢ Metric.closedBall (0 : Phase d) (n : ℝ))
    (M : ℝ → ℝ) (hMmeas : Measurable M) (hM : Integrable M volume)
    (hbound : ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
      ‖D₀ (t, x)‖ ^ 2 ≤ M t) :
    MemLp D₀ 2 ((volume.prod volume).restrict K) := by
  let B : Set (Phase d) := Metric.closedBall (0 : Phase d) (n : ℝ)
  let μ : Measure (ℝ × Phase d) := volume.prod (volume.restrict B)
  have hBfinite : IsFiniteMeasure (volume.restrict B) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (isCompact_closedBall (0 : Phase d) (n : ℝ)).measure_lt_top⟩
  have hsquareMeas : MeasurableSet {z : ℝ × Phase d | ‖D₀ z‖ ^ 2 ≤ M z.1} :=
    measurableSet_le ((hmeas.norm).pow_const 2) (hMmeas.comp measurable_fst)
  have hboundProd : ∀ᵐ z ∂μ, ‖D₀ z‖ ^ 2 ≤ M z.1 := by
    rw [Measure.ae_prod_iff_ae_ae hsquareMeas]
    filter_upwards [hbound] with t ht
    rw [ae_restrict_iff' (isCompact_closedBall (0 : Phase d) (n : ℝ)).measurableSet]
    exact Filter.Eventually.of_forall fun x hx => ht x hx
  have hMprod : Integrable (fun z : ℝ × Phase d => M z.1) μ :=
    hM.comp_fst (volume.restrict B)
  have hboundProd' : ∀ᵐ z ∂μ, ‖‖D₀ z‖ ^ 2‖ ≤ M z.1 := by
    filter_upwards [hboundProd] with z hz
    calc
      ‖‖D₀ z‖ ^ 2‖ = ‖D₀ z‖ ^ 2 := Real.norm_of_nonneg (sq_nonneg _)
      _ ≤ M z.1 := hz
  have hsquareAEMeas : AEStronglyMeasurable
      (fun z : ℝ × Phase d => ‖D₀ z‖ ^ 2) μ :=
    ((hmeas.norm.pow_const 2).aestronglyMeasurable)
  have hsquareInt : Integrable (fun z : ℝ × Phase d => ‖D₀ z‖ ^ 2) μ :=
    hMprod.mono' hsquareAEMeas hboundProd'
  have hD₀mem : MemLp D₀ 2 μ :=
    (memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable).2 hsquareInt
  have hKsub : K ⊆ Set.univ ×ˢ B := by simpa [B] using hKball
  have hμeq : μ = (volume.prod volume).restrict (Set.univ ×ˢ B) := by
    dsimp [μ, B]
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hRestrict : (volume.prod volume).restrict K ≤ μ := by
    rw [hμeq]
    exact Measure.restrict_mono_set (volume.prod volume) hKsub
  exact hD₀mem.mono_measure hRestrict

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): local boundedness
makes the source equation applicable to the spatially mollified function on the interior convolution
domain. -/
theorem localChainRuleMollifiedEquationOnInterior {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (I : Set ℝ) (D : Set (Phase d))
    (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (K K₁ : Set (ℝ × Phase d)) (hKD : K ⊆ interior K₁)
    (hK₁D : K₁ ⊆ I ×ˢ D)
    (δ : {δ : ℝ // 0 < δ})
    (hδ : ∀ z ∈ K₁, Metric.closedBall z.2 δ.1 ⊆ D)
    (u s : ℝ × Phase d → ℝ)
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) (I ×ˢ D) u)
    (hs : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) :
    GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε
        (fun z => spacetimePhaseMollify φ δ u z.1 z.2) ψ =
      ∫ z in I ×ˢ D,
        (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2) *
          ψ z ∂(volume.prod volume) -
        (if direction = .forward then 1 else -1) *
          ∫ z in I ×ˢ D,
            inner ℝ (forceCommutator U φ δ u z.1 z.2) (GKEK.gradP ψ z)
              ∂(volume.prod volume) := by
  have huMem : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) u := by
    intro K hK hKD
    have hKfinite : (volume.prod volume) K < (⊤ : ℝ≥0∞) :=
      IsFiniteMeasureOnCompacts.lt_top_of_isCompact hK
    have hRestrictedFinite : IsFiniteMeasure ((volume.prod volume).restrict K) :=
      ⟨by simpa using hKfinite⟩
    exact (hbounded K hK hKD).mono_exponent (by norm_num)
  have hsLI : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume) :=
    locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume) (I ×ˢ D)
      (hI.prod hD) s hs
  have hKinterior : K ⊆ I ×ˢ phaseδInterior D δ.1 := by
    intro z hz
    have hzK₁ : z ∈ K₁ := interior_subset (hKD hz)
    rcases hK₁D hzK₁ with ⟨ht, hx⟩
    exact ⟨ht, hδ z hzK₁⟩
  have hψD : tsupport ψ ⊆ I ×ˢ phaseδInterior D δ.1 := hψK.trans hKinterior
  exact (kineticMollifiedEquation U γ ε hγ hε direction φ hφ δ).1
    I hI D hD hUloc u s huMem hsLI hEq ψ hψ hψD

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): the cutoff primitive
supplies one smooth spatial representative, one common full-measure set of classical time
derivatives, the local mollified equation, and the Gibbs-weighted chain identity. -/
theorem localChainRuleMollifiedChain {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (K K₁ : Set (ℝ × Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hKD : K ⊆ interior K₁) (hK₁D : K₁ ⊆ I ×ˢ D)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (hbounded : GKEK.LocallyEssentiallyBoundedOn (volume.prod volume) (I ×ˢ D) u)
    (hs : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn (I ×ˢ D) u G)
    (hGmem : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (hδ : ∀ z ∈ K₁, Metric.closedBall z.2 δ.1 ⊆ D)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) :
    ∃ uδ Dδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict K₁),
        uδ z = spacetimePhaseMollify φ δ u z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t,x))) ∧
      (∃ S : Set ℝ, (volume.restrict I) Sᶜ = 0 ∧
        ∀ t ∈ S, ∀ x, HasDerivAt (fun s => uδ (s,x)) (Dδ (t,x)) t) ∧
      MemLp Dδ 2 (volume.restrict K₁) ∧
      (∀ᵐ z ∂(volume.restrict K₁), Dδ z =
        (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε) uδ z +
          spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2 +
          (if direction = .forward then 1 else -1) *
            momentumDivergence (fun y => forceCommutator U φ δ u y.1 y.2) z) ∧
      (∀ x : Phase d, ∀ a b : ℝ, a ≤ b →
        (Icc a b ×ˢ ({x} : Set (Phase d))) ⊆ K₁ →
        ContinuousOn (fun t => uδ (t,x)) (Icc a b) ∧
          IntervalIntegrable (fun t => Dδ (t,x)) volume a b ∧
          uδ (b,x) = uδ (a,x) + ∫ t in Icc a b, Dδ (t,x) ∂volume) ∧
      (∀ ψ : ℝ × Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ K →
        ∫ z in K, β (uδ z) *
          (-GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z)
            ∂(volume.prod (GKEK.gibbs U ε)) +
          γ * ε * ∫ z in K,
            ψ z * deriv (deriv β) (uδ z) * ‖GKEK.gradP uδ z‖ ^ 2
              ∂(volume.prod (GKEK.gibbs U ε)) =
        ∫ z in K, ψ z * deriv β (uδ z) *
          (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2)
            ∂(volume.prod (GKEK.gibbs U ε)) -
          (if direction = .forward then 1 else -1) *
            ∫ z in K,
              inner ℝ (forceCommutator U φ δ u z.1 z.2)
                (GKEK.gradP
                  (fun y => ψ y * deriv β (uδ y) * GKEK.gibbsDensity U ε y.2) z)
                ∂(volume.prod volume)) := by
  classical
  have hKK₁ : K ⊆ K₁ := hKD.trans interior_subset
  have _hSourceGradient := hG
  have _hSourceGradientLocalLp := hGmem
  have hK₁time : Prod.fst '' K₁ ⊆ I := by
    rintro t ⟨z, hz, rfl⟩
    exact (hK₁D hz).1
  have hK₁interior : K₁ ⊆ I ×ˢ phaseδInterior D δ.1 := by
    intro z hz
    exact ⟨(hK₁D hz).1, hδ z hz⟩
  have hKI : K ⊆ I ×ˢ phaseδInterior D δ.1 := by
    intro z hz
    have hz₁ := hKK₁ hz
    exact ⟨(hK₁D hz₁).1, hδ z hz₁⟩
  have huMem : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) u := by
    intro C hC hCD
    have hCfinite : (volume.prod volume) C < (⊤ : ℝ≥0∞) :=
      IsFiniteMeasureOnCompacts.lt_top_of_isCompact hC
    have hCmeasure : IsFiniteMeasure ((volume.prod volume).restrict C) :=
      ⟨by simpa using hCfinite⟩
    exact (hbounded C hC hCD).mono_exponent (by norm_num)
  have huLI : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume) :=
    locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume) (I ×ˢ D)
      (hI.prod hD) u huMem
  have hsLI : LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume) :=
    locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume) (I ×ˢ D)
      (hI.prod hD) s hs
  obtain ⟨α, χ, hα, hαc, hαI, hχ, hχc, hχD, hCut⟩ :=
    localChainMollifiedCutoffs I D hI hD K₁ hK₁ hK₁time δ hδ
  obtain ⟨A, B, hAmeas, hBmeas, hSmooth, hZero, hAi, hKernelBound, hRaw⟩ :=
    localChainCutoffMollifiedKernels U γ ε hγ hε direction I D hD hUloc φ hφ δ u s
      huMem hs α χ hα hαc hαI hχ hχc hχD
  have hTimeTest := localChainCutoffMollifiedTimeTest U γ ε hγ hε direction I D hI hD
    hUloc φ hφ δ u s huLI hsLI hEq α χ hα hαI hχD A B hRaw
  obtain ⟨a, ha⟩ := hαc.bddBelow
  let a₀ : ℝ := a - 1
  have hLeft : ∀ t < a₀, ∀ x, A (t,x) = 0 ∧ B (t,x) = 0 := by
    intro t ht x
    have htSupport : t ∉ tsupport α := by
      intro htSupport
      have hLower := ha htSupport
      dsimp [a₀] at ht
      linarith
    exact hZero t htSupport x
  have hTimeBound : ∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖B (t,x)‖ ≤ M t := by
    intro n
    obtain ⟨M, hM, _hM₂, hBound⟩ := hKernelBound n 0
    refine ⟨M, hM, ?_⟩
    filter_upwards [hBound] with t ht
    intro x hx
    simpa using ht x hx
  have hTime := localChainMollifiedPrimitive_time B hBmeas
    (fun t => (hSmooth t).2.continuous) hTimeBound a₀
  have hBoundJets : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t,y)) x‖ ≤ M t := by
    intro n k
    obtain ⟨M, hM, _hM₂, hBound⟩ := hKernelBound n k
    exact ⟨M, hM, hBound⟩
  have hPhase := localChainMollifiedPrimitive_phaseJets B hBmeas
    (fun t => (hSmooth t).2) hBoundJets a₀
  let uδ : ℝ × Phase d → ℝ := fun z => ∫ t in a₀..z.1, B (t,z.2) ∂volume
  let Dδ : ℝ × Phase d → ℝ := B
  have hAgree : ∀ᵐ t ∂volume, ∀ x, uδ (t,x) = A (t,x) := by
    simpa [uδ] using localChainMollifiedPrimitive_agrees A B
      (fun t => (hSmooth t).1.continuous) hAi hTime.2.2 hTimeTest a₀ hLeft
      (fun t => (hPhase.1 t).continuous)
  have hAgreeAllProd : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume),
      ∀ x, uδ (z.1,x) = A (z.1,x) := by
    have h := (Measure.quasiMeasurePreserving_fst (α := ℝ) (β := Phase d)
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Phase d)))).ae hAgree
    filter_upwards [h] with z hz
    exact hz
  have hAgreeProd : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume), uδ z = A z := by
    filter_upwards [hAgreeAllProd] with z hz
    exact hz z.2
  have hAgreeAllK : ∀ᵐ z ∂(volume.restrict K₁),
      ∀ x, uδ (z.1,x) = A (z.1,x) := ae_restrict_of_ae hAgreeAllProd
  have hAgreeK : ∀ᵐ z ∂(volume.restrict K₁), uδ z = A z :=
    ae_restrict_of_ae hAgreeProd
  have hEquation := localChainMollifiedCompactEquation U γ ε hγ hε direction I D hI hD
    hUloc φ hφ δ u s huLI K₁ hK₁interior α χ hCut A B hRaw
  have hRep : ∀ᵐ z ∂(volume.restrict K₁),
      uδ z = spacetimePhaseMollify φ δ u z.1 z.2 := by
    filter_upwards [hAgreeK, hEquation.1] with z hzA hzMoll
    exact hzA.trans hzMoll
  have hFormula : ∀ᵐ z ∂(volume.restrict K₁), Dδ z =
      (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
          uδ z + spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2 +
        (if direction = .forward then 1 else -1) *
          momentumDivergence (fun y => forceCommutator U φ δ u y.1 y.2) z := by
    filter_upwards [hAgreeAllK, hEquation.2] with z hzA hzEq
    have hSlice : (fun x : Phase d => A (z.1,x)) = fun x => uδ (z.1,x) := by
      funext x
      exact (hzA x).symm
    have hq : GKEK.gradQ A z = GKEK.gradQ uδ z := by
      change gradient (fun q => A (z.1, Phase.mk q z.2.p)) z.2.q = _
      exact congrArg (fun f : Phase d → ℝ =>
        gradient (fun q => f (Phase.mk q z.2.p)) z.2.q) hSlice
    have hp : GKEK.gradP A z = GKEK.gradP uδ z := by
      change gradient (fun p => A (z.1, Phase.mk z.2.q p)) z.2.p = _
      exact congrArg (fun f : Phase d → ℝ =>
        gradient (fun p => f (Phase.mk z.2.q p)) z.2.p) hSlice
    have hL : GKEK.lapP A z = GKEK.lapP uδ z := by
      change Δ (fun p => A (z.1, Phase.mk z.2.q p)) z.2.p = _
      have hSliceP : (fun p : Pos d => A (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
          fun p => uδ (z.1, Phase.mk z.2.q p) := by
        filter_upwards with p
        exact congrFun hSlice (Phase.mk z.2.q p)
      exact (InnerProductSpace.laplacian_congr_nhds hSliceP).eq_of_nhds
    have hOp : (if direction = .forward then GKEK.generator U γ ε
        else GKEK.adjOp U γ ε) A z =
        (if direction = .forward then GKEK.generator U γ ε
        else GKEK.adjOp U γ ε) uδ z := by
      cases direction with
      | forward =>
          change inner ℝ z.2.p (GKEK.gradQ A z) -
              inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP A z) +
              γ * ε * GKEK.lapP A z =
            inner ℝ z.2.p (GKEK.gradQ uδ z) -
              inner ℝ (gradient U z.2.q + γ • z.2.p) (GKEK.gradP uδ z) +
              γ * ε * GKEK.lapP uδ z
          rw [hq, hp, hL]
      | adjoint =>
          change -inner ℝ z.2.p (GKEK.gradQ A z) +
              inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP A z) +
              γ * ε * GKEK.lapP A z =
            -inner ℝ z.2.p (GKEK.gradQ uδ z) +
              inner ℝ (gradient U z.2.q - γ • z.2.p) (GKEK.gradP uδ z) +
              γ * ε * GKEK.lapP uδ z
          rw [hq, hp, hL]
    calc
      B z = (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε) A z + spacetimePhaseMollify φ δ s z.1 z.2 -
          commutator u direction γ φ δ z.1 z.2 +
          (if direction = .forward then 1 else -1) *
            momentumDivergence (fun y => forceCommutator U φ δ u y.1 y.2) z := hzEq
      _ = (if direction = .forward then GKEK.generator U γ ε
          else GKEK.adjOp U γ ε) uδ z + spacetimePhaseMollify φ δ s z.1 z.2 -
          commutator u direction γ φ δ z.1 z.2 +
          (if direction = .forward then 1 else -1) *
            momentumDivergence (fun y => forceCommutator U φ δ u y.1 y.2) z := by rw [hOp]
    
  have hXcompact : IsCompact (Prod.snd '' K₁) := hK₁.image continuous_snd
  obtain ⟨R, hR⟩ := (hXcompact.image continuous_norm).bddAbove
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 0)
  have hXball : Prod.snd '' K₁ ⊆ Metric.closedBall (0 : Phase d) (n : ℝ) := by
    intro x hx
    have hxR : ‖x‖ ≤ R := hR ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_trans hxR (le_of_lt (lt_of_le_of_lt (le_max_left R 0) hn))
  obtain ⟨M, _hMInt, hMLp, hBound⟩ := hKernelBound n 0
  have hBoundK : ∀ᵐ t ∂volume, ∀ x ∈ Prod.snd '' K₁, ‖B (t,x)‖ ≤ M t := by
    filter_upwards [hBound] with t ht
    intro x hx
    simpa using ht x (hXball hx)
  have hBmem : MemLp B 2 (volume.restrict K₁) := by
    apply localChainMollifiedMemLpOnCompact K₁ hK₁ B
      hBmeas.aestronglyMeasurable
    exact ⟨M, hMLp, hBoundK⟩
  have hBmemK : MemLp B 2 (volume.restrict K) :=
    hBmem.mono_measure (Measure.restrict_mono_set _ hKK₁)
  have hS := localChainMollifiedScalarSourceMemLp γ direction I D hD φ hφ δ u s
    huMem hs K₁ hK₁ hK₁interior
  have hSmemK : MemLp (fun z => spacetimePhaseMollify φ δ s z.1 z.2 -
      commutator u direction γ φ δ z.1 z.2) 2 (volume.restrict K) :=
    hS.mono_measure (Measure.restrict_mono_set _ hKK₁)
  have hForce := localChainMollifiedForceMemLp U I D hD hUloc φ hφ δ u huMem
    K₁ hK₁ hK₁interior
  have hFTC : ∀ (x : Phase d) (a b : ℝ), a ≤ b →
      ContinuousOn (fun t => uδ (t,x)) (Icc a b) ∧
        IntervalIntegrable (fun t => Dδ (t,x)) volume a b ∧
        uδ (b,x) = uδ (a,x) + ∫ t in Icc a b, Dδ (t,x) ∂volume := by
    simpa [uδ, Dδ] using hTime.2.1
  have hSpatialSmooth : ∀ t, ContDiff ℝ 2 (fun x : Phase d => uδ (t,x)) := by
    intro t
    exact (hPhase.1 t).of_le (by norm_num)
  have hJets : ∀ k : ℕ, k ≤ 2 → Continuous (fun z : ℝ × Phase d =>
      iteratedFDeriv ℝ k (fun y : Phase d => uδ (z.1,y)) z.2) := by
    intro k hk
    simpa [uδ] using hPhase.2 k hk
  have huδContinuous : Continuous uδ := by
    let e := continuousMultilinearCurryFin0 ℝ (Phase d) ℝ
    have hJet0 := hPhase.2 0 (by norm_num)
    have hComp : Continuous (fun z : ℝ × Phase d =>
        e (iteratedFDeriv ℝ 0 (fun y : Phase d => uδ (z.1,y)) z.2)) :=
      e.continuous.comp hJet0
    have hEval : (fun z : ℝ × Phase d =>
        e (iteratedFDeriv ℝ 0 (fun y : Phase d => uδ (z.1,y)) z.2)) = uδ := by
      funext z
      simp [e, iteratedFDeriv_zero_eq_comp]
    rw [← hEval]
    exact hComp
  have hUcontinuous : ContinuousOn U (GKEK.projQ D) := hUloc.continuousOn
  have hKphase : Prod.snd '' K ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hK₁D (hKK₁ hz)).2
  obtain ⟨hForceL2, hDivL2⟩ := hForce
  have hForceL2K : MemLp (fun z => forceCommutator U φ δ u z.1 z.2) 2
      (volume.restrict K) := hForceL2.mono_measure (Measure.restrict_mono_set _ hKK₁)
  have hDivL2K : MemLp (momentumDivergence
      (fun z => forceCommutator U φ δ u z.1 z.2)) 2 (volume.restrict K) :=
    hDivL2.mono_measure (Measure.restrict_mono_set _ hKK₁)
  have hFormulaK : ∀ᵐ z ∂(volume.restrict K), Dδ z =
      (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
          uδ z + spacetimePhaseMollify φ δ s z.1 z.2 -
        commutator u direction γ φ δ z.1 z.2 +
        (if direction = .forward then 1 else -1) *
          momentumDivergence (fun y => forceCommutator U φ δ u y.1 y.2) z :=
    ae_mono (Measure.restrict_mono_set _ hKK₁) hFormula
  have hTimeIBP := localChainMollifiedWeightedTimeIBP U ε hε D hUcontinuous K hK
    hKphase uδ Dδ huδContinuous hBmemK hFTC β
    (hβ.of_le (by norm_num))
  have hSpaceIBP := localChainMollifiedWeightedSpaceIBP U γ ε hγ hε direction D hD
    hUloc K hK hKphase uδ hSpatialSmooth hJets β hβ
  have hBalance := localChainMollifiedWeightedBalance U γ ε hγ hε direction I D hI hD
    hUloc φ hφ δ u s huLI K hK hKI uδ Dδ hSpatialSmooth hJets hBmemK hSmemK
    hForceL2K hDivL2K hFormulaK β hβ
  refine ⟨uδ, Dδ, hRep, ?_, ?_, hBmem, hFormula, ?_, ?_⟩
  · intro t
    simpa [uδ] using hPhase.1 t
  · rcases hTime.1 with ⟨S, hSnull, hderiv⟩
    refine ⟨S, ?_, ?_⟩
    · apply le_antisymm
      · exact (Measure.restrict_apply_le _ _).trans_eq hSnull
      · exact bot_le
    · intro t ht x
      simpa [uδ, Dδ] using hderiv t ht x
  · intro x a b hab hxK₁
    simpa [uδ, Dδ] using hFTC x a b hab
  · intro ψ hψ hψK
    have hTimeIBP' := hTimeIBP ψ hψ hψK
    have hSpaceIBP' := hSpaceIBP ψ hψ hψK
    have hSplit :
        (∫ z in K, β (uδ z) *
          (-GKEK.dT ψ z - GKEK.gibbsAdjointTestOperator direction U γ ε ψ z)
            ∂(volume.prod (GKEK.gibbs U ε))) =
          (∫ z in K, β (uδ z) * (-GKEK.dT ψ z)
            ∂(volume.prod (GKEK.gibbs U ε))) -
          (∫ z in K, β (uδ z) * GKEK.gibbsAdjointTestOperator direction U γ ε ψ z
            ∂(volume.prod (GKEK.gibbs U ε))) := by
      rw [← integral_sub hTimeIBP'.1 hSpaceIBP'.1]
      congr 1
      funext z
      ring
    calc
      _ = (∫ z in K, (ψ z * deriv β (uδ z)) * Dδ z
              ∂(volume.prod (GKEK.gibbs U ε))) -
            (∫ z in K, (ψ z * deriv β (uδ z)) *
              (if direction = .forward then GKEK.generator U γ ε
                else GKEK.adjOp U γ ε) uδ z
                ∂(volume.prod (GKEK.gibbs U ε))) := by
        rw [hSplit]
        rw [hTimeIBP'.2, hSpaceIBP'.2]
        ring
      _ = ∫ z in K, ψ z * deriv β (uδ z) *
            (spacetimePhaseMollify φ δ s z.1 z.2 -
              commutator u direction γ φ δ z.1 z.2)
              ∂(volume.prod (GKEK.gibbs U ε)) -
            (if direction = .forward then 1 else -1) *
              ∫ z in K,
                inner ℝ (forceCommutator U φ δ u z.1 z.2)
                  (GKEK.gradP (fun y => ψ y * deriv β (uδ y) *
                    GKEK.gibbsDensity U ε y.2) z) ∂(volume.prod volume) := by
        simpa using hBalance ψ hψ hψK

end GKEK.Internal.Cauchy

end
