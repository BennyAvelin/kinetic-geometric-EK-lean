/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.CompactC2WeightedIbp
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquationLocalPhaseAdjoint.PotentialExtension

import TauCeti.Analysis.Calculus.BumpFunction.DerivativeApproximation

/-!
# Local weighted spatial adjoint for the mollified chain rule
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Laplacian ContDiff

namespace GKEK.Internal.Cauchy

private theorem weightedAdjoint_iteratedFDerivEval_tendsto {d k : ℕ}
    (fSeq : ℕ → Phase d → ℝ) (f : Phase d → ℝ) (K : Set (Phase d))
    (x : Phase d)
    (hlim : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (fSeq n))
      (iteratedFDeriv ℝ k f) atTop K) (hx : x ∈ K) (v : Fin k → Phase d) :
    Tendsto (fun n => iteratedFDeriv ℝ k (fSeq n) x v) atTop
      (𝓝 (iteratedFDeriv ℝ k f x v)) := by
  have hpoint := hlim.tendsto_at hx
  have hEval : Continuous
      (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase d) ℝ => A v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => Phase d) ℝ v).continuous
  exact (hEval.continuousAt.tendsto).comp hpoint

private theorem weightedAdjoint_norm_eventually_le {α E : Type*}
    [NormedAddCommGroup E] {F : ℕ → α → E} {f : α → E} {K : Set α}
    (h : TendstoUniformlyOn F f atTop K) :
    ∀ᶠ n in atTop, ∀ x ∈ K, ‖F n x‖ ≤ ‖f x‖ + 1 := by
  rw [Metric.tendstoUniformlyOn_iff] at h
  filter_upwards [h 1 zero_lt_one] with n hn
  intro x hx
  have hdist : dist (F n x) (f x) < 1 := by simpa [dist_comm] using hn x hx
  have hsub : ‖F n x - f x‖ < 1 := by simpa only [dist_eq_norm] using hdist
  calc
    ‖F n x‖ = ‖(F n x - f x) + f x‖ := by congr 1; abel
    _ ≤ ‖F n x - f x‖ + ‖f x‖ := norm_add_le _ _
    _ ≤ ‖f x‖ + 1 := by linarith

private theorem weightedAdjoint_normBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [SeminormedAddGroup β] {K : Set α}
    (hK : IsCompact K) (g : α → β) (hg : ContinuousOn g K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left C 0)

private theorem weightedAdjoint_opSeq_tendsto {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (x : Phase d)
    (fSeq : ℕ → Phase d → ℝ) (hSeq : ∀ n, ContDiff ℝ 2 (fSeq n))
    (f : Phase d → ℝ) (hf : ContDiff ℝ 2 f) (K : Set (Phase d))
    (hlim : ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ k (fSeq n)) (iteratedFDeriv ℝ k f) atTop K)
    (hx : x ∈ K) :
    Tendsto (fun n => GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x)) atTop
      (𝓝 (GKEK.adjOp U γ ε (fun z => f z.2) (0,x))) := by
  have hderiv (v : Phase d) :
      Tendsto (fun n => fderiv ℝ (fSeq n) x v) atTop
        (𝓝 (fderiv ℝ f x v)) := by
    have h := weightedAdjoint_iteratedFDerivEval_tendsto fSeq f K x
      (hlim 1 (by norm_num)) hx (fun _ : Fin 1 => v)
    simpa only [iteratedFDeriv_one_apply] using h
  have hlap : Tendsto
      (fun n => GKEK.lapP (fun z => fSeq n z.2) (0,x)) atTop
      (𝓝 (GKEK.lapP (fun z => f z.2) (0,x))) := by
    have heval (i : Fin d) : Tendsto
        (fun n => iteratedFDeriv ℝ 2 (fSeq n) x
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)])
        atTop (𝓝 (iteratedFDeriv ℝ 2 f x
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)])) :=
      weightedAdjoint_iteratedFDerivEval_tendsto fSeq f K x
        (hlim 2 (by norm_num)) hx _
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (by
      intro i hi
      exact heval i)
    have hsum' : Tendsto
        (fun n => ∑ i : Fin d, iteratedFDeriv ℝ 2 (fSeq n) x
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)])
        atTop (𝓝 (∑ i : Fin d, iteratedFDeriv ℝ 2 f x
          ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)])) := by
      simpa using hsum
    have hsumSeq (n : ℕ) :=
      GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv (fSeq n) (hSeq n) x
    have hsumLimit := GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv f hf x
    rw [show (fun n => GKEK.lapP (fun z => fSeq n z.2) (0,x)) =
      fun n => ∑ i : Fin d, iteratedFDeriv ℝ 2 (fSeq n) x
        ![Phase.mk 0 (EuclideanSpace.single i 1), Phase.mk 0 (EuclideanSpace.single i 1)] from by
          funext n; exact hsumSeq n,
      show GKEK.lapP (fun z => f z.2) (0,x) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 f x
          ![Phase.mk 0 (EuclideanSpace.single i 1),
            Phase.mk 0 (EuclideanSpace.single i 1)] from hsumLimit]
    exact hsum'
  have hC1 (n : ℕ) : ContDiff ℝ 1 (fSeq n) := (hSeq n).of_le (by norm_num)
  have hC1f : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hq (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) :
      inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0,x)) =
        fderiv ℝ g x (Phase.mk x.p 0) := by
    have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g hg x x.p 0
    simpa using h.symm
  have hp (g : Phase d → ℝ) (hg : ContDiff ℝ 1 g) :
      inner ℝ (gradient U x.q - γ • x.p)
        (GKEK.gradP (fun z => g z.2) (0,x)) =
        fderiv ℝ g x (Phase.mk 0 (gradient U x.q - γ • x.p)) := by
    have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g hg x 0 (gradient U x.q - γ • x.p)
    simpa using h.symm
  have hqSeq := hderiv (Phase.mk x.p 0)
  have hpSeq := hderiv (Phase.mk 0 (gradient U x.q - γ • x.p))
  have hdiff (n : ℕ) :
      GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x) =
        -fderiv ℝ (fSeq n) x (Phase.mk x.p 0) +
          fderiv ℝ (fSeq n) x (Phase.mk 0 (gradient U x.q - γ • x.p)) +
            γ * ε * GKEK.lapP (fun z => fSeq n z.2) (0,x) := by
    simp only [GKEK.adjOp, hq (fSeq n) (hC1 n), hp (fSeq n) (hC1 n)]
  have hdiffLimit :
      GKEK.adjOp U γ ε (fun z => f z.2) (0,x) =
        -fderiv ℝ f x (Phase.mk x.p 0) +
          fderiv ℝ f x (Phase.mk 0 (gradient U x.q - γ • x.p)) +
            γ * ε * GKEK.lapP (fun z => f z.2) (0,x) := by
    simp only [GKEK.adjOp, hq f hC1f, hp f hC1f]
  have hcoeff :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε))).mul hlap
  simpa only [hdiff, hdiffLimit] using hqSeq.neg.add hpSeq |>.add hcoeff

private theorem weightedAdjoint_operator_zero_off_tsupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (a : Phase d → ℝ)
    (ha : ContDiff ℝ 2 a) (direction : GKEK.KineticOperatorDirection)
    {x : Phase d} (hx : x ∉ tsupport a) :
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => a z.2) (0,x) = 0 := by
  have hEq : a =ᶠ[𝓝 x] (fun _ : Phase d => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
  have hderiv := GKEK.Internal.Cauchy.lionsStationaryDerivatives_congr
    a (fun _ => (0 : ℝ)) x ha.contDiffAt hEq
  cases direction with
  | forward =>
      simp only [GKEK.gibbsAdjointTestOperator, GKEK.adjOp]
      rw [hderiv.1, hderiv.2.1, hderiv.2.2]
      simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  | adjoint =>
      simp only [GKEK.gibbsAdjointTestOperator, GKEK.generator]
      rw [hderiv.1, hderiv.2.1, hderiv.2.2]
      simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem weightedCompactAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f a : Phase d → ℝ)
    (hf : IsPhaseC2Test f) (ha : IsPhaseTest a)
    (direction : GKEK.KineticOperatorDirection) :
    (∫ x, f x * GKEK.gibbsAdjointTestOperator direction U γ ε
        (fun z => a z.2) (0,x) ∂GKEK.gibbs U ε) =
      ∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε else GKEK.adjOp U γ ε)
        (fun z => f z.2) (0,x) ∂GKEK.gibbs U ε := by
  cases direction with
  | forward =>
      have h := GKEK.Internal.Cauchy.lionsCompactC2WeightedIbp U γ ε hγ hε hLip f a hf ha
      simpa [GKEK.gibbsAdjointTestOperator] using h.symm
  | adjoint =>
      classical
      obtain ⟨fSeq, L, hL, hLU, hSeq, hlim⟩ :=
        hf.1.exists_contDiff_hasCompactSupport_tendstoUniformly_iteratedFDeriv
          hf.2 isOpen_univ (by simp)
      let K : Set (Phase d) := tsupport a
      let μ := GKEK.gibbs U ε
      have hK : IsCompact K := by simpa [K] using ha.2.isCompact
      have hμK : μ K < ⊤ := by
        exact (GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
          U γ ε hγ hε hLip K hK).1
      obtain ⟨C, hC, hOp⟩ :=
        (GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
          U γ ε hγ hε hLip K hK).2
      have hlimOn (k : ℕ) (hk : k ≤ 2) :
          TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (fSeq n))
            (iteratedFDeriv ℝ k f) atTop K := by
        exact (hlim k (by exact_mod_cast hk)).tendstoUniformlyOn
      have hseqC2 (n : ℕ) : ContDiff ℝ 2 (fSeq n) := (hSeq n).1.of_le (by norm_num)
      have hseqTest (n : ℕ) : IsPhaseTest (fSeq n) := by
        refine ⟨(hSeq n).1, ?_⟩
        exact hL.of_isClosed_subset (isClosed_tsupport (fSeq n)) (hSeq n).2
      have hgenSupport : Function.support
          (fun x => GKEK.generator U γ ε (fun z => a z.2) (0,x)) ⊆ K := by
        intro x hx
        by_contra hxK
        have hz := weightedAdjoint_operator_zero_off_tsupport U γ ε a
          (ha.1.of_le (by norm_num)) .adjoint hxK
        exact (Function.mem_support.mp hx) (by
          simpa [GKEK.gibbsAdjointTestOperator] using hz)
      have hAdjSupport : Function.support
          (fun x => GKEK.adjOp U γ ε (fun z => a z.2) (0,x)) ⊆ K := by
        intro x hx
        by_contra hxK
        have hz := weightedAdjoint_operator_zero_off_tsupport U γ ε a
          (ha.1.of_le (by norm_num)) .forward hxK
        exact (Function.mem_support.mp hx) (by simpa [GKEK.gibbsAdjointTestOperator] using hz)
      have hgenInt (n : ℕ) : Integrable
          (fun x => fSeq n x * GKEK.generator U γ ε (fun z => a z.2) (0,x)) μ := by
        have h := hOp .adjoint a (ha.1.of_le (by norm_num))
        have h' := h.2.2 (fSeq n) (hseqC2 n).continuous (Or.inr hgenSupport)
        simpa [μ, GKEK.gibbsAdjointTestOperator] using h'
      have hgenIntLimit : Integrable
          (fun x => f x * GKEK.generator U γ ε (fun z => a z.2) (0,x)) μ := by
        have h := hOp .adjoint a (ha.1.of_le (by norm_num))
        have h' := h.2.2 f hf.1.continuous (Or.inr hgenSupport)
        simpa [μ, GKEK.gibbsAdjointTestOperator] using h'
      have hadjInt (n : ℕ) : Integrable
          (fun x => a x * GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x)) μ := by
        have h := hOp .forward (fSeq n) (hseqC2 n)
        have h' := h.2.2 a ha.1.continuous (Or.inl (subset_tsupport a))
        simpa [μ, GKEK.gibbsAdjointTestOperator] using h'
      have hadjIntLimit : Integrable
          (fun x => a x * GKEK.adjOp U γ ε (fun z => f z.2) (0,x)) μ := by
        have h := hOp .forward f hf.1
        have h' := h.2.2 a ha.1.continuous (Or.inl (subset_tsupport a))
        simpa [μ, GKEK.gibbsAdjointTestOperator] using h'
      have hM0Data := weightedAdjoint_normBoundOnCompact hK f hf.1.continuous.continuousOn
      obtain ⟨M0, hM0nonneg, hM0⟩ := hM0Data
      have hvalueEventual := weightedAdjoint_norm_eventually_le (hlimOn 0 (by norm_num))
      have hvalueBound : ∀ᶠ n in atTop, ∀ x ∈ K, ‖fSeq n x‖ ≤ M0 + 1 := by
        filter_upwards [hvalueEventual] with n hn x hx
        calc
          ‖fSeq n x‖ = ‖iteratedFDeriv ℝ 0 (fSeq n) x‖ := by rw [norm_iteratedFDeriv_zero]
          _ ≤ ‖iteratedFDeriv ℝ 0 f x‖ + 1 := hn x hx
          _ ≤ M0 + 1 := by simpa only [norm_iteratedFDeriv_zero] using add_le_add (hM0 x hx) le_rfl
      have hA1Data := weightedAdjoint_normBoundOnCompact hK (fderiv ℝ a)
        (ha.1.continuous_fderiv (by norm_num)).continuousOn
      obtain ⟨A1, hA1nonneg, hA1⟩ := hA1Data
      have hA2Data := weightedAdjoint_normBoundOnCompact hK (iteratedFDeriv ℝ 2 a)
        (ha.1.continuous_iteratedFDeriv (by norm_num)).continuousOn
      obtain ⟨A2, hA2nonneg, hA2⟩ := hA2Data
      have hMaData := weightedAdjoint_normBoundOnCompact hK a ha.1.continuous.continuousOn
      obtain ⟨Ma, hManonneg, hMa⟩ := hMaData
      have hlim1 := hlimOn 1 (by norm_num)
      have hlim2 := hlimOn 2 (by norm_num)
      have hderivEventual := weightedAdjoint_norm_eventually_le hlim1
      have hhessianEventual := weightedAdjoint_norm_eventually_le hlim2
      have hF1Data := weightedAdjoint_normBoundOnCompact hK (fderiv ℝ f)
        (hf.1.continuous_fderiv (by norm_num)).continuousOn
      obtain ⟨F1, hF1nonneg, hF1⟩ := hF1Data
      have hF2Data := weightedAdjoint_normBoundOnCompact hK (iteratedFDeriv ℝ 2 f)
        (hf.1.continuous_iteratedFDeriv (by norm_num)).continuousOn
      obtain ⟨F2, hF2nonneg, hF2⟩ := hF2Data
      have hderivBound : ∀ᶠ n in atTop, ∀ x ∈ K,
          ‖fderiv ℝ (fSeq n) x‖ ≤ F1 + 1 := by
        filter_upwards [hderivEventual] with n hn x hx
        calc
          ‖fderiv ℝ (fSeq n) x‖ = ‖iteratedFDeriv ℝ 1 (fSeq n) x‖ := by
            rw [norm_iteratedFDeriv_one]
          _ ≤ ‖iteratedFDeriv ℝ 1 f x‖ + 1 := hn x hx
          _ ≤ F1 + 1 := add_le_add (by simpa [norm_iteratedFDeriv_one] using hF1 x hx) le_rfl
      have hhessianBound : ∀ᶠ n in atTop, ∀ x ∈ K,
          ‖iteratedFDeriv ℝ 2 (fSeq n) x‖ ≤ F2 + 1 := by
        filter_upwards [hhessianEventual] with n hn x hx
        exact (hn x hx).trans (add_le_add (hF2 x hx) le_rfl)
      let Bgen : ℝ := (M0 + 1) * (C * (A1 + A2))
      have hBgen : 0 ≤ Bgen := by dsimp [Bgen]; positivity
      let boundGen : Phase d → ℝ := K.indicator (fun _ => Bgen)
      have hboundGenInt : Integrable boundGen μ := by
        rw [show boundGen = K.indicator (fun _ => Bgen) from rfl,
          integrable_indicator_iff hK.measurableSet]
        exact integrableOn_const (ne_of_lt hμK)
      let Fgen : ℕ → Phase d → ℝ := fun n x =>
        fSeq n x * GKEK.generator U γ ε (fun z => a z.2) (0,x)
      let fgen : Phase d → ℝ := fun x =>
        f x * GKEK.generator U γ ε (fun z => a z.2) (0,x)
      have hgenMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Fgen n) μ := by
        filter_upwards with n
        exact (hgenInt n).aestronglyMeasurable
      have hgenBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖Fgen n x‖ ≤ boundGen x := by
        filter_upwards [hvalueBound] with n hn
        filter_upwards with x
        by_cases hx : x ∈ K
        · have hLf := (hOp .adjoint a (ha.1.of_le (by norm_num))).2.1 x hx
          have hLf' : ‖GKEK.generator U γ ε (fun z => a z.2) (0,x)‖ ≤
              C * (‖fderiv ℝ a x‖ + ‖iteratedFDeriv ℝ 2 a x‖) := by
            simpa [GKEK.gibbsAdjointTestOperator] using hLf
          have hsum : ‖fderiv ℝ a x‖ + ‖iteratedFDeriv ℝ 2 a x‖ ≤ A1 + A2 :=
            add_le_add (hA1 x hx) (hA2 x hx)
          have hmul : ‖fSeq n x * GKEK.generator U γ ε (fun z => a z.2) (0,x)‖ ≤ Bgen := by
            calc
              _ = ‖fSeq n x‖ * ‖GKEK.generator U γ ε (fun z => a z.2) (0,x)‖ := norm_mul _ _
              _ ≤ (M0 + 1) * (C * (‖fderiv ℝ a x‖ + ‖iteratedFDeriv ℝ 2 a x‖)) :=
                mul_le_mul (hn x hx) hLf' (norm_nonneg _) (by positivity)
              _ ≤ Bgen := by dsimp [Bgen]; gcongr
          simpa [Fgen, boundGen, hx] using hmul
        · have hz := weightedAdjoint_operator_zero_off_tsupport U γ ε a
            (ha.1.of_le (by norm_num)) .adjoint hx
          have hzero : GKEK.generator U γ ε (fun z => a z.2) (0,x) = 0 := by
            simpa [GKEK.gibbsAdjointTestOperator] using hz
          simp [Fgen, boundGen, hx, hzero]
      have hvalueTendsto (x : Phase d) (hx : x ∈ K) :
          Tendsto (fun n => fSeq n x) atTop (𝓝 (f x)) := by
        have h := weightedAdjoint_iteratedFDerivEval_tendsto fSeq f K x
          (hlimOn 0 (by norm_num)) hx (fun i => Fin.elim0 i)
        simpa only [iteratedFDeriv_zero_apply] using h
      have hgenPointwise : ∀ᵐ x ∂μ,
          Tendsto (fun n => Fgen n x) atTop (𝓝 (fgen x)) := by
        apply Filter.Eventually.of_forall
        intro x
        by_cases hx : x ∈ K
        · simpa [Fgen, fgen] using (hvalueTendsto x hx).mul
            (tendsto_const_nhds : Tendsto (fun _ : ℕ =>
              GKEK.generator U γ ε (fun z => a z.2) (0,x)) atTop
              (𝓝 (GKEK.generator U γ ε (fun z => a z.2) (0,x))))
        · have hz := weightedAdjoint_operator_zero_off_tsupport U γ ε a
            (ha.1.of_le (by norm_num)) .adjoint hx
          have hzero : GKEK.generator U γ ε (fun z => a z.2) (0,x) = 0 := by
            simpa [GKEK.gibbsAdjointTestOperator] using hz
          simp [Fgen, fgen, hzero]
      have hgenTendsto : Tendsto (fun n => ∫ x, Fgen n x ∂μ) atTop
          (𝓝 (∫ x, fgen x ∂μ)) :=
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          boundGen hgenMeas hgenBound hboundGenInt hgenPointwise
      let Badj : ℝ := Ma * (C * ((F1 + 1) + (F2 + 1)))
      have hBadj : 0 ≤ Badj := by dsimp [Badj]; positivity
      let boundAdj : Phase d → ℝ := K.indicator (fun _ => Badj)
      have hboundAdjInt : Integrable boundAdj μ := by
        rw [show boundAdj = K.indicator (fun _ => Badj) from rfl,
          integrable_indicator_iff hK.measurableSet]
        exact integrableOn_const (ne_of_lt hμK)
      let Fadj : ℕ → Phase d → ℝ := fun n x =>
        a x * GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x)
      let fadj : Phase d → ℝ := fun x =>
        a x * GKEK.adjOp U γ ε (fun z => f z.2) (0,x)
      have hadjMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Fadj n) μ := by
        filter_upwards with n
        exact (hadjInt n).aestronglyMeasurable
      have hadjBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖Fadj n x‖ ≤ boundAdj x := by
        filter_upwards [hderivBound, hhessianBound] with n hn1 hn2
        filter_upwards with x
        by_cases hx : x ∈ K
        · have hLf := (hOp .forward (fSeq n) (hseqC2 n)).2.1 x hx
          have hLf' : ‖GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x)‖ ≤
              C * (‖fderiv ℝ (fSeq n) x‖ + ‖iteratedFDeriv ℝ 2 (fSeq n) x‖) := by
            simpa [GKEK.gibbsAdjointTestOperator] using hLf
          have hsum : ‖fderiv ℝ (fSeq n) x‖ +
              ‖iteratedFDeriv ℝ 2 (fSeq n) x‖ ≤ (F1 + 1) + (F2 + 1) :=
            add_le_add (hn1 x hx) (hn2 x hx)
          have hmul : ‖a x * GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x)‖ ≤ Badj := by
            calc
              _ = ‖a x‖ * ‖GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x)‖ := norm_mul _ _
              _ ≤ Ma * (C * (‖fderiv ℝ (fSeq n) x‖ +
                ‖iteratedFDeriv ℝ 2 (fSeq n) x‖)) :=
                mul_le_mul (hMa x hx) hLf' (norm_nonneg _) (by positivity)
              _ ≤ Badj := by dsimp [Badj]; gcongr
          simpa [Fadj, boundAdj, hx] using hmul
        · have hzero : a x = 0 := by
            by_contra hne
            exact hx (subset_tsupport a (Function.mem_support.mpr hne))
          simp [Fadj, boundAdj, hx, hzero]
      have hadjPointwise : ∀ᵐ x ∂μ,
          Tendsto (fun n => Fadj n x) atTop (𝓝 (fadj x)) := by
        apply Filter.Eventually.of_forall
        intro x
        by_cases hx : x ∈ K
        · exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => a x) atTop (𝓝 (a x))).mul
            (weightedAdjoint_opSeq_tendsto U γ ε x fSeq hseqC2 f hf.1 K hlimOn hx)
        · have hzero : a x = 0 := by
            by_contra hne
            exact hx (subset_tsupport a (Function.mem_support.mpr hne))
          simp [Fadj, fadj, hzero]
      have hadjTendsto : Tendsto (fun n => ∫ x, Fadj n x ∂μ) atTop
          (𝓝 (∫ x, fadj x ∂μ)) :=
        MeasureTheory.tendsto_integral_filter_of_dominated_convergence
          boundAdj hadjMeas hadjBound hboundAdjInt hadjPointwise
      have hterm (n : ℕ) :
          (∫ x, fSeq n x * GKEK.generator U γ ε (fun z => a z.2) (0,x) ∂μ) =
            ∫ x, a x * GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x) ∂μ := by
        simpa using (GKEK.Internal.Cauchy.lionsSmoothWeightedAdjoint U γ ε hγ hε hLip
          a (fSeq n) ha (hseqTest n))
      have hleft : Tendsto
          (fun n => ∫ x, fSeq n x * GKEK.generator U γ ε (fun z => a z.2) (0,x) ∂μ)
          atTop (𝓝 (∫ x, f x * GKEK.generator U γ ε (fun z => a z.2) (0,x) ∂μ)) := by
        simpa [Fgen, fgen, μ] using hgenTendsto
      have hright : Tendsto
          (fun n => ∫ x, a x * GKEK.adjOp U γ ε (fun z => fSeq n z.2) (0,x) ∂μ)
          atTop (𝓝 (∫ x, a x * GKEK.adjOp U γ ε (fun z => f z.2) (0,x) ∂μ)) := by
        simpa [Fadj, fadj, μ] using hadjTendsto
      exact tendsto_nhds_unique (hleft.congr' (Filter.Eventually.of_forall hterm)) hright

private theorem weightedAdjoint_integral_eq_set {d : ℕ}
    {μ : Measure (Phase d)} {K : Set (Phase d)} (hK : MeasurableSet K)
    (g : Phase d → ℝ) (hg : Integrable g μ)
    (hsupp : Function.support g ⊆ K) :
    (∫ x, g x ∂μ) = ∫ x in K, g x ∂μ := by
  calc
    (∫ x, g x ∂μ) = (∫ x in K, g x ∂μ) + ∫ x in Kᶜ, g x ∂μ :=
      (integral_add_compl hK hg).symm
    _ = ∫ x in K, g x ∂μ := by
      rw [setIntegral_eq_zero_of_forall_eq_zero (t := Kᶜ) (fun x hx => by
        by_contra hne
        exact hx (hsupp (Function.mem_support.mpr hne)))]
      simp

private theorem weightedAdjoint_stationaryOperator_congr_germ {d : ℕ}
    (U V : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (f g : Phase d → ℝ) (x : Phase d)
    (hf : ContDiffAt ℝ 2 f x) (hfg : f =ᶠ[𝓝 x] g)
    (hUV : gradient U x.q = gradient V x.q) :
    (if direction = .forward then GKEK.generator U γ ε (fun z => f z.2) (0,x)
      else GKEK.adjOp U γ ε (fun z => f z.2) (0,x)) =
    (if direction = .forward then GKEK.generator V γ ε (fun z => g z.2) (0,x)
      else GKEK.adjOp V γ ε (fun z => g z.2) (0,x)) := by
  have hderiv := GKEK.Internal.Cauchy.lionsStationaryDerivatives_congr f g x hf hfg
  cases direction with
  | forward =>
      change GKEK.generator U γ ε (fun z => f z.2) (0,x) =
        GKEK.generator V γ ε (fun z => g z.2) (0,x)
      unfold GKEK.generator
      rw [hUV, hderiv.1, hderiv.2.1, hderiv.2.2]
  | adjoint =>
      change GKEK.adjOp U γ ε (fun z => f z.2) (0,x) =
        GKEK.adjOp V γ ε (fun z => g z.2) (0,x)
      unfold GKEK.adjOp
      rw [hUV, hderiv.1, hderiv.2.1, hderiv.2.2]

private theorem weightedAdjoint_testOperator_congr_potential {d : ℕ}
    (U V : Pos d → ℝ) (γ ε : ℝ) (direction : GKEK.KineticOperatorDirection)
    (a : Phase d → ℝ) (x : Phase d)
    (hUV : gradient U x.q = gradient V x.q) :
    GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => a z.2) (0,x) =
      GKEK.gibbsAdjointTestOperator direction V γ ε (fun z => a z.2) (0,x) := by
  cases direction with
  | forward =>
      change GKEK.adjOp U γ ε (fun z => a z.2) (0,x) =
        GKEK.adjOp V γ ε (fun z => a z.2) (0,x)
      unfold GKEK.adjOp
      rw [hUV]
  | adjoint =>
      change GKEK.generator U γ ε (fun z => a z.2) (0,x) =
        GKEK.generator V γ ε (fun z => a z.2) (0,x)
      unfold GKEK.generator
      rw [hUV]

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule). The local potential is
extended near the compact test support, and the weighted adjoint identity is first proved for the
compactly supported localization of the twice differentiable function. -/
theorem localChainWeightedSpatialAdjoint {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (GKEK.projQ D) U)
    (f a : Phase d → ℝ) (hf : ContDiff ℝ 2 f) (ha : IsPhaseTest a)
    (haD : tsupport a ⊆ D) :
    (∫ x, f x * GKEK.gibbsAdjointTestOperator direction U γ ε
        (fun z => a z.2) (0,x) ∂GKEK.gibbs U ε) =
      ∫ x, a x * (if direction = .forward then
        GKEK.generator U γ ε else GKEK.adjOp U γ ε)
        (fun z => f z.2) (0,x) ∂GKEK.gibbs U ε := by
  classical
  let K : Set (Phase d) := tsupport a
  have hK : IsCompact K := by simpa [K] using ha.2.isCompact
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := haD
  obtain ⟨η, hη, _, hηlocal, hηcpt, _⟩ :=
    hK.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (by simp)
  let F : Phase d → ℝ := fun x => f x * η x
  have hF : IsPhaseC2Test F := by
    refine ⟨?_, ?_⟩
    · change ContDiff ℝ 2 (fun x => f x * η x)
      exact hf.mul (hη.of_le (by norm_num))
    · change HasCompactSupport (fun x => f x * η x)
      exact hηcpt.mul_left
  have hFlocal : ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
    intro x hx
    filter_upwards [hηlocal x hx] with y hy
    simp [F, hy]
  obtain ⟨V, hVLip, hUV⟩ :=
    GKEK.Internal.Cauchy.exists_locallyLipschitz_eventuallyEq_on_phaseCompact
      U D K hD hK hKD hUloc
  have hmeasure : (GKEK.gibbs U ε).restrict K = (GKEK.gibbs V ε).restrict K := by
    rw [GKEK.gibbs, GKEK.gibbs, restrict_withDensity hKmeas, restrict_withDensity hKmeas]
    apply withDensity_congr_ae
    apply (ae_restrict_iff' hKmeas).2
    filter_upwards with x hx
    have hvalue := (hUV x hx).eq_of_nhds
    simp [GKEK.ham, hvalue]
  have hpotentialGradient (x : Phase d) (hx : x ∈ K) :
      gradient U x.q = gradient V x.q := (hUV x hx).gradient_eq
  have htestOperatorEq (x : Phase d) (hx : x ∈ K) :
      GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => a z.2) (0,x) =
        GKEK.gibbsAdjointTestOperator direction V γ ε (fun z => a z.2) (0,x) :=
    weightedAdjoint_testOperator_congr_potential U V γ ε direction a x
      (hpotentialGradient x hx)
  have hrightOperatorEq (x : Phase d) (hx : x ∈ K) :
      (if direction = .forward then GKEK.generator U γ ε (fun z => f z.2) (0,x)
        else GKEK.adjOp U γ ε (fun z => f z.2) (0,x)) =
      (if direction = .forward then GKEK.generator V γ ε (fun z => F z.2) (0,x)
        else GKEK.adjOp V γ ε (fun z => F z.2) (0,x)) := by
    exact weightedAdjoint_stationaryOperator_congr_germ U V γ ε direction f F x
      hf.contDiffAt (hFlocal x hx).symm (hpotentialGradient x hx)
  let LU : Phase d → ℝ := fun x =>
    f x * GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => a z.2) (0,x)
  let LV : Phase d → ℝ := fun x =>
    F x * GKEK.gibbsAdjointTestOperator direction V γ ε (fun z => a z.2) (0,x)
  let RU : Phase d → ℝ := fun x => a x *
    (if direction = .forward then GKEK.generator U γ ε else GKEK.adjOp U γ ε)
      (fun z => f z.2) (0,x)
  let RV : Phase d → ℝ := fun x => a x *
    (if direction = .forward then GKEK.generator V γ ε else GKEK.adjOp V γ ε)
      (fun z => F z.2) (0,x)
  have hLUeq (x : Phase d) (hx : x ∈ K) : LU x = LV x := by
    have hFvalue : F x = f x := (hFlocal x hx).eq_of_nhds
    simp only [LU, LV, hFvalue, htestOperatorEq x hx]
  have hRUeq (x : Phase d) (hx : x ∈ K) : RU x = RV x := by
    have hRUval : RU x = a x *
        (if direction = .forward then GKEK.generator U γ ε (fun z => f z.2) (0,x)
          else GKEK.adjOp U γ ε (fun z => f z.2) (0,x)) := by
      cases direction <;> rfl
    have hRVval : RV x = a x *
        (if direction = .forward then GKEK.generator V γ ε (fun z => F z.2) (0,x)
          else GKEK.adjOp V γ ε (fun z => F z.2) (0,x)) := by
      cases direction <;> rfl
    rw [hRUval, hRVval, hrightOperatorEq x hx]
  have hLUsupp : Function.support LU ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero := weightedAdjoint_operator_zero_off_tsupport U γ ε a
      (ha.1.of_le (by norm_num)) direction hxK
    exact (Function.mem_support.mp hx) (by simpa [LU] using congrArg (fun y => f x * y) hzero)
  have hLVsupp : Function.support LV ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero := weightedAdjoint_operator_zero_off_tsupport V γ ε a
      (ha.1.of_le (by norm_num)) direction hxK
    exact (Function.mem_support.mp hx) (by simpa [LV] using congrArg (fun y => F x * y) hzero)
  have htestOperatorVSupport : Function.support
      (fun x => GKEK.gibbsAdjointTestOperator direction V γ ε
        (fun z => a z.2) (0,x)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero := weightedAdjoint_operator_zero_off_tsupport V γ ε a
      (ha.1.of_le (by norm_num)) direction hxK
    exact (Function.mem_support.mp hx) (by
      simpa [GKEK.gibbsAdjointTestOperator] using hzero)
  have hRUsupp : Function.support RU ⊆ K := by
    intro x hx
    exact subset_tsupport a (Function.mem_support.mpr (by
      intro hzero
      exact (Function.mem_support.mp hx) (by simp [RU, hzero])))
  have hRVsupp : Function.support RV ⊆ K := by
    intro x hx
    exact subset_tsupport a (Function.mem_support.mpr (by
      intro hzero
      exact (Function.mem_support.mp hx) (by simp [RV, hzero])))
  obtain ⟨_, C, hC, hOp⟩ :=
    GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
      V γ ε hγ hε hVLip K hK
  have hLVint : Integrable LV (GKEK.gibbs V ε) := by
    have h := hOp direction a (ha.1.of_le (by norm_num))
    have h' := h.2.2 F hF.1.continuous (Or.inr htestOperatorVSupport)
    simpa [LV] using h'
  have hRVint : Integrable RV (GKEK.gibbs V ε) := by
    cases direction with
    | forward =>
        have h := hOp .adjoint F hF.1
        have h' := h.2.2 a ha.1.continuous (Or.inl (by simpa [K] using subset_tsupport a))
        simpa [RV, GKEK.gibbsAdjointTestOperator] using h'
    | adjoint =>
        have h := hOp .forward F hF.1
        have h' := h.2.2 a ha.1.continuous (Or.inl (by simpa [K] using subset_tsupport a))
        simpa [RV, GKEK.gibbsAdjointTestOperator] using h'
  have hLUon : IntegrableOn LU K (GKEK.gibbs U ε) := by
    change Integrable LU ((GKEK.gibbs U ε).restrict K)
    rw [hmeasure]
    apply hLVint.integrableOn.congr_fun_ae
    apply (ae_restrict_iff' hKmeas).2
    filter_upwards with x hx
    exact (hLUeq x hx).symm
  have hRUon : IntegrableOn RU K (GKEK.gibbs U ε) := by
    change Integrable RU ((GKEK.gibbs U ε).restrict K)
    rw [hmeasure]
    apply hRVint.integrableOn.congr_fun_ae
    apply (ae_restrict_iff' hKmeas).2
    filter_upwards with x hx
    exact (hRUeq x hx).symm
  have hLUint : Integrable LU (GKEK.gibbs U ε) :=
    (integrableOn_iff_integrable_of_support_subset hLUsupp).mp hLUon
  have hRUint : Integrable RU (GKEK.gibbs U ε) :=
    (integrableOn_iff_integrable_of_support_subset hRUsupp).mp hRUon
  have hleftTransfer :
      (∫ x, LU x ∂GKEK.gibbs U ε) = ∫ x, LV x ∂GKEK.gibbs V ε := by
    calc
      (∫ x, LU x ∂GKEK.gibbs U ε) = ∫ x in K, LU x ∂GKEK.gibbs U ε :=
        weightedAdjoint_integral_eq_set hKmeas LU hLUint hLUsupp
      _ = ∫ x in K, LU x ∂GKEK.gibbs V ε := by rw [hmeasure]
      _ = ∫ x in K, LV x ∂GKEK.gibbs V ε := by
        apply setIntegral_congr_fun hKmeas
        exact hLUeq
      _ = ∫ x, LV x ∂GKEK.gibbs V ε :=
        (weightedAdjoint_integral_eq_set hKmeas LV hLVint hLVsupp).symm
  have hrightTransfer :
      (∫ x, RU x ∂GKEK.gibbs U ε) = ∫ x, RV x ∂GKEK.gibbs V ε := by
    calc
      (∫ x, RU x ∂GKEK.gibbs U ε) = ∫ x in K, RU x ∂GKEK.gibbs U ε :=
        weightedAdjoint_integral_eq_set hKmeas RU hRUint hRUsupp
      _ = ∫ x in K, RU x ∂GKEK.gibbs V ε := by rw [hmeasure]
      _ = ∫ x in K, RV x ∂GKEK.gibbs V ε := by
        apply setIntegral_congr_fun hKmeas
        exact hRUeq
      _ = ∫ x, RV x ∂GKEK.gibbs V ε :=
        (weightedAdjoint_integral_eq_set hKmeas RV hRVint hRVsupp).symm
  have hpairing : (∫ x, LU x ∂GKEK.gibbs U ε) = ∫ x, RU x ∂GKEK.gibbs U ε := by
    calc
      (∫ x, LU x ∂GKEK.gibbs U ε) = ∫ x, LV x ∂GKEK.gibbs V ε := hleftTransfer
      _ = ∫ x, RV x ∂GKEK.gibbs V ε := by
        simpa [LU, LV, RU, RV] using
          (weightedCompactAdjoint V γ ε hγ hε hVLip F a hF ha direction)
      _ = ∫ x, RU x ∂GKEK.gibbs U ε := hrightTransfer.symm
  cases direction <;> exact hpairing

end GKEK.Internal.Cauchy

end
