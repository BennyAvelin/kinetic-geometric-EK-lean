/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryDerivativesCongr
public import GeometricKineticEK.Helper.Cauchy.LcEqIbp.StationaryGibbsOperatorCompactBounds
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence of stationary weighted operator pairings
-/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal Laplacian

namespace GKEK.Internal.Cauchy

private theorem iteratedFDerivEval_tendsto {d k : ℕ}
    (fSeq : ℕ → GKEK.Phase d → ℝ) (f : GKEK.Phase d → ℝ)
    (K : Set (GKEK.Phase d)) (x : GKEK.Phase d)
    (hlim : TendstoUniformlyOn (fun n => iteratedFDeriv ℝ k (fSeq n))
      (iteratedFDeriv ℝ k f) atTop K) (hx : x ∈ K) (v : Fin k → GKEK.Phase d) :
    Tendsto (fun n => iteratedFDeriv ℝ k (fSeq n) x v) atTop
      (𝓝 (iteratedFDeriv ℝ k f x v)) := by
  have hpoint := hlim.tendsto_at hx
  have hEval : Continuous
      (fun A : ContinuousMultilinearMap ℝ (fun _ : Fin k => GKEK.Phase d) ℝ => A v) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => GKEK.Phase d) ℝ v).continuous
  have hEvalTendsto :=
    (hEval.continuousAt.tendsto).comp hpoint
  exact hEvalTendsto

private theorem iteratedFDeriv_norm_eventually_le {α E : Type*}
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
    _ ≤ ‖f x‖ + 1 := by linarith [hsub]

private theorem normBoundOnCompact {α β : Type*} [TopologicalSpace α]
    [SeminormedAddGroup β] {K : Set α} (hK : IsCompact K) (g : α → β)
    (hg : ContinuousOn g K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖g x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  exact (hC x hx).trans (le_max_left C 0)

private theorem stationaryGeneratorSeq_tendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (x : GKEK.Phase d)
    (fSeq : ℕ → GKEK.Phase d → ℝ) (hSeq : ∀ n, ContDiff ℝ 2 (fSeq n))
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 2 f)
    (K : Set (GKEK.Phase d))
    (hlim : ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ k (fSeq n)) (iteratedFDeriv ℝ k f) atTop K)
    (hx : x ∈ K) :
    Tendsto (fun n => GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)) atTop
      (𝓝 (GKEK.generator U γ ε (fun z => f z.2) (0, x))) := by
  have hderiv (v : GKEK.Phase d) :
      Tendsto (fun n => fderiv ℝ (fSeq n) x v) atTop (𝓝 (fderiv ℝ f x v)) := by
    have h := iteratedFDerivEval_tendsto fSeq f K x (hlim 1 (by norm_num)) hx
      (fun _ : Fin 1 => v)
    simpa only [iteratedFDeriv_one_apply] using h
  have hlap : Tendsto
      (fun n => GKEK.lapP (fun z => fSeq n z.2) (0, x)) atTop
      (𝓝 (GKEK.lapP (fun z => f z.2) (0, x))) := by
    have heval (i : Fin d) : Tendsto
        (fun n => iteratedFDeriv ℝ 2 (fSeq n) x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) atTop
        (𝓝 (iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)])) := by
      exact iteratedFDerivEval_tendsto fSeq f K x (hlim 2 (by norm_num)) hx
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
          GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]
    have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin d)) (by
      intro i hi
      exact heval i)
    have hsum' : Tendsto
        (fun n => ∑ i : Fin d, iteratedFDeriv ℝ 2 (fSeq n) x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)]) atTop
        (𝓝 (∑ i : Fin d, iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)])) := by
      simpa using hsum
    have hsumSeq (n : ℕ) :=
      GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv (fSeq n) (hSeq n) x
    have hsumLimit :=
      GKEK.Internal.Cauchy.lapP_eq_sum_iteratedFDeriv f hf x
    rw [show (fun n => GKEK.lapP (fun z => fSeq n z.2) (0, x)) =
      fun n => ∑ i : Fin d, iteratedFDeriv ℝ 2 (fSeq n) x
        ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] from by
        funext n
        exact hsumSeq n,
      show GKEK.lapP (fun z => f z.2) (0, x) =
        ∑ i : Fin d, iteratedFDeriv ℝ 2 f x
          ![GKEK.Phase.mk 0 (EuclideanSpace.single i 1),
            GKEK.Phase.mk 0 (EuclideanSpace.single i 1)] from hsumLimit]
    exact hsum'
  have hC1 (n : ℕ) : ContDiff ℝ 1 (fSeq n) := (hSeq n).of_le (by norm_num)
  have hC1f : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have htransport (g : GKEK.Phase d → ℝ) (hg : ContDiff ℝ 1 g) :
      inner ℝ x.p (GKEK.gradQ (fun z => g z.2) (0, x)) =
        fderiv ℝ g x (GKEK.Phase.mk x.p 0) := by
    have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g hg x x.p 0
    simpa using h.symm
  have hforce (g : GKEK.Phase d → ℝ) (hg : ContDiff ℝ 1 g) :
      inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => g z.2) (0, x)) =
        fderiv ℝ g x (GKEK.Phase.mk 0 (gradient U x.q + γ • x.p)) := by
    have h := GKEK.Internal.Cauchy.phase_fderiv_eq_inner_gradQ_add_inner_gradP
      g hg x 0 (gradient U x.q + γ • x.p)
    simpa using h.symm
  have h1 := hderiv (GKEK.Phase.mk x.p 0)
  have h2 := hderiv (GKEK.Phase.mk 0 (gradient U x.q + γ • x.p))
  have hsum := h1.sub h2
  have hdiff (n : ℕ) :
      GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x) =
        fderiv ℝ (fSeq n) x (GKEK.Phase.mk x.p 0) -
          fderiv ℝ (fSeq n) x (GKEK.Phase.mk 0 (gradient U x.q + γ • x.p)) +
          γ * ε * GKEK.lapP (fun z => fSeq n z.2) (0, x) := by
    simp only [GKEK.generator, htransport (fSeq n) (hC1 n),
      hforce (fSeq n) (hC1 n)]
  have hdiffLimit :
      GKEK.generator U γ ε (fun z => f z.2) (0, x) =
        fderiv ℝ f x (GKEK.Phase.mk x.p 0) -
          fderiv ℝ f x (GKEK.Phase.mk 0 (gradient U x.q + γ • x.p)) +
          γ * ε * GKEK.lapP (fun z => f z.2) (0, x) := by
    simp only [GKEK.generator, htransport f hC1f, hforce f hC1f]
  have hcoeffLap : Tendsto
      (fun n => (γ * ε) * GKEK.lapP (fun z => fSeq n z.2) (0, x)) atTop
      (𝓝 ((γ * ε) * GKEK.lapP (fun z => f z.2) (0, x))) :=
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε))).mul hlap
  have hsum' := hsum.add hcoeffLap
  simpa only [hdiff, hdiffLimit] using hsum'

private theorem stationaryAdjointZero_off_tsupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (χ : GKEK.Phase d → ℝ)
    (hχ : ContDiff ℝ 2 χ) {x : GKEK.Phase d} (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hx' : x ∉ closure (Function.support χ) := by simpa [tsupport] using hx
  have hEq : χ =ᶠ[𝓝 x] (fun _ : GKEK.Phase d => 0) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx'] with y hy
    have hy' : y ∉ Function.support χ := by
      intro hySupport
      exact hy (subset_closure hySupport)
    simpa only [Function.mem_support, not_not] using hy'
  have hderiv := GKEK.Internal.Cauchy.lionsStationaryDerivatives_congr
    χ (fun _ => 0) x hχ.contDiffAt hEq
  unfold GKEK.adjOp
  rw [hderiv.1, hderiv.2.1, hderiv.2.2]
  simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

/-- Weighted pairing convergence for stationary operators (a step in the proof of the localized
weighted integration by parts). -/
theorem lionsStationaryWeightedPairings_tendsto {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (f χ : GKEK.Phase d → ℝ)
    (hf : ContDiff ℝ 2 f) (hχ : GKEK.IsPhaseC2Test χ)
    (fSeq : ℕ → GKEK.Phase d → ℝ) (hSeq : ∀ n, ContDiff ℝ 2 (fSeq n))
    (hlim : ∀ k : ℕ, k ≤ 2 → TendstoUniformlyOn
      (fun n => iteratedFDeriv ℝ k (fSeq n)) (iteratedFDeriv ℝ k f) atTop (tsupport χ)) :
    Tendsto (fun n => ∫ x, χ x * GKEK.generator U γ ε
      (fun z => fSeq n z.2) (0, x) ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χ x * GKEK.generator U γ ε
        (fun z => f z.2) (0, x) ∂GKEK.gibbs U ε)) ∧
    Tendsto (fun n => ∫ x, fSeq n x * GKEK.adjOp U γ ε
      (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, f x * GKEK.adjOp U γ ε
        (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε)) := by
  classical
  let K : Set (GKEK.Phase d) := tsupport χ
  let μ := GKEK.gibbs U ε
  obtain ⟨hμK, C, hC, hOp⟩ :=
    GKEK.Internal.Cauchy.lionsStationaryGibbsOperator_compactBounds
      U γ ε hγ hε hLip K hχ.2
  have hχsupport : Function.support χ ⊆ K := by
    intro x hx
    exact subset_closure hx
  have hχcont : Continuous χ := hχ.1.continuous
  have hzeroχ {x : GKEK.Phase d} (hx : x ∉ K) : χ x = 0 := by
    have hx' : x ∉ closure (Function.support χ) := by simpa [K, tsupport] using hx
    have hxSupport : x ∉ Function.support χ := fun h => hx' (subset_closure h)
    simpa only [Function.mem_support, not_not] using hxSupport
  have hAdjointSupport : Function.support
      (fun x => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hz := stationaryAdjointZero_off_tsupport U γ ε χ hχ.1 hxK
    exact (Function.mem_support.mp hx) hz
  have hOpF (n : ℕ) := hOp .adjoint (fSeq n) (hSeq n)
  have hOpF0 := hOp .adjoint f hf
  have hOpChi := hOp .forward χ hχ.1
  have hGenInt (n : ℕ) : Integrable
      (fun x => χ x * GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)) μ := by
    have h := hOpF n
    have h' := h.2.2 χ hχcont (Or.inl hχsupport)
    simpa [GKEK.gibbsAdjointTestOperator] using h'
  have hGenIntLimit : Integrable
      (fun x => χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x)) μ := by
    have h' := hOpF0.2.2 χ hχcont (Or.inl hχsupport)
    simpa [GKEK.gibbsAdjointTestOperator] using h'
  have hAdjInt (n : ℕ) : Integrable
      (fun x => fSeq n x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) μ := by
    have h' := hOpChi.2.2 (fSeq n) (hSeq n).continuous
      (Or.inr hAdjointSupport)
    simpa [GKEK.gibbsAdjointTestOperator] using h'
  have hAdjIntLimit : Integrable
      (fun x => f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) μ := by
    have h' := hOpChi.2.2 f hf.continuous (Or.inr hAdjointSupport)
    simpa [GKEK.gibbsAdjointTestOperator] using h'
  have hMχData := normBoundOnCompact hχ.2 χ hχcont.continuousOn
  obtain ⟨Mχ0, hMχ0, hMχ⟩ := hMχData
  let Mχ := Mχ0
  have hMχBound (x : GKEK.Phase d) (hx : x ∈ K) : ‖χ x‖ ≤ Mχ := hMχ x hx
  have hC1f : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hM1Data := normBoundOnCompact hχ.2 (iteratedFDeriv ℝ 1 f)
    (hC1f.continuous_iteratedFDeriv (by norm_num)).continuousOn
  obtain ⟨M10, hM10, hM1⟩ := hM1Data
  let M1 := M10
  have hM2Data := normBoundOnCompact hχ.2 (iteratedFDeriv ℝ 2 f)
    (hf.continuous_iteratedFDeriv (by norm_num)).continuousOn
  obtain ⟨M20, hM20, hM2⟩ := hM2Data
  let M2 := M20
  have hlim1 := hlim 1 (by norm_num)
  have hlim2 := hlim 2 (by norm_num)
  have hderivEventual := iteratedFDeriv_norm_eventually_le hlim1
  have hhessianEventual := iteratedFDeriv_norm_eventually_le hlim2
  have hderivBound : ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖fderiv ℝ (fSeq n) x‖ ≤ M1 + 1 := by
    filter_upwards [hderivEventual] with n hn x hx
    calc
      ‖fderiv ℝ (fSeq n) x‖ = ‖iteratedFDeriv ℝ 1 (fSeq n) x‖ := by
        rw [norm_iteratedFDeriv_one]
      _ ≤ ‖iteratedFDeriv ℝ 1 f x‖ + 1 := hn x hx
      _ ≤ M1 + 1 := add_le_add (hM1 x hx) le_rfl
  have hhessianBound : ∀ᶠ n in atTop, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ 2 (fSeq n) x‖ ≤ M2 + 1 := by
    filter_upwards [hhessianEventual] with n hn x hx
    calc
      ‖iteratedFDeriv ℝ 2 (fSeq n) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ + 1 := hn x hx
      _ ≤ M2 + 1 := add_le_add (hM2 x hx) le_rfl
  let Bgen := Mχ * (C * ((M1 + 1) + (M2 + 1)))
  have hBgen : 0 ≤ Bgen := by dsimp [Bgen]; positivity
  let boundGen : GKEK.Phase d → ℝ := K.indicator (fun _ => Bgen)
  have hboundGenInt : Integrable boundGen μ := by
    rw [show boundGen = K.indicator (fun _ => Bgen) from rfl,
      integrable_indicator_iff hχ.2.measurableSet]
    exact integrableOn_const (ne_of_lt hμK)
  let Fgen : ℕ → GKEK.Phase d → ℝ := fun n x =>
    χ x * GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)
  let fgen : GKEK.Phase d → ℝ := fun x =>
    χ x * GKEK.generator U γ ε (fun z => f z.2) (0, x)
  have hGenMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Fgen n) μ := by
    filter_upwards with n
    exact (hGenInt n).aestronglyMeasurable
  have hGenBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖Fgen n x‖ ≤ boundGen x := by
    filter_upwards [hderivBound, hhessianBound] with n hn1 hn2
    filter_upwards with x
    by_cases hx : x ∈ K
    · have hLf := (hOpF n).2.1 x hx
      have hmul : ‖χ x * GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)‖ ≤
          Mχ * (C * ((M1 + 1) + (M2 + 1))) := by
        have hsum : ‖fderiv ℝ (fSeq n) x‖ + ‖iteratedFDeriv ℝ 2 (fSeq n) x‖ ≤
            (M1 + 1) + (M2 + 1) := add_le_add (hn1 x hx) (hn2 x hx)
        have hLf' : ‖GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)‖ ≤
            C * (‖fderiv ℝ (fSeq n) x‖ + ‖iteratedFDeriv ℝ 2 (fSeq n) x‖) := by
          simpa [GKEK.gibbsAdjointTestOperator] using hLf
        calc
          ‖χ x * GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)‖ =
              ‖χ x‖ * ‖GKEK.generator U γ ε (fun z => fSeq n z.2) (0, x)‖ := norm_mul _ _
          _ ≤ Mχ * (C * (‖fderiv ℝ (fSeq n) x‖ +
              ‖iteratedFDeriv ℝ 2 (fSeq n) x‖)) :=
            mul_le_mul (hMχBound x hx) hLf' (norm_nonneg _) (by positivity)
          _ ≤ Mχ * (C * ((M1 + 1) + (M2 + 1))) := by
            gcongr
      simpa [Fgen, boundGen, hx, Bgen] using hmul
    · have hχx := hzeroχ hx
      simp [Fgen, boundGen, hx, hχx]
  have hGenPointwise : ∀ᵐ x ∂μ, Tendsto (fun n => Fgen n x) atTop (𝓝 (fgen x)) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · have hg := stationaryGeneratorSeq_tendsto U γ ε x fSeq hSeq f hf K hlim hx
      simpa [Fgen, fgen] using (tendsto_const_nhds.mul hg)
    · have hχx := hzeroχ hx
      simp [Fgen, fgen, hχx]
  have hGenTendsto := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    boundGen hGenMeas hGenBound hboundGenInt hGenPointwise
  have hMχDerivData := normBoundOnCompact hχ.2 (fderiv ℝ χ)
    (hχ.1.continuous_fderiv (by norm_num)).continuousOn
  obtain ⟨MχD0, hMχD0, hMχD⟩ := hMχDerivData
  let MχD := MχD0
  have hMχHData := normBoundOnCompact hχ.2 (iteratedFDeriv ℝ 2 χ)
    (hχ.1.continuous_iteratedFDeriv (by norm_num)).continuousOn
  obtain ⟨MχH0, hMχH0, hMχH⟩ := hMχHData
  let MχH := MχH0
  have hMfData := normBoundOnCompact hχ.2 f hf.continuous.continuousOn
  obtain ⟨Mf0, hMf0, hMf⟩ := hMfData
  let Mf := Mf0
  have hvalueEventual := iteratedFDeriv_norm_eventually_le (hlim 0 (by norm_num))
  have hvalueBound : ∀ᶠ n in atTop, ∀ x ∈ K, ‖fSeq n x‖ ≤ Mf + 1 := by
    filter_upwards [hvalueEventual] with n hn x hx
    calc
      ‖fSeq n x‖ = ‖iteratedFDeriv ℝ 0 (fSeq n) x‖ := by
        rw [norm_iteratedFDeriv_zero]
      _ ≤ ‖iteratedFDeriv ℝ 0 f x‖ + 1 := hn x hx
      _ ≤ Mf + 1 := by
        rw [norm_iteratedFDeriv_zero]
        exact add_le_add (hMf x hx) le_rfl
  let Badj := (Mf + 1) * (C * (MχD + MχH))
  have hBadj : 0 ≤ Badj := by dsimp [Badj]; positivity
  let boundAdj : GKEK.Phase d → ℝ := K.indicator (fun _ => Badj)
  have hboundAdjInt : Integrable boundAdj μ := by
    rw [show boundAdj = K.indicator (fun _ => Badj) from rfl,
      integrable_indicator_iff hχ.2.measurableSet]
    exact integrableOn_const (ne_of_lt hμK)
  let Fadj : ℕ → GKEK.Phase d → ℝ := fun n x =>
    fSeq n x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  let fadj : GKEK.Phase d → ℝ := fun x =>
    f x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  have hAdjMeas : ∀ᶠ n in atTop, AEStronglyMeasurable (Fadj n) μ := by
    filter_upwards with n
    exact (hAdjInt n).aestronglyMeasurable
  have hAdjBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖Fadj n x‖ ≤ boundAdj x := by
    filter_upwards [hvalueBound] with n hn
    filter_upwards with x
    by_cases hx : x ∈ K
    · have hLf := hOpChi.2.1 x hx
      have hLf' : ‖GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)‖ ≤
          C * (‖fderiv ℝ χ x‖ + ‖iteratedFDeriv ℝ 2 χ x‖) := by
        simpa [GKEK.gibbsAdjointTestOperator] using hLf
      have hχsum : ‖fderiv ℝ χ x‖ + ‖iteratedFDeriv ℝ 2 χ x‖ ≤ MχD + MχH :=
        add_le_add (hMχD x hx) (hMχH x hx)
      have hmul : ‖fSeq n x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)‖ ≤ Badj := by
        calc
          ‖fSeq n x * GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)‖ =
              ‖fSeq n x‖ * ‖GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)‖ := norm_mul _ _
          _ ≤ (Mf + 1) * (C * (‖fderiv ℝ χ x‖ + ‖iteratedFDeriv ℝ 2 χ x‖)) :=
            mul_le_mul (hn x hx) hLf' (norm_nonneg _) (by positivity)
          _ ≤ Badj := by
            dsimp [Badj]
            gcongr
      simpa [Fadj, boundAdj, hx] using hmul
    · have hz := stationaryAdjointZero_off_tsupport U γ ε χ hχ.1 hx
      simp [Fadj, boundAdj, hx, hz]
  have hvalueTendsto (x : GKEK.Phase d) (hx : x ∈ K) :
      Tendsto (fun n => fSeq n x) atTop (𝓝 (f x)) := by
    have h := iteratedFDerivEval_tendsto fSeq f K x (hlim 0 (by norm_num)) hx
      (fun i => Fin.elim0 i)
    simpa only [iteratedFDeriv_zero_apply] using h
  have hAdjPointwise : ∀ᵐ x ∂μ, Tendsto (fun n => Fadj n x) atTop (𝓝 (fadj x)) := by
    apply Filter.Eventually.of_forall
    intro x
    by_cases hx : x ∈ K
    · have hv := hvalueTendsto x hx
      simpa [Fadj, fadj] using hv.mul (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)) atTop
          (𝓝 (GKEK.adjOp U γ ε (fun z => χ z.2) (0, x))))
    · have hz := stationaryAdjointZero_off_tsupport U γ ε χ hχ.1 hx
      simp [Fadj, fadj, hz]
  have hAdjTendsto := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    boundAdj hAdjMeas hAdjBound hboundAdjInt hAdjPointwise
  exact ⟨by simpa [Fgen, fgen, μ] using hGenTendsto,
    by simpa [Fadj, fadj, μ] using hAdjTendsto⟩

end GKEK.Internal.Cauchy

end
