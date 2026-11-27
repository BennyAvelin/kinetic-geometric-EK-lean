/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkSelectedFiniteTime
public import GeometricKineticEK.Helper.Assembly.EqEkPoissonGlobal
public import GeometricKineticEK.Helper.Assembly.LemEkAveragingSurvivalDecay
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitFixedTimeStrongConvergence
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
public import GeometricKineticEK.Helper.Wells.ItemCauchyPenalty

/-! # Infinite-time capacity averaging identity

Equation (eq:ek-averaging). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

private theorem ekaBallInTiltedEllipsoid {d : ℕ} (q : GKEK.Pos d) (θ r : ℝ) (hr : 0 < r) :
    ∃ ρ > 0, Metric.ball (GKEK.Phase.mk q 0) ρ ⊆ GKEK.tiltedEllipsoid q θ r := by
  let x₀ : GKEK.Phase d := GKEK.Phase.mk q 0
  let F : GKEK.Phase d → ℝ := fun x =>
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
    exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - q) := hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q)) :=
    hp.add (hq'.const_smul θ)
  have hF : Continuous F := by
    dsimp [F]
    exact ((continuous_norm.comp hq').pow 2).add ((continuous_norm.comp hp').pow 2)
  have hx₀ : F x₀ < r ^ 2 := by
    simpa [F, x₀, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p] using sq_pos_of_pos hr
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp (isOpen_lt hF continuous_const) x₀ hx₀
  refine ⟨ρ, hρ, ?_⟩
  intro x hx
  rw [GKEK.tiltedEllipsoid]
  exact (hball hx).le

private theorem ekaIccEqKilledTimeIntegral {d : ℕ} (g : ℝ → GKEK.Phase d → ℝ)
    {T : ℝ} (hT : 0 < T) :
    (fun x => ∫ t in Set.Icc (0 : ℝ) T, g t x) =
      GKEK.Internal.Assembly.killedTimeIntegral g T := by
  funext x
  rw [GKEK.Internal.Assembly.killedTimeIntegral, intervalIntegral.integral_of_le hT.le,
    integral_Icc_eq_integral_Ioc]

private theorem ekaFrontierCompact {d : ℕ} {A : Set (GKEK.Phase d)}
    (hA : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A) : IsCompact (frontier A) := by
  obtain ⟨Ω, hΩ, hAeq⟩ := hA
  have hAcompact : IsCompact A := by
    rw [hAeq]
    exact hΩ.1.isCompact_closure
  have hAclosed : IsClosed A := hAcompact.isClosed
  exact hAcompact.of_isClosed_subset isClosed_frontier <|
    by simpa [hAclosed.closure_eq] using
      (frontier_subset_closure : frontier A ⊆ closure A)

set_option linter.style.haveILetI false in
/-- Equation (eq:ek-averaging): the infinite-time boundary average equals the Gibbs average of the
selected adjoint potential. -/
theorem ekAveraging {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (lam : ℝ)
    (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w k)) :
    ∃ ηA ηB : Measure (GKEK.Phase d),
      GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
      (∀ x ∈ frontier A, GKEK.Raw.hitTime w x < ⊤) ∧
      ∃ T : GKEK.Phase d → ℝ, ContinuousOn T Bᶜ ∧
        (∀ x ∉ B, T x = (GKEK.Raw.hitTime w x).toReal) ∧
        ∫ x in frontier A, T x ∂ηA =
          ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x ∂GKEK.gibbs U ε := by
  classical
  let wLift : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ := fun _ k t x => w k t x
  let wε : ℝ → GKEK.Phase d → ℝ :=
    GKEK.Internal.Assembly.selectedKilledEvolution wLift ε
  let hStar : GKEK.Phase d → ℝ := GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B
  let tn : ℕ → ℝ := fun n => (n : ℝ) + 1
  let uN : ℕ → GKEK.Phase d → ℝ := fun n =>
    GKEK.Internal.Assembly.killedTimeIntegral wε (tn n)
  obtain ⟨ηA, ηB, hSource, hFiniteTime⟩ :=
    GKEK.Internal.Assembly.selectedFiniteTime U qa qb hU γ ε hγ hε lam hlevel A B hA hB wLift
      (by intro k hk; exact hw k hk)
  have hSourceExport := hSource
  rcases hSource with ⟨hηAfin, hηBfin, hηAsupp, hηBsupp, hStarZero, hAdjointPair, hSourceUnique⟩
  haveI instEkAveragingEtaAFinite : IsFiniteMeasure ηA := hηAfin
  haveI instEkAveragingEtaBFinite : IsFiniteMeasure ηB := hηBfin
  have hd : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := by omega
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr hd
  obtain ⟨θA, rA, hθA, hrA, hAeq⟩ := hA.1
  obtain ⟨θB, rB, hθB, hrB, hBeq⟩ := hB.1
  have hAclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure A := by
    rw [hAeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qa θA rA hθA hrA
  have hBclosure : GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure B := by
    rw [hBeq]
    exact GKEK.Internal.Capacity.tiltedEllipsoidDomainClosure hd1 qb θB rB hθB hrB
  obtain ⟨hAclosed, hAB, _⟩ :=
    (GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB).2.2.2 A hA
  have hFrontCompact : IsCompact (frontier A) := ekaFrontierCompact hAclosure
  have hFrontExt : frontier A ⊆ Bᶜ := by
    intro x hx hxB
    exact (Set.disjoint_left.mp hAB) (hAclosed.frontier_subset hx) hxB
  have hAball : ∃ ρ > 0, Metric.ball (GKEK.Phase.mk qa 0) ρ ⊆ A := by
    obtain ⟨ρ, hρ, hρball⟩ := ekaBallInTiltedEllipsoid qa θA rA hrA
    exact ⟨ρ, hρ, by simpa [hAeq] using hρball⟩
  have hBball : ∃ ρ > 0, Metric.ball (GKEK.Phase.mk qb 0) ρ ⊆ B := by
    obtain ⟨ρ, hρ, hρball⟩ := ekaBallInTiltedEllipsoid qb θB rB hrB
    exact ⟨ρ, hρ, by simpa [hBeq] using hρball⟩
  have hqaMin : IsLocalMin U qa := by
    have hmem : qa ∈ ({qa, qb} : Set (GKEK.Pos d)) := by simp
    rw [← hU.minima] at hmem
    exact hmem
  have hqbMin : IsLocalMin U qb := by
    have hmem : qb ∈ ({qa, qb} : Set (GKEK.Pos d)) := by simp
    rw [← hU.minima] at hmem
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (GKEK.Pos d)) := by
      rw [← hU.minima]
      exact hq
    simpa using hmem
  obtain ⟨c, hc, C, hC⟩ := hU.coercive
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U :=
    ⟨c, max C 0, hc, le_max_right _ _, fun q => by
      calc
        c * ‖q‖ ^ 2 - max C 0 ≤ c * ‖q‖ ^ 2 - C := by linarith [le_max_left C 0]
        _ ≤ U q := hC q⟩
  obtain ⟨rAball, hrAball, hAballIn⟩ := hAball
  obtain ⟨rBball, hrBball, hBballIn⟩ := hBball
  have hCauchy := GKEK.Internal.Wells.cauchy_penalty_selected_equilibria
    hd U hU.lip hU.nonneg hConf qa qb hqaMin hqbMin hU.ne hminima γ ε lam
    rAball rBball hγ hε hrAball hrBball ⟨A, hAclosure⟩ ⟨B, hBclosure⟩ hAB
    hAballIn hBballIn hA.2 hB.2
  have hStarRange : ∀ x, 0 ≤ hStar x ∧ hStar x ≤ 1 := by
    simpa [hStar] using hCauchy.2.1
  have hStarMeas : Measurable hStar := by
    let kseq : ℕ → {k : ℝ // 0 < k} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    have hkseq : Tendsto kseq atTop atTop := by
      apply tendsto_atTop.2
      intro k
      obtain ⟨N, hN⟩ := exists_nat_gt k.1
      filter_upwards [eventually_ge_atTop N] with n hn
      apply Subtype.coe_le_coe.mpr
      have hN' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      change k.1 ≤ (n : ℝ) + 1
      linarith
    exact measurable_of_tendsto_metrizable
      (fun n => (hCauchy.1 (kseq n)).1.measurable)
      (tendsto_pi_nhds.mpr fun x => (hCauchy.2.2.2.1 x).comp hkseq)
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    have hmass := GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
      hd1 U ε hε hU.lip hU.nonneg hConf
    exact ⟨by simpa [GKEK.gibbsTotalMass] using hmass.1⟩
  haveI instEkAveragingGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := hGibbsFinite
  obtain ⟨hOccMono, hOccFinite, hOccCont, hOccConv⟩ :=
    GKEK.Internal.Assembly.infiniteTimeContinuity U qa qb hU γ ε hγ hε lam hlevel B hB wLift
      (by intro k hk; exact hw k hk)
  obtain ⟨hRawOcc, hTnonneg, hTcont, _, hTweak⟩ :=
    GKEK.Internal.Assembly.poissonGlobal U qa qb hU γ ε hγ hε lam hlevel B hB wLift
      (by intro k hk; exact hw k hk)
  let T : GKEK.Phase d → ℝ := fun x => (GKEK.Raw.hitTime w x).toReal
  have hOccRealEq : ∀ x ∉ B,
      (GKEK.Internal.Assembly.infiniteTimeOccupation wε x).toReal = T x := by
    intro x hx
    have hEq := (hRawOcc x hx).2
    simpa [T, wLift] using congrArg ENNReal.toReal hEq
  have hRawFiniteFront : ∀ x ∈ frontier A, GKEK.Raw.hitTime w x < ⊤ := by
    intro x hx
    simpa [wLift] using (hRawOcc x (hFrontExt hx)).1
  have hIccEq (n : ℕ) :
      (fun x => ∫ t in Set.Icc (0 : ℝ) (tn n), wε t x) = uN n :=
    ekaIccEqKilledTimeIntegral wε (by dsimp [tn]; positivity)
  have hFiniteAt (n : ℕ) := hFiniteTime (tn n) (by dsimp [tn]; positivity)
  have hUCont : ∀ n, ContinuousOn (uN n) Bᶜ := by
    intro n
    have h := (hFiniteAt n).1
    exact h.congr fun x hx => by
      change uN n x = ∫ t in Set.Icc (0 : ℝ) (tn n), wε t x
      exact (congrFun (hIccEq n) x).symm
  have hUNonneg : ∀ n x, x ∉ B → 0 ≤ uN n x := by
    intro n x hx
    have h := ((hFiniteAt n).2.1 x hx).1
    rw [← congrFun (hIccEq n) x]
    exact h
  have hUUpper : ∀ n x, x ∉ B → uN n x ≤ T x := by
    intro n x hx
    have hpos : 0 ≤ uN n x := hUNonneg n x hx
    have hle : ENNReal.ofReal (uN n x) ≤
        GKEK.Internal.Assembly.infiniteTimeOccupation wε x := by
      apply le_iSup_of_le (⟨tn n, by dsimp [tn]; positivity⟩)
      change ENNReal.ofReal (GKEK.Internal.Assembly.killedTimeIntegral wε (tn n) x) ≤ _
      exact le_rfl
    calc
      uN n x = (ENNReal.ofReal (uN n x)).toReal := (ENNReal.toReal_ofReal hpos).symm
      _ ≤ (GKEK.Internal.Assembly.infiniteTimeOccupation wε x).toReal :=
        ENNReal.toReal_mono (ne_of_lt (hOccFinite x hx)) hle
      _ = T x := hOccRealEq x hx
  have hFrontMeas : MeasurableSet (frontier A) := isClosed_frontier.measurableSet
  have hTInt : IntegrableOn T (frontier A) ηA :=
    (hTcont.mono hFrontExt).integrableOn_compact hFrontCompact
  have hUInt : ∀ n, IntegrableOn (uN n) (frontier A) ηA := by
    intro n
    exact (hUCont n).mono hFrontExt |>.integrableOn_compact hFrontCompact
  have hLeftLimit : Tendsto
      (fun n => ∫ x in frontier A, uN n x ∂ηA) atTop
      (𝓝 (∫ x in frontier A, T x ∂ηA)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := T) ?_ ?_ hTInt ?_
    · exact Eventually.of_forall fun n => (hUInt n).aestronglyMeasurable
    · filter_upwards with n
      filter_upwards [ae_restrict_mem hFrontMeas] with x hx
      have hxExt := hFrontExt hx
      have hu := hUNonneg n x hxExt
      have huT := hUUpper n x hxExt
      rw [Real.norm_eq_abs, abs_of_nonneg hu]
      exact huT
    · refine (ae_restrict_iff' hFrontMeas).2 ?_
      filter_upwards [] with x
      intro hx
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨T₀, hT₀⟩ := hOccConv (frontier A) hFrontCompact hFrontExt δ hδ
      refine ⟨⌈T₀⌉₊, fun n hn => ?_⟩
      have hT₀n : T₀ ≤ tn n := by
        have hceil : T₀ ≤ (⌈T₀⌉₊ : ℝ) := Nat.le_ceil _
        have hnat : (⌈T₀⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        dsimp [tn]
        linarith
      have hconv := hT₀ (tn n) hT₀n x hx
      have hreal := hOccRealEq x (hFrontExt hx)
      have hIccVal :
          (∫ t in Set.Icc (0 : ℝ) (tn n), wε t x) =
            GKEK.Internal.Assembly.killedTimeIntegral wε (tn n) x := by
        simpa [uN] using congrFun (hIccEq n) x
      simpa [Real.dist_eq, hIccVal, hreal, uN, wε] using hconv
  have hSliceAEStrong : ∀ n,
      AEStronglyMeasurable (fun x => wε (tn n) x) (GKEK.gibbs U ε) := by
    intro n
    obtain ⟨v, hv, hvae, _, _⟩ :=
      GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence U qa qb hU γ ε hγ hε
        lam hlevel B hB wLift (by intro k hk; exact hw k hk) (tn n)
        (by dsimp [tn]; positivity)
    exact hv.aestronglyMeasurable.congr <| by
      filter_upwards [hvae] with x hx
      simpa [wε, GKEK.Internal.Assembly.selectedKilledEvolution] using hx
  have hRightMeas : ∀ n,
      AEStronglyMeasurable (fun x => hStar x * (1 - wε (tn n) x)) (GKEK.gibbs U ε) := by
    intro n
    exact (hStarMeas.aestronglyMeasurable.mul
      (aestronglyMeasurable_const.sub (hSliceAEStrong n)))
  have hRightBound : ∀ n, ∀ᵐ x ∂GKEK.gibbs U ε,
      ‖hStar x * (1 - wε (tn n) x)‖ ≤ 1 := by
    intro n
    obtain ⟨v, _, hvae, _, hrange⟩ :=
      GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence U qa qb hU γ ε hγ hε
        lam hlevel B hB wLift (by intro k hk; exact hw k hk) (tn n)
        (by dsimp [tn]; positivity)
    filter_upwards [hvae, hrange] with x hEq hR
    have hprod0 : 0 ≤ hStar x * (1 - v x) :=
      mul_nonneg (hStarRange x).1 (by linarith [hR.1])
    have hprod1 : hStar x * (1 - v x) ≤ 1 := by
      nlinarith [hStarRange x, hR.1, hR.2]
    rw [Real.norm_eq_abs, abs_of_nonneg]
    · simpa [hEq] using hprod1
    · simpa [hEq] using hprod0
  have hRightPoint : ∀ᵐ x ∂GKEK.gibbs U ε,
      Tendsto (fun n => hStar x * (1 - wε (tn n) x)) atTop (𝓝 (hStar x)) := by
    filter_upwards [hStarZero] with x hzero
    by_cases hxB : x ∈ B
    · have hstar0 : hStar x = 0 := by simpa [hStar] using hzero hxB
      simp [hstar0]
    · have hdec := GKEK.Internal.Assembly.survivalDecay U qa qb hU γ ε hγ hε
        lam hlevel B hB wLift (by intro k hk; exact hw k hk) x hxB
      have hseq := hdec.comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have hfactor : Tendsto (fun n => 1 - wε (tn n) x) atTop (𝓝 1) := by
        simpa [wε, tn, GKEK.Internal.Assembly.selectedKilledEvolution] using
          tendsto_const_nhds.sub hseq
      simpa using hfactor.const_mul (hStar x)
  have hOneInt : Integrable (fun _ : GKEK.Phase d => (1 : ℝ)) (GKEK.gibbs U ε) :=
    integrable_const 1
  have hRightLimit : Tendsto
      (fun n => ∫ x, hStar x * (1 - wε (tn n) x) ∂GKEK.gibbs U ε)
      atTop (𝓝 (∫ x, hStar x ∂GKEK.gibbs U ε)) := by
    simpa using tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ : GKEK.Phase d => (1 : ℝ))
      (Eventually.of_forall hRightMeas) (Eventually.of_forall hRightBound) hOneInt hRightPoint
  have hEqSeq : ∀ n,
      (∫ x in frontier A, uN n x ∂ηA) =
        ∫ x, hStar x * (1 - wε (tn n) x) ∂GKEK.gibbs U ε := by
    intro n
    have h := (hFiniteAt n).2.2
    change ∫ x in frontier A, (∫ t in Set.Icc (0 : ℝ) (tn n), wε t x) ∂ηA = _ at h
    rw [hIccEq n] at h
    simpa [hStar, wε, GKEK.Internal.Assembly.selectedKilledEvolution] using h
  have hAverage := tendsto_nhds_unique hLeftLimit (hRightLimit.congr fun n => (hEqSeq n).symm)
  refine ⟨ηA, ηB, hSourceExport, ?_, T, ?_, ?_, hAverage⟩
  · exact hRawFiniteFront
  · simpa [T, wLift] using hTcont
  · intro x hx
    rfl

end GKEK.Internal.Assembly

end
