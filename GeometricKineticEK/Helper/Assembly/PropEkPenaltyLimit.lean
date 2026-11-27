/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkKilledTimeOrder
public import GeometricKineticEK.Helper.Assembly.EqEkSelectedFiniteTime
public import GeometricKineticEK.Helper.Assembly.EqEkSelectedTruncatedPoisson
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitIdentifyInnerLimit
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitTimeIntegralConvergence
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # The fixed-time penalty limit proposition -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Assembly

private instance instAssemblyPropEkPenaltyLimitPositiveRateAtTopNeBot :
    (atTop : Filter {k : ℝ // 0 < k}).NeBot := by
  have : Nonempty {k : ℝ // 0 < k} := ⟨⟨1, one_pos⟩⟩
  infer_instance

private instance instAssemblyPropEkPenaltyLimitPositiveRateAtTopCountablyGenerated :
    (atTop : Filter {k : ℝ // 0 < k}).IsCountablyGenerated := by
  have h : (atTop : Filter (Set.Ioi (0 : ℝ))) =
      Filter.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ) atTop := atTop_Ioi_eq 0
  have h' : (Filter.comap ((↑) : Set.Ioi (0 : ℝ) → ℝ)
      (atTop : Filter ℝ)).IsCountablyGenerated := inferInstance
  rw [← h] at h'
  exact h'

private theorem penaltyLimitProposition_volumeAbsolutelyContinuousGibbs {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (ε : ℝ) : (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
  have hUcont : Continuous U := hU.lip.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hUcont.comp hq).add ((continuous_norm.comp
      (continuous_snd.comp
        (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d)))).pow 2 |>.div_const 2)
  have hρ : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  rw [GKEK.gibbs]
  apply withDensity_absolutelyContinuous'
  · exact (ENNReal.continuous_ofReal.comp hρ).measurable.aemeasurable
  · filter_upwards with x
    exact ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)

private theorem penaltyLimitProposition_eLpNormTendstoOfIntegralSq
    {ι α : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    (f : ι → α → ℝ) (hmem : ∀ i, MemLp (f i) (2 : ℝ≥0∞) μ)
    (hsq : Tendsto (fun i => ∫ x, (f i x) ^ 2 ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) (2 : ℝ≥0∞) μ) l (𝓝 0) := by
  have hformula (i : ι) : eLpNorm (f i) (2 : ℝ≥0∞) μ =
      ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) := by
    rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp) (hmem i)]
    congr 1
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    have hnorm : ∀ x, ‖f i x‖ ^ (2 : ℝ) = (f i x) ^ 2 := by
      intro x
      simp [Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm, Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hsqrt : Tendsto (fun i => Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  have hofReal : Tendsto
      (fun i => ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ))) l (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsqrt)
  have hfun : (fun i => eLpNorm (f i) (2 : ℝ≥0∞) μ) =
      fun i => ENNReal.ofReal (Real.sqrt (∫ x, (f i x) ^ 2 ∂μ)) := funext hformula
  rw [hfun]
  exact hofReal

private theorem penaltyLimitProposition_weakMomentumGradientOn_ae_congr {d : ℕ}
    (D : Set (GKEK.Phase d)) (u u' : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (hu : u =ᵐ[volume.restrict D] u')
    (hweak : GKEK.HasWeakMomentumGradientOn D u G) :
    GKEK.HasWeakMomentumGradientOn D u' G := by
  refine ⟨hweak.1, hweak.2.1, ?_, hweak.2.2.2.1, ?_⟩
  · intro K hK hKD
    have huK : u =ᵐ[volume.restrict K] u' := by
      simpa [Measure.restrict_restrict_of_subset hKD] using hu.restrict (s := K)
    exact (memLp_congr_ae huK).1 (hweak.2.2.1 K hK hKD)
  · intro φ hφ hφD i
    calc
      (∫ x in D, u' x * GKEK.phaseMomentumPartial φ i x ∂volume) =
          ∫ x in D, u x * GKEK.phaseMomentumPartial φ i x ∂volume := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        simp [hx]
      _ = -∫ x in D, G x i * φ x ∂volume := hweak.2.2.2.2 φ hφ hφD i

private theorem penaltyLimitProposition_weakNegativeGeneratorEquation_ae_congr {d : ℕ}
    (direction : GKEK.KineticOperatorDirection) (D : Set (GKEK.Phase d))
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (u u' h h' : GKEK.Phase d → ℝ)
    (hu : u =ᵐ[volume.restrict D] u') (hh : h =ᵐ[volume.restrict D] h')
    (heq : GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε u h) :
    GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε u' h' := by
  refine ⟨heq.1, LocallyIntegrableOn.congr hu heq.2.1,
    LocallyIntegrableOn.congr hh heq.2.2.1, ?_⟩
  intro φ hφ hφD
  calc
    (∫ x in D, u' x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume) =
        ∫ x in D, u x * (-GKEK.phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume := by
      apply integral_congr_ae
      filter_upwards [hu] with x hx
      simp [hx]
    _ = ∫ x in D, h x * φ x ∂volume := heq.2.2.2 φ hφ hφD
    _ = ∫ x in D, h' x * φ x ∂volume := by
      apply integral_congr_ae
      filter_upwards [hh] with x hx
      simp [hx]

private theorem penaltyLimitProposition_killedTimeIntegralIcc
    {d : ℕ} (g : ℝ → GKEK.Phase d → ℝ) {T : ℝ} (hT : 0 < T) :
    (fun x => ∫ t in Set.Icc (0 : ℝ) T, g t x) =
      GKEK.Internal.Assembly.killedTimeIntegral g T := by
  funext x
  rw [GKEK.Internal.Assembly.killedTimeIntegral, intervalIntegral.integral_of_le hT.le,
    integral_Icc_eq_integral_Ioc]

/-- Proposition (prop:ek-penalty-limit): assemble the fixed-time killed limit, its exterior
representative and time order, the finite-time occupation equation, and the selected finite-time
boundary identity. -/
theorem penaltyLimitProposition {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∃ wε : ℝ → GKEK.Phase d → ℝ,
      Measurable (Function.uncurry wε) ∧
      (∀ t > 0, MemLp (wε t) 2 (GKEK.gibbs U ε) ∧
        ∀ᵐ x ∂GKEK.gibbs U ε,
          wε t x = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) ∧
      (∀ t > 0, Filter.Tendsto
        (fun k : {k : ℝ // 0 < k} =>
          ∫ x, (w ε k.1 t x - wε t x) ^ 2 ∂GKEK.gibbs U ε)
        atTop (nhds 0)) ∧
      (∀ t > 0, ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → wε t x = 0) ∧
      ContinuousOn (Function.uncurry wε) (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) ∧
      (∀ K, IsCompact K → K ⊆ Set.Ioi (0 : ℝ) ×ˢ Bᶜ → ∀ δ, 0 < δ →
        ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
          ∀ z ∈ K, |w ε k.1 z.1 z.2 - wε z.1 z.2| < δ) ∧
      (∀ t s, 0 < t → 0 < s → ∀ x ∉ B,
        0 ≤ wε (t + s) x ∧ wε (t + s) x ≤ wε t x ∧ wε t x ≤ 1) ∧
      ∃ ηA ηB : Measure (GKEK.Phase d),
        GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
          (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) ηA ηB ∧
        ∀ T, 0 < T →
          let uT := GKEK.Internal.Assembly.killedTimeIntegral (fun t x => wε t x) T
          (∀ x, 0 ≤ uT x ∧ uT x ≤ T) ∧ ContinuousOn uT Bᶜ ∧
          (∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → uT x = 0) ∧
          (∀ x ∉ B, uT x =
            (⨅ k : {k : ℝ // 0 < k}, ENNReal.ofReal
              (∫ t in (0 : ℝ)..T, w ε k.1 t x)).toReal) ∧
          MemLp uT 2 (GKEK.gibbs U ε) ∧
          (∀ δ, 0 < δ → ∀ K, IsCompact K → K ⊆ Bᶜ →
            ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
              ∀ x ∈ K,
                |GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - uT x| < δ) ∧
          Filter.Tendsto
            (fun k : {k : ℝ // 0 < k} =>
              ∫ x, (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - uT x) ^ 2
                ∂GKEK.gibbs U ε)
            atTop (nhds 0) ∧
          (∃ G, GKEK.HasWeakMomentumGradientOn Set.univ uT G ∧
            MemLp G 2 (GKEK.gibbs U ε)) ∧
          GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε uT
            (fun x => 1 - wε T x) ∧
          ∫ x in frontier A, uT x ∂ηA =
            ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
              (1 - wε T x) ∂GKEK.gibbs U ε := by
  classical
  have hterms := GKEK.Internal.Assembly.terminalDisjointness U qa qb hU lam hlevel B hB
  have hBclosed : IsClosed B := hterms.2.1
  have hBopen : IsOpen Bᶜ := hBclosed.isOpen_compl
  have hDopen : IsOpen (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) := isOpen_Ioi.prod hBopen
  have hDmeas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) := hDopen.measurableSet
  have hdim : 1 ≤ d := by
    by_contra h
    have hd : d = 0 := by omega
    subst d
    exact hU.ne (Subsingleton.elim _ _)
  have hconf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hU.coercive with ⟨c, hc, C, hC⟩
    refine ⟨c, max C 0, hc, le_max_right _ _, ?_⟩
    intro q
    have hC' : C ≤ max C 0 := le_max_left _ _
    linarith [hC q]
  haveI instAssemblyPropEkPenaltyLimitGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    GKEK.Internal.Cauchy.pdeKineticEvolutionComparisonGibbsFinite U ε hε hU.lip hconf
  have hVolumeGibbs := penaltyLimitProposition_volumeAbsolutelyContinuousGibbs U qa qb hU ε
  haveI instAssemblyPropEkPenaltyLimitGibbsOpenPos :
      Measure.IsOpenPosMeasure (GKEK.gibbs U ε) := hVolumeGibbs.isOpenPosMeasure
  have htermA := hterms.2.2.2 A hA
  have hAclosed : IsClosed A := htermA.1
  have hAB : Disjoint A B := htermA.2.1
  have hFrontExterior : frontier A ⊆ Bᶜ := by
    intro x hx hxB
    have hxA : x ∈ A := by
      simpa [hAclosed.closure_eq] using (frontier_subset_closure hx)
    exact (Set.disjoint_left.mp hAB) hxA hxB
  obtain ⟨wLim, hLimCont, hLimUniform⟩ :=
    GKEK.Internal.Assembly.penaltyLimitLocallyUniformKilled
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  obtain ⟨wOrd, hOrdCont, hOrdPoint, hOrdAE, hOrdBounds, hOrdTime⟩ :=
    GKEK.Internal.Assembly.killedTimeOrder
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  obtain ⟨_, hZeroAE, hZeroIntegralAE⟩ :=
    GKEK.Internal.Assembly.penaltyLimitZeroOnTarget
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw
  have hLimEqOrd : ∀ t, 0 < t → ∀ x ∉ B, wLim t x = wOrd t x := by
    intro t ht
    obtain ⟨v, hvMem, hvSelected, hvSq, _⟩ :=
      GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
        U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht
    have hLimSlice : ContinuousOn (fun x => wLim t x) Bᶜ := by
      have hmap : MapsTo (fun x : GKEK.Phase d => (t, x)) Bᶜ
          (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) := fun _ hx => ⟨ht, hx⟩
      have h := hLimCont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
      change ContinuousOn (fun x => wLim t x) Bᶜ at h
      exact h
    have hOrdSlice : ContinuousOn (fun x => wOrd t x) Bᶜ := by
      have hmap : MapsTo (fun x : GKEK.Phase d => (t, x)) Bᶜ
          (Set.Ioi (0 : ℝ) ×ˢ Bᶜ) := fun _ hx => ⟨ht, hx⟩
      have h := hOrdCont.comp (continuous_const.prodMk continuous_id).continuousOn hmap
      change ContinuousOn (fun x => wOrd t x) Bᶜ at h
      exact h
    by_contra hne
    push Not at hne
    rcases hne with ⟨x, hx, hne⟩
    have hDiffCont : ContinuousOn (fun y => |wLim t y - wOrd t y|) Bᶜ :=
      (hLimSlice.sub hOrdSlice).abs
    have hDiffPos : 0 < |wLim t x - wOrd t x| :=
      abs_pos.mpr (sub_ne_zero.mpr hne)
    let δ : ℝ := |wLim t x - wOrd t x| / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hAt : 2 * δ < |wLim t x - wOrd t x| := by
      dsimp [δ]
      nlinarith
    obtain ⟨r₁, hr₁, hnear⟩ := Metric.mem_nhds_iff.mp
      ((hDiffCont.continuousAt (hBopen.mem_nhds hx)).eventually (Ioi_mem_nhds hAt))
    obtain ⟨r₂, hr₂, hExteriorBall⟩ := Metric.isOpen_iff.mp hBopen x hx
    let r : ℝ := min r₁ r₂ / 2
    have hr : 0 < r := by dsimp [r]; positivity
    let K : Set (GKEK.Phase d) := Metric.closedBall x r
    have hKcompact : IsCompact K := isCompact_closedBall x r
    have hr₁K : r < r₁ := by
      dsimp [r]
      have := min_le_left r₁ r₂
      linarith
    have hr₂K : r < r₂ := by
      dsimp [r]
      have := min_le_right r₁ r₂
      linarith
    have hKsub : K ⊆ Bᶜ := by
      intro y hy
      apply hExteriorBall
      apply Metric.mem_ball.mpr
      have hy' : dist y x ≤ r := by simpa [K, Metric.mem_closedBall] using hy
      exact lt_of_le_of_lt hy' hr₂K
    have hKdiff : ∀ y ∈ K, 2 * δ < |wLim t y - wOrd t y| := by
      intro y hy
      apply hnear
      apply Metric.mem_ball.mpr
      have hy' : dist y x ≤ r := by simpa [K, Metric.mem_closedBall] using hy
      exact lt_of_le_of_lt hy' hr₁K
    let Ksp : Set (ℝ × GKEK.Phase d) := (fun y => (t, y)) '' K
    have hKspCompact : IsCompact Ksp := hKcompact.image
      (continuous_const.prodMk continuous_id)
    have hKspSubset : Ksp ⊆ Set.Ioi (0 : ℝ) ×ˢ Bᶜ := by
      rintro z ⟨y, hy, rfl⟩
      exact ⟨ht, hKsub hy⟩
    have hUniform : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
        ∀ z ∈ Ksp, |w ε k.1 z.1 z.2 - wLim z.1 z.2| < δ :=
      hLimUniform Ksp hKspCompact hKspSubset δ hδ
    have hKball : Metric.ball x r ⊆ K := Metric.ball_subset_closedBall
    have hKpos : 0 < GKEK.gibbs U ε K := by
      have hballPos : 0 < GKEK.gibbs U ε (Metric.ball x r) :=
        Metric.isOpen_ball.measure_pos (GKEK.gibbs U ε)
          ⟨x, Metric.mem_ball_self hr⟩
      exact lt_of_lt_of_le hballPos (measure_mono hKball)
    have hKtoReal : 0 < (GKEK.gibbs U ε K).toReal :=
      ENNReal.toReal_pos hKpos.ne' (measure_ne_top _ _)
    have hLowerPos : 0 < δ ^ 2 * (GKEK.gibbs U ε K).toReal :=
      mul_pos (sq_pos_of_pos hδ) hKtoReal
    have hSmall : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
        ∫ y, (w ε k.1 t y - v y) ^ 2 ∂GKEK.gibbs U ε <
          δ ^ 2 * (GKEK.gibbs U ε K).toReal := by
      have h := (Metric.tendsto_nhds.mp hvSq)
        (δ ^ 2 * (GKEK.gibbs U ε K).toReal) hLowerPos
      filter_upwards [h] with k hk
      have hnonneg : 0 ≤ ∫ y, (w ε k.1 t y - v y) ^ 2 ∂GKEK.gibbs U ε :=
        integral_nonneg (fun y => sq_nonneg _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg] at hk
      exact hk
    obtain ⟨k, ⟨hkUniform, hkSmall⟩⟩ := (hUniform.and hSmall).exists
    have hDiffMem (k : {k : ℝ // 0 < k}) :
        MemLp (fun y => w ε k.1 t y - v y) 2 (GKEK.gibbs U ε) := by
      obtain ⟨C, hC⟩ := (hw k.1 k.2).bdd
      have hmeas : Measurable (fun y : GKEK.Phase d => w ε k.1 t y) :=
        (hw k.1 k.2).meas.comp (measurable_const.prodMk measurable_id)
      have hmem : MemLp (fun y : GKEK.Phase d => w ε k.1 t y) 2 (GKEK.gibbs U ε) := by
        apply MemLp.of_bound hmeas.aestronglyMeasurable C
        filter_upwards with y
        exact hC t (le_of_lt ht) y
      exact hmem.sub hvMem
    have hLowerAE :
        (fun y => K.indicator (fun _ : GKEK.Phase d => δ ^ 2) y) ≤ᵐ[GKEK.gibbs U ε]
          (fun y => (w ε k.1 t y - v y) ^ 2) := by
      filter_upwards [hvSelected] with y hyv
      by_cases hyK : y ∈ K
      · have hnear' : |wLim t y - w ε k.1 t y| < δ := by
          simpa [abs_sub_comm] using hkUniform (t, y) ⟨y, hyK, rfl⟩
        have htriangle := abs_sub_le (wLim t y) (w ε k.1 t y) (wOrd t y)
        have hdiff : δ < |w ε k.1 t y - wOrd t y| := by
          have hbig := hKdiff y hyK
          have habs : 0 ≤ |w ε k.1 t y - wOrd t y| := abs_nonneg _
          nlinarith
        have hsq : δ ^ 2 ≤ (w ε k.1 t y - wOrd t y) ^ 2 := by
          nlinarith [sq_nonneg (|w ε k.1 t y - wOrd t y| - δ),
            abs_nonneg (w ε k.1 t y - wOrd t y),
            sq_abs (w ε k.1 t y - wOrd t y)]
        have hOrdSel := hOrdPoint t ht y (hKsub hyK)
        simpa [Set.indicator_of_mem hyK, hyv, hOrdSel] using hsq
      · simp only [Set.indicator_of_notMem hyK]
        positivity
    have hIndicatorIntegrable :
        Integrable (K.indicator (fun _ : GKEK.Phase d => δ ^ 2)) (GKEK.gibbs U ε) := by
      exact (integrable_const (δ ^ 2)).indicator hKcompact.measurableSet
    have hIntegralLower : δ ^ 2 * (GKEK.gibbs U ε K).toReal ≤
        ∫ y, (w ε k.1 t y - v y) ^ 2 ∂GKEK.gibbs U ε := by
      have hmono := integral_mono_ae hIndicatorIntegrable (hDiffMem k).integrable_sq hLowerAE
      have hformula :
          ∫ y, K.indicator (fun _ : GKEK.Phase d => δ ^ 2) y ∂GKEK.gibbs U ε =
            δ ^ 2 * (GKEK.gibbs U ε K).toReal := by
        rw [integral_indicator hKcompact.measurableSet]
        simp only [integral_const, smul_eq_mul, Measure.real_def]
        rw [Measure.restrict_apply_univ]
        ring
      rw [← hformula]
      exact hmono
    exact (not_lt_of_ge hIntegralLower) hkSmall
  let D : Set (ℝ × GKEK.Phase d) := Set.Ioi (0 : ℝ) ×ˢ Bᶜ
  let F : (ℝ × GKEK.Phase d) → ℝ := D.piecewise (Function.uncurry wLim) (fun _ => 0)
  let wε : ℝ → GKEK.Phase d → ℝ := Function.curry F
  have hMeas : Measurable (Function.uncurry wε) := by
    have hF : Measurable F := hLimCont.measurable_piecewise continuousOn_const hDmeas
    simpa [wε, F, Function.uncurry] using hF
  have hCont : ContinuousOn (Function.uncurry wε) D := by
    refine hLimCont.congr ?_
    intro z hz
    simp [Function.uncurry, wε, F, D, hz]
  have hCandExterior (t : ℝ) (ht : 0 < t) (x : GKEK.Phase d) (hx : x ∉ B) :
      wε t x = wLim t x := by
    simp [wε, F, D, ht, hx]
  have hCandZero (t : ℝ) (x : GKEK.Phase d) (hx : x ∈ B) : wε t x = 0 := by
    simp [wε, F, D, hx]
  have hCandSelected (t : ℝ) (ht : 0 < t) (x : GKEK.Phase d) (hx : x ∉ B) :
      wε t x = GKEK.Internal.Assembly.selectedKilledEvolution w ε t x := by
    rw [hCandExterior t ht x hx, hLimEqOrd t ht x hx]
    exact hOrdPoint t ht x hx
  have hSelectedAE (t : ℝ) (ht : 0 < t) :
      (fun x => wε t x) =ᵐ[GKEK.gibbs U ε]
        (fun x => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) := by
    filter_upwards [hZeroAE t ht] with x hx
    by_cases hxB : x ∈ B
    · rw [hCandZero t x hxB]
      exact (hx hxB).symm
    · exact hCandSelected t ht x hxB
  refine ⟨wε, hMeas, ?_, ?_, ?_, hCont, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨v, hvMem, hvSelected, hvSq, _⟩ :=
      GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
        U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht
    have hCandV : (fun x => wε t x) =ᵐ[GKEK.gibbs U ε] v :=
      (hSelectedAE t ht).trans (by
        filter_upwards [hvSelected] with x hx
        exact hx.symm)
    refine ⟨(memLp_congr_ae hCandV).2 hvMem, hSelectedAE t ht⟩
  · intro t ht
    obtain ⟨v, hvMem, hvSelected, hvSq, _⟩ :=
      GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
        U qa qb hU γ ε hγ hε lam hlevel B hB w hw t ht
    have hCandV : (fun x => wε t x) =ᵐ[GKEK.gibbs U ε] v :=
      (hSelectedAE t ht).trans (by
        filter_upwards [hvSelected] with x hx
        exact hx.symm)
    have hSqEq : (fun k : {k : ℝ // 0 < k} =>
        ∫ x, (w ε k.1 t x - wε t x) ^ 2 ∂GKEK.gibbs U ε) =
        (fun k => ∫ x, (w ε k.1 t x - v x) ^ 2 ∂GKEK.gibbs U ε) := by
      funext k
      apply integral_congr_ae
      filter_upwards [hCandV] with x hx
      simp [hx]
    rw [hSqEq]
    exact hvSq
  · intro t ht
    filter_upwards [] with x hxB
    exact hCandZero t x hxB
  · intro K hK hKD δ hδ
    filter_upwards [hLimUniform K hK hKD δ hδ] with k hk
    intro z hz
    have hzD := hKD hz
    rw [hCandExterior z.1 hzD.1 z.2 hzD.2]
    exact hk z hz
  · intro t s ht hs x hx
    have hBounds₁ := hOrdBounds (t + s) (by linarith) x hx
    have hBounds₂ := hOrdBounds t ht x hx
    have hTime := hOrdTime s t hs ht x hx
    refine ⟨?_, ?_, ?_⟩
    · rw [hCandExterior (t + s) (by linarith) x hx, hLimEqOrd (t + s) (by linarith) x hx]
      exact hBounds₁.1
    · rw [hCandExterior (t + s) (by linarith) x hx, hLimEqOrd (t + s) (by linarith) x hx,
        hCandExterior t ht x hx, hLimEqOrd t ht x hx]
      exact hTime
    · rw [hCandExterior t ht x hx, hLimEqOrd t ht x hx]
      exact hBounds₂.2
  · obtain ⟨ηA, ηB, hSource, hFiniteAll⟩ :=
      GKEK.Internal.Assembly.selectedFiniteTime
        U qa qb hU γ ε hγ hε lam hlevel A B hA hB w hw
    refine ⟨ηA, ηB, hSource, ?_⟩
    intro T hT
    obtain ⟨hTimeCont, hTimeBounds, hBoundary⟩ := hFiniteAll T hT
    obtain ⟨hMemCanon, hBoundsCanon, hContCanon, hLocCanon, hL2Canon⟩ :=
      GKEK.Internal.Assembly.penaltyLimitTimeIntegralConvergence
        U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
    obtain ⟨G, hGradientCanon, hGradientMem, _, _, hPoissonCanon⟩ :=
      GKEK.Internal.Assembly.selectedTruncatedPoisson
        U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
    have hInner := GKEK.Internal.Assembly.penaltyLimitIdentifyInnerLimit
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
    let uT := GKEK.Internal.Assembly.killedTimeIntegral (fun t x => wε t x) T
    let uCanon := GKEK.Internal.Assembly.killedTimeIntegral
      (fun t x => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) T
    have huExterior (x : GKEK.Phase d) (hx : x ∉ B) : uT x = uCanon x := by
      change GKEK.Internal.Assembly.killedTimeIntegral (fun t x => wε t x) T x =
        GKEK.Internal.Assembly.killedTimeIntegral
          (fun t x => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) T x
      rw [GKEK.Internal.Assembly.killedTimeIntegral,
        GKEK.Internal.Assembly.killedTimeIntegral,
        intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hCandSelected t ht.1 x hx
    have huTarget (x : GKEK.Phase d) (hx : x ∈ B) : uT x = 0 := by
      change GKEK.Internal.Assembly.killedTimeIntegral (fun t x => wε t x) T x = 0
      simp [GKEK.Internal.Assembly.killedTimeIntegral, hCandZero, hx]
    have hUeqGibbs : uT =ᵐ[GKEK.gibbs U ε] uCanon := by
      filter_upwards [hZeroIntegralAE T hT] with x hx
      by_cases hxB : x ∈ B
      · rw [huTarget x hxB]
        exact (hx hxB).symm
      · exact huExterior x hxB
    have hUeqVol : uT =ᵐ[volume] uCanon := hVolumeGibbs.ae_eq hUeqGibbs
    have hBounds : ∀ x, 0 ≤ uT x ∧ uT x ≤ T := by
      intro x
      by_cases hxB : x ∈ B
      · rw [huTarget x hxB]
        exact ⟨le_rfl, hT.le⟩
      · rw [huExterior x hxB]
        exact hBoundsCanon x
    have hContU : ContinuousOn uT Bᶜ := by
      refine hContCanon.congr ?_
      intro x hx
      exact huExterior x hx
    have hZeroU : ∀ᵐ x ∂GKEK.gibbs U ε, x ∈ B → uT x = 0 := by
      filter_upwards [] with x hx
      exact huTarget x hx
    have hInnerU : ∀ x ∉ B,
        uT x = (⨅ k : {k : ℝ // 0 < k},
          ENNReal.ofReal (∫ t in (0 : ℝ)..T, w ε k.1 t x)).toReal := by
      intro x hx
      rw [huExterior x hx]
      exact hInner x hx
    have hMemU : MemLp uT 2 (GKEK.gibbs U ε) :=
      (memLp_congr_ae hUeqGibbs).2 hMemCanon
    have hLocU : ∀ δ, 0 < δ → ∀ K, IsCompact K → K ⊆ Bᶜ →
        ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
          ∀ x ∈ K,
            |GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - uT x| < δ := by
      intro δ hδ K hK hKB
      filter_upwards [hLocCanon δ hδ K hK hKB] with k hk
      intro x hx
      rw [huExterior x (hKB hx)]
      exact hk x hx
    have hL2U : Tendsto
        (fun k : {k : ℝ // 0 < k} =>
          ∫ x, (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - uT x) ^ 2
            ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
      have hSqEq : (fun k : {k : ℝ // 0 < k} =>
          ∫ x, (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - uT x) ^ 2
            ∂GKEK.gibbs U ε) =
          (fun k =>
            ∫ x, (GKEK.Internal.Assembly.killedTimeIntegral (w ε k.1) T x - uCanon x) ^ 2
              ∂GKEK.gibbs U ε) := by
        funext k
        apply integral_congr_ae
        filter_upwards [hUeqGibbs] with x hx
        simp [hx]
      rw [hSqEq]
      exact hL2Canon
    have hGradU : GKEK.HasWeakMomentumGradientOn Set.univ uT G := by
      apply penaltyLimitProposition_weakMomentumGradientOn_ae_congr
        Set.univ uCanon uT G (by simpa using hUeqVol.symm) hGradientCanon
    have hPoissonU : GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε uT
        (fun x => 1 - wε T x) := by
      have huRest : uCanon =ᵐ[volume.restrict Bᶜ] uT := by
        filter_upwards [ae_restrict_mem hBclosed.isOpen_compl.measurableSet] with x hx
        exact (huExterior x hx).symm
      have hhRest :
          (fun x => 1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε T x) =ᵐ[
            volume.restrict Bᶜ] (fun x => 1 - wε T x) := by
        filter_upwards [ae_restrict_mem hBclosed.isOpen_compl.measurableSet] with x hx
        rw [hCandSelected T hT x hx]
      exact penaltyLimitProposition_weakNegativeGeneratorEquation_ae_congr
        .forward Bᶜ U γ ε uCanon uT
        (fun x => 1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε T x)
        (fun x => 1 - wε T x) huRest hhRest hPoissonCanon
    have hIccToKill := penaltyLimitProposition_killedTimeIntegralIcc
      (fun t x => GKEK.Internal.Assembly.selectedKilledEvolution w ε t x) hT
    have hIccToKill' :
        (fun x => ∫ t in Set.Icc (0 : ℝ) T,
          (⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x)) = uCanon := by
      simpa [uCanon, GKEK.Internal.Assembly.selectedKilledEvolution] using hIccToKill
    have hBoundaryCanon :
        ∫ x in frontier A, uCanon x ∂ηA =
          ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
            (1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε T x)
            ∂GKEK.gibbs U ε := by
      rw [hIccToKill'] at hBoundary
      simpa [GKEK.Internal.Assembly.selectedKilledEvolution] using hBoundary
    have hBoundaryU :
        ∫ x in frontier A, uT x ∂ηA =
          ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
            (1 - wε T x) ∂GKEK.gibbs U ε := by
      calc
        _ = ∫ x in frontier A, uCanon x ∂ηA := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_frontier] with x hx
          exact huExterior x (hFrontExterior hx)
        _ = ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
            (1 - GKEK.Internal.Assembly.selectedKilledEvolution w ε T x)
            ∂GKEK.gibbs U ε := hBoundaryCanon
        _ = ∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B x *
            (1 - wε T x) ∂GKEK.gibbs U ε := by
          apply integral_congr_ae
          filter_upwards [hSelectedAE T hT] with x hx
          rw [hx]
    exact ⟨hBounds, hContU, hZeroU, hInnerU, hMemU, hLocU, hL2U,
      ⟨G, hGradU, hGradientMem⟩, hPoissonU, hBoundaryU⟩

end GKEK.Internal.Assembly

end
