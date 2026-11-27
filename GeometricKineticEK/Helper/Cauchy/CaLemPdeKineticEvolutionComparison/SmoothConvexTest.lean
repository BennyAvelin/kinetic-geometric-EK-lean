/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SmoothWeightedAdjoint
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ChainRule

/-!
# Smooth convex test inequality for kinetic comparison
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem comparisonSmoothConvexTestPhaseMkSelf {d : ℕ} (x : Phase d) :
    Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem comparisonSmoothConvexTestTimeDerivativeContDiff {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dT φ) := by
  let f : (ℝ × Phase d) → ℝ → ℝ := fun z t => φ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hφ.comp
    fun_prop
  have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : dT φ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem comparisonSmoothConvexTestDifferentialCongr {d : ℕ}
    (f g : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hfg : f =ᶠ[𝓝 z] g) :
    dT f z = dT g z ∧ gradQ f z = gradQ g z ∧
      gradP f z = gradP g z ∧ lapP f z = lapP g z := by
  have ht : (fun t : ℝ => f (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => g (t, z.2)) := by
    have hc : ContinuousAt (fun t : ℝ => (t, z.2)) z.1 := by fun_prop
    have hm : Tendsto (fun t : ℝ => (t, z.2)) (𝓝 z.1) (𝓝 z) := by
      simpa using hc.tendsto
    exact hfg.comp_tendsto hm
  have hq : (fun q : Pos d => f (z.1, Phase.mk q z.2.p)) =ᶠ[𝓝 z.2.q]
      (fun q => g (z.1, Phase.mk q z.2.p)) := by
    have hc : ContinuousAt (fun q : Pos d => (z.1, Phase.mk q z.2.p)) z.2.q := by
      change ContinuousAt (fun q => (z.1, WithLp.toLp 2 (q, z.2.p))) z.2.q
      fun_prop
    have hm : Tendsto (fun q : Pos d => (z.1, Phase.mk q z.2.p))
        (𝓝 z.2.q) (𝓝 z) := by
      simpa [comparisonSmoothConvexTestPhaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  have hp : (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) =ᶠ[𝓝 z.2.p]
      (fun p => g (z.1, Phase.mk z.2.q p)) := by
    have hc : ContinuousAt (fun p : Pos d => (z.1, Phase.mk z.2.q p)) z.2.p := by
      change ContinuousAt (fun p => (z.1, WithLp.toLp 2 (z.2.q, p))) z.2.p
      fun_prop
    have hm : Tendsto (fun p : Pos d => (z.1, Phase.mk z.2.q p))
        (𝓝 z.2.p) (𝓝 z) := by
      simpa [comparisonSmoothConvexTestPhaseMkSelf] using hc.tendsto
    exact hfg.comp_tendsto hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · change deriv (fun t : ℝ => f (t, z.2)) z.1 = _
    exact ht.deriv_eq
  · change gradient (fun q : Pos d => f (z.1, Phase.mk q z.2.p)) z.2.q = _
    exact hq.gradient_eq
  · change gradient (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p = _
    exact hp.gradient_eq
  · change Δ (fun p : Pos d => f (z.1, Phase.mk z.2.q p)) z.2.p = _
    exact (InnerProductSpace.laplacian_congr_nhds hp).eq_of_nhds

private theorem comparisonSmoothConvexTestCutoff {d : ℕ}
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) :
    ∃ χ : ℝ × Phase d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ z ∈ K, χ z = 1) ∧
        (∀ z ∈ K, χ =ᶠ[𝓝 z] fun _ => (1 : ℝ)) := by
  obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : ℝ × Phase d)
  let R : ℝ := max r 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hKclosed : K ⊆ Metric.closedBall (0 : ℝ × Phase d) R := by
    intro z hz
    apply Metric.mem_closedBall.mpr
    exact (Metric.mem_ball.mp (hr hz)).le.trans (le_max_left r 1)
  have hKball : K ⊆ Metric.ball (0 : ℝ × Phase d) R := by
    intro z hz
    apply Metric.mem_ball.mpr
    exact (Metric.mem_ball.mp (hr hz)).trans_le (le_max_left r 1)
  have hinnerOuter : Metric.closedBall (0 : ℝ × Phase d) R ⊆
      Metric.ball (0 : ℝ × Phase d) (R + 1) := by
    intro z hz
    apply Metric.mem_ball.mpr
    have hz' := Metric.mem_closedBall.mp hz
    dsimp [R]
    linarith
  have hopenOuter : IsOpen (Metric.ball (0 : ℝ × Phase d) (R + 1)) :=
    Metric.isOpen_ball
  have hclosedInner : IsClosed (Metric.closedBall (0 : ℝ × Phase d) R) :=
    Metric.isClosed_closedBall
  obtain ⟨χ, hχCD, _, hχsupport, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff
      (n := (⊤ : ℕ∞)) (s := Metric.ball (0 : ℝ × Phase d) (R + 1))
      (t := Metric.closedBall (0 : ℝ × Phase d) R)
      hopenOuter hclosedInner hinnerOuter
  have hχcompact : HasCompactSupport χ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × Phase d) (R + 1))
    rw [hχsupport]
    exact Metric.ball_subset_closedBall
  refine ⟨χ, hχCD, hχcompact, ?_, ?_⟩
  · intro z hz
    exact (hχone z).1 (hKclosed hz)
  · intro z hz
    have hzball : z ∈ Metric.ball (0 : ℝ × Phase d) R := hKball hz
    have hN : Metric.ball (0 : ℝ × Phase d) R ∈ 𝓝 z :=
      Metric.isOpen_ball.mem_nhds hzball
    filter_upwards [hN] with y hy
    exact (hχone y).1 (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hy).le)

private theorem comparisonSmoothConvexTestGibbsDensityContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => ‖(WithLp.ofLp x).2‖)
    fun_prop
  have hham : Continuous (ham U) := by
    unfold ham
    exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
  unfold GKEK.gibbsDensity
  exact Real.continuous_exp.comp (hham.neg.div_const ε)

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution). The proof uses the
kinetic chain rule and weighted adjoint identity. -/
theorem comparisonSmoothConvexTest {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (v s : ℝ × Phase d → ℝ) (hv : ContDiff ℝ ∞ v)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hβ' : ∀ a, 0 ≤ deriv β a)
    (hβ'' : ∀ a, 0 ≤ deriv (deriv β) a)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hs : MemLp s 2 (volume.restrict (tsupport ψ)))
    (hineq : ∀ᵐ z ∂volume.restrict (tsupport ψ),
      dT v z - generator U γ ε v z ≤ s z) :
    GibbsWeightedParabolicTestPairing .forward D U γ ε (fun z => β (v z)) ψ ≤
      ∫ z in D, (s z * deriv β (v z)) * ψ z ∂(volume.prod (gibbs U ε)) := by
  let K : Set (ℝ × Phase d) := tsupport ψ
  let μ : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let ν : Measure (ℝ × Phase d) := volume.prod volume
  let b : ℝ × Phase d → ℝ := fun z => β (v z)
  let fL : ℝ × Phase d → ℝ := fun z =>
    (dT b z - generator U γ ε b z) * ψ z
  let fR : ℝ × Phase d → ℝ := fun z =>
    (s z * deriv β (v z)) * ψ z
  have hK : IsCompact K := hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  letI comparisonSmoothConvexTestLebesgueCompactFinite : IsFiniteMeasure (ν.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact hK.measure_lt_top
  have hb : ContDiff ℝ ∞ b := by
    dsimp [b]
    exact hβ.comp hv
  have hρcont : Continuous (GKEK.gibbsDensity U ε) :=
    comparisonSmoothConvexTestGibbsDensityContinuous U ε hLip
  have hρphase : Measurable (fun x : Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    hρcont.measurable.ennreal_ofReal
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)
  have hρmeas : Measurable ρ := by
    exact hρphase.comp measurable_snd
  have hvolume : (volume : Measure (ℝ × Phase d)) = ν := by
    exact Measure.volume_eq_prod ℝ (Phase d)
  have hGibbsAC : gibbs U ε ≪ (volume : Measure (Phase d)) := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hProductAC : μ ≪ ν := by
    dsimp [μ, ν]
    exact (Measure.AbsolutelyContinuous.rfl).prod hGibbsAC
  have hμDensity : μ = ν.withDensity ρ := by
    simpa [μ, ν, ρ, GKEK.gibbs, GKEK.gibbsDensity] using
      (MeasureTheory.prod_withDensity_right hρphase)
  letI comparisonSmoothConvexTestGibbsLocallyFinite :
      IsLocallyFiniteMeasure (gibbs U ε) := by
    rw [GKEK.gibbs]
    exact IsLocallyFiniteMeasure.withDensity_ofReal hρcont
  letI comparisonSmoothConvexTestGibbsSFinite : SFinite (gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI comparisonSmoothConvexTestProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hβ'cont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  let m : ℝ × Phase d → ℝ := fun z =>
    GKEK.gibbsDensity U ε z.2 * deriv β (v z) * ψ z
  have hmcont : Continuous m := by
    dsimp [m]
    exact (hρcont.comp continuous_snd).mul (hβ'cont.comp hv.continuous) |>.mul
      hψ.1.continuous
  obtain ⟨Bm, hBm⟩ := hK.exists_bound_of_continuousOn hmcont.continuousOn
  let Cm : ℝ := |Bm| + 1
  have hCm : 0 < Cm := by dsimp [Cm]; positivity
  have hmBound : ∀ z ∈ K, ‖m z‖ ≤ Cm := by
    intro z hz
    calc
      ‖m z‖ ≤ Bm := hBm z hz
      _ ≤ |Bm| := le_abs_self Bm
      _ ≤ Cm := by dsimp [Cm]; linarith
  have hmBoundK : ∀ᵐ z ∂(ν.restrict K), ‖m z‖ ≤ Cm :=
    (ae_restrict_iff' hKmeas).2
      (Filter.Eventually.of_forall fun z hz => hmBound z hz)
  have hsBase : Integrable s (ν.restrict K) := by
    change Integrable s ((volume : Measure (ℝ × Phase d)).restrict K)
    exact hs.integrable (by norm_num)
  have hsWeightedBase : Integrable (fun z => s z * m z) (ν.restrict K) :=
    hsBase.mul_bdd hmcont.measurable.aestronglyMeasurable
      hmBoundK
  have hρKfinite : ∀ᵐ z ∂(ν.restrict K), ρ z < ⊤ := by
    filter_upwards with z
    simp [ρ]
  have hρtoReal (z : ℝ × Phase d) : (ρ z).toReal =
      GKEK.gibbsDensity U ε z.2 := by
    have hnonneg : 0 ≤ GKEK.gibbsDensity U ε z.2 := by
      unfold GKEK.gibbsDensity
      exact le_of_lt (Real.exp_pos _)
    simpa [ρ] using ENNReal.toReal_ofReal hnonneg
  have hμDensityK : μ.restrict K = (ν.restrict K).withDensity ρ := by
    rw [hμDensity, MeasureTheory.restrict_withDensity hKmeas]
  have hfRbase : Integrable (fun z => (ρ z).toReal * fR z) (ν.restrict K) := by
    have heq : (fun z => (ρ z).toReal * fR z) = fun z => s z * m z := by
      funext z
      simp [fR, m, hρtoReal]
      ring
    rw [heq]
    exact hsWeightedBase
  have hfRK : Integrable fR (μ.restrict K) := by
    rw [hμDensityK]
    apply (integrable_withDensity_iff_integrable_smul' hρmeas hρKfinite).2
    simpa only [smul_eq_mul] using hfRbase
  have hfRsupp : Function.support fR ⊆ K := by
    intro z hz
    have hψne : ψ z ≠ 0 := by
      intro hzero
      apply hz
      simp [fR, hzero]
    exact subset_tsupport ψ (by simpa [Function.mem_support] using hψne)
  have hfRint : Integrable fR μ :=
    (integrableOn_iff_integrable_of_support_subset hfRsupp).mp hfRK
  -- The adjoint identity is applied after both compactly supported integrands are integrable.
  have hAdj := comparisonSmoothWeightedAdjoint U γ ε hγ hε hLip D hD b hb ψ hψ hψD
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    (locallyLipschitzOn_univ).2 hLip
  have hLipData : LocallyLipschitzOn
      (Phase.q '' Prod.snd '' (Set.univ : Set (ℝ × Phase d))) U :=
    hLipAll.mono (Set.subset_univ _)
  obtain ⟨χ, hχcd, hχcompact, hχone, hχnear⟩ :=
    comparisonSmoothConvexTestCutoff K hK
  let w : ℝ × Phase d → ℝ := fun z => χ z * b z
  have hwcd : ContDiff ℝ ∞ w := by
    dsimp [w]
    exact hχcd.mul hb
  have hwcompact : HasCompactSupport w := by
    dsimp [w]
    exact hχcompact.mul_right
  have hw : IsSmoothCompactTimePhaseTest w := ⟨hwcd, hwcompact⟩
  have hdata := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
    (Set.univ : Set (ℝ × Phase d)) isOpen_univ hLipData .adjoint w hw
      (by intro z hz; exact Set.mem_univ z)
  let G : ℝ × Phase d → ℝ :=
    fun z => -dT w z - gibbsAdjointTestOperator .adjoint U γ ε w z
  rcases hdata with ⟨hGmeas, _, hGsupport, _, Cg, hCg, hGbounds⟩
  change Measurable G at hGmeas
  change tsupport G ⊆ tsupport w at hGsupport
  let W : Set (ℝ × Phase d) := tsupport w
  have hWmeas : MeasurableSet W := hwcompact.measurableSet
  have hGboundsW : ∀ᵐ z ∂(ν.restrict W), ‖G z‖ ≤ Cg := by
    filter_upwards [hGbounds] with z hz
    exact hz.1
  have hGboundsOn : ∀ᵐ z ∂ν, z ∈ W → ‖G z‖ ≤ Cg :=
    (ae_restrict_iff' hWmeas).mp hGboundsW
  have hGzero (z : ℝ × Phase d) (hz : z ∉ W) : G z = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hzG
    exact hz (hGsupport hzG)
  have hGboundsBase : ∀ᵐ z ∂ν, ‖G z‖ ≤ Cg := by
    filter_upwards [hGboundsOn] with z hz
    by_cases hzw : z ∈ W
    · exact hz hzw
    · simpa [hGzero z hzw] using hCg
  have hGboundsμ : ∀ᵐ z ∂μ, ‖G z‖ ≤ Cg :=
    hGboundsBase.filter_mono hProductAC.ae_le
  have hGformula (z : ℝ × Phase d) :
      G z = -dT w z - generator U γ ε w z := by
    simp [G, gibbsAdjointTestOperator]
  -- The compact operator bound now controls the localized generator on the test support.
  have hdtwcd : ContDiff ℝ ∞ (dT w) :=
    comparisonSmoothConvexTestTimeDerivativeContDiff w hwcd
  have hdtwcont : Continuous (dT w) := hdtwcd.continuous
  obtain ⟨Btime, hBtime⟩ := hK.exists_bound_of_continuousOn hdtwcont.continuousOn
  let Ctime : ℝ := |Btime| + 1
  have hCtime : 0 < Ctime := by dsimp [Ctime]; positivity
  have htimeBound : ∀ z ∈ K, ‖dT w z‖ ≤ Ctime := by
    intro z hz
    calc
      ‖dT w z‖ ≤ Btime := hBtime z hz
      _ ≤ |Btime| := le_abs_self Btime
      _ ≤ Ctime := by dsimp [Ctime]; linarith
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψ.1.continuous.continuousOn
  let Cψ : ℝ := |Bψ| + 1
  have hCψ : 0 < Cψ := by dsimp [Cψ]; positivity
  have hψBound : ∀ z ∈ K, ‖ψ z‖ ≤ Cψ := by
    intro z hz
    calc
      ‖ψ z‖ ≤ Bψ := hBψ z hz
      _ ≤ |Bψ| := le_abs_self Bψ
      _ ≤ Cψ := by dsimp [Cψ]; linarith
  let fW : ℝ × Phase d → ℝ := fun z => (2 * dT w z + G z) * ψ z
  have hfWmeas : Measurable fW := by
    apply (measurable_const.mul hdtwcont.measurable |>.add hGmeas).mul
    exact hψ.1.continuous.measurable
  have hfWsupp : Function.support fW ⊆ K := by
    intro z hz
    have hψne : ψ z ≠ 0 := by
      intro hzero
      apply hz
      simp [fW, hzero]
    exact subset_tsupport ψ (by simpa [Function.mem_support] using hψne)
  have hfWboundOn : ∀ᵐ z ∂μ, z ∈ K →
      ‖fW z‖ ≤ (2 * Ctime + Cg) * Cψ := by
    filter_upwards [hGboundsμ] with z hzG
    intro hzK
    have hzdt : ‖dT w z‖ ≤ Ctime := htimeBound z hzK
    have hzψ : ‖ψ z‖ ≤ Cψ := hψBound z hzK
    have hsum : ‖2 * dT w z + G z‖ ≤ 2 * Ctime + Cg := by
      calc
        ‖2 * dT w z + G z‖ ≤ ‖2 * dT w z‖ + ‖G z‖ := norm_add_le _ _
        _ = 2 * ‖dT w z‖ + ‖G z‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * Ctime + Cg := by nlinarith
    calc
      ‖fW z‖ = ‖2 * dT w z + G z‖ * ‖ψ z‖ := norm_mul _ _
      _ ≤ (2 * Ctime + Cg) * Cψ :=
        mul_le_mul hsum hzψ (norm_nonneg _) (by positivity)
  have hfWbound : ∀ᵐ z ∂(μ.restrict K),
      ‖fW z‖ ≤ (2 * Ctime + Cg) * Cψ :=
    (ae_restrict_iff' hKmeas).2 hfWboundOn
  have hfWK : Integrable fW (μ.restrict K) := by
    apply IntegrableOn.of_bound hK.measure_lt_top hfWmeas.aestronglyMeasurable
      ((2 * Ctime + Cg) * Cψ) hfWbound
  have hfWint : Integrable fW μ :=
    (integrableOn_iff_integrable_of_support_subset hfWsupp).mp hfWK
  have hψzero (z : ℝ × Phase d) (hz : z ∉ K) : ψ z = 0 := by
    by_contra hne
    exact hz (subset_tsupport ψ (by simpa [Function.mem_support] using hne))
  have hL_eq_W : fL = fW := by
    funext z
    by_cases hz : z ∈ K
    · have hlocal : w =ᶠ[𝓝 z] b := by
        filter_upwards [hχnear z hz] with y hy
        simp [w, hy]
      have hdifferential := comparisonSmoothConvexTestDifferentialCongr w b z hlocal
      have hgenerator : generator U γ ε w z = generator U γ ε b z := by
        simp only [generator]
        rw [hdifferential.2.1, hdifferential.2.2.1, hdifferential.2.2.2]
      change (dT b z - generator U γ ε b z) * ψ z =
        (2 * dT w z + G z) * ψ z
      rw [hGformula, hdifferential.1, hgenerator]
      ring
    · simp [fL, fW, hψzero z hz]
  have hfLint : Integrable fL μ := by
    rw [hL_eq_W]
    exact hfWint
  -- Transfer the source inequality first to the weighted measure on K.
  have hvolumeIneq : ∀ᵐ z ∂(ν.restrict K),
      dT v z - generator U γ ε v z ≤ s z := by
    simpa only [hvolume] using hineq
  have hineqμK : ∀ᵐ z ∂(μ.restrict K),
      dT v z - generator U γ ε v z ≤ s z :=
    hvolumeIneq.filter_mono (hProductAC.restrict K).ae_le
  have hineqμOn : ∀ᵐ z ∂μ,
      z ∈ K → dT v z - generator U γ ε v z ≤ s z :=
    (ae_restrict_iff' hKmeas).mp hineqμK
  have hpointwise (z : ℝ × Phase d)
      (hbound : dT v z - generator U γ ε v z ≤ s z) : fL z ≤ fR z := by
    have hchain := comparisonChainRule U γ ε hγ hε hLip v hv β hβ z
    change dT b z - generator U γ ε b z =
      deriv β (v z) * (dT v z - generator U γ ε v z) -
        γ * ε * deriv (deriv β) (v z) * ‖gradP v z‖ ^ 2 at hchain
    change (dT b z - generator U γ ε b z) * ψ z ≤
      (s z * deriv β (v z)) * ψ z
    rw [hchain]
    have hdiffusion : 0 ≤
        γ * ε * deriv (deriv β) (v z) * ‖gradP v z‖ ^ 2 := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg hγ.le hε.le) (hβ'' (v z)))
        (sq_nonneg _)
    calc
      (deriv β (v z) * (dT v z - generator U γ ε v z) -
          γ * ε * deriv (deriv β) (v z) * ‖gradP v z‖ ^ 2) * ψ z ≤
          (deriv β (v z) * (dT v z - generator U γ ε v z)) * ψ z := by
            exact mul_le_mul_of_nonneg_right (sub_le_self _ hdiffusion) (hψ0 z)
      _ ≤ (deriv β (v z) * s z) * ψ z := by
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hbound (hβ' (v z))) (hψ0 z)
      _ = (s z * deriv β (v z)) * ψ z := by ring
  have hmono : ∀ᵐ z ∂(μ.restrict D), fL z ≤ fR z := by
    have hrestrict : μ.restrict D ≪ μ :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    have hineqD : ∀ᵐ z ∂(μ.restrict D), z ∈ K →
        dT v z - generator U γ ε v z ≤ s z :=
      hineqμOn.filter_mono hrestrict.ae_le
    filter_upwards [hineqD] with z hz
    by_cases hzK : z ∈ K
    · exact hpointwise z (hz hzK)
    · simp [fL, fR, hψzero z hzK]
  calc
    GibbsWeightedParabolicTestPairing .forward D U γ ε b ψ =
        ∫ z in D, fL z ∂μ := hAdj
    _ ≤ ∫ z in D, fR z ∂μ := by
      exact integral_mono_ae hfLint.integrableOn hfRint.integrableOn hmono

end GKEK.Internal.Cauchy

end
