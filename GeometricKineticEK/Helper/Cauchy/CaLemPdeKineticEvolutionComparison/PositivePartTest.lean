/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartRegularizer
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds

/-!
# Positive-part test for the kinetic comparison argument
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem comparisonPositivePartRegularizerBounds
    (a : {a : ℝ // 0 < a}) (r : ℝ) :
    0 ≤ positivePartRegularizer Real.smoothTransition a r ∧
      positivePartRegularizer Real.smoothTransition a r ≤ max r 0 ^ 2 / 2 := by
  let β : ℝ → ℝ := positivePartRegularizer Real.smoothTransition a
  have hprops := positivePartRegularizerProperties Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
    (fun x hx => Real.smoothTransition.one_of_one_le hx) a
  have hβ0 : β 0 = 0 := hprops.2.2.1
  have hβC2 : ContDiff ℝ 2 β := by
    simpa [β] using hprops.1
  have hβFTC : (∫ s in (0 : ℝ)..r, deriv β s) = β r - β 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      have hdiff : DifferentiableAt ℝ β s :=
        (hβC2.differentiable (by norm_num)).differentiableAt
      exact hdiff.hasDerivAt
    · exact hβC2.continuous_deriv (by norm_num) |>.intervalIntegrable _ _
  have hβFTC' : (∫ s in (0 : ℝ)..r, deriv β s) = β r := by
    simpa [hβ0] using hβFTC
  by_cases hr : 0 ≤ r
  · have hderivNonneg : ∀ s ∈ Set.Ioc (0 : ℝ) r, 0 ≤ deriv β s := by
      intro s hs
      exact (hprops.2.2.2.2.1 s).1
    have hderivLe : ∀ s ∈ Set.Icc (0 : ℝ) r, deriv β s ≤ s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      simpa [max_eq_left hs0] using (hprops.2.2.2.2.1 s).2
    have hderivNonnegIcc : ∀ s ∈ Set.Icc (0 : ℝ) r, 0 ≤ deriv β s := by
      intro s hs
      exact (hprops.2.2.2.2.1 s).1
    have hβnonneg := intervalIntegral.integral_nonneg (μ := volume) hr hderivNonnegIcc
    have hβupper := intervalIntegral.integral_mono_on (μ := volume) hr
      (hβC2.continuous_deriv (by norm_num) |>.intervalIntegrable _ _)
      (continuous_id.intervalIntegrable _ _) hderivLe
    constructor
    · change 0 ≤ β r
      rw [← hβFTC']
      exact hβnonneg
    · change β r ≤ max r 0 ^ 2 / 2
      calc
        β r ≤ ∫ s in (0 : ℝ)..r, s := by
          rw [← hβFTC']
          exact hβupper
        _ = max r 0 ^ 2 / 2 := by simp [max_eq_left hr]
  · have hr' : r ≤ 0 := le_of_not_ge hr
    have hβzero : β r = 0 := by
      change (∫ s in (0 : ℝ)..r,
        (r - s) * Real.smoothTransition (s / a.1)) = 0
      apply intervalIntegral.integral_zero_ae
      filter_upwards [] with s hs
      have hs0 : s ≤ 0 := by
        rcases mem_uIoc.mp hs with ⟨_, hsr⟩ | ⟨_, hs0⟩
        · exact hsr.trans hr'
        · exact hs0
      have hratio : s / a.1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs0 a.2.le
      simp [Real.smoothTransition.zero_of_nonpos hratio]
    constructor
    · change 0 ≤ β r
      rw [hβzero]
    · change β r ≤ max r 0 ^ 2 / 2
      rw [hβzero, max_eq_right hr']
      norm_num

private theorem comparisonPositivePartRegularizerTendsto
    (r : ℝ) :
    Tendsto
      (fun n : ℕ => positivePartRegularizer Real.smoothTransition
        ⟨1 / ((n : ℝ) + 1), by positivity⟩ r)
      atTop (𝓝 (max r 0 ^ 2 / 2)) := by
  have hprops := positivePartRegularizerProperties Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
    (fun x hx => Real.smoothTransition.one_of_one_le hx)
    ⟨1, by norm_num⟩
  apply Metric.tendsto_atTop.2
  intro η hη
  obtain ⟨a₀, ha₀, happrox⟩ := hprops.2.2.2.2.2.2.1 r η hη
  have hseq : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hseq.eventually (Iio_mem_nhds ha₀))
  refine ⟨N, fun n hn => ?_⟩
  have hnpos : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hclose := happrox ⟨1 / ((n : ℝ) + 1), hnpos⟩ (hN n hn)
  simpa [dist_eq_norm, Real.norm_eq_abs] using hclose

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution); the regularized
weighted inequalities pass to the squared positive-part test. -/
theorem comparisonPositivePartTest {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (w g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hw : EssentiallyBoundedOn volume D w)
    (_hg : EssentiallyBoundedOn volume D g)
    (_hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hg0 : ∀ᵐ z ∂(volume.prod (gibbs U ε)).restrict D, g z ≤ 0)
    (hκ0 : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (hβineq : ∀ a : {a : ℝ // 0 < a},
      let β := positivePartRegularizer Real.smoothTransition a
      ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        GibbsWeightedParabolicTestPairing .forward D U γ ε (fun z => β (w z)) ψ ≤
          ∫ z in D, ((g z - κ z.2 * w z) * deriv β (w z)) * ψ z
            ∂(volume.prod (gibbs U ε))) :
    EssentiallyBoundedOn volume D (fun z => max (w z) 0 ^ 2) ∧
      (∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        GibbsWeightedParabolicTestPairing .forward D U γ ε
          (fun z => max (w z) 0 ^ 2) ψ ≤ 0) := by
  let μD : Measure (ℝ × Phase d) := volume.restrict D
  change MemLp w ⊤ μD at hw
  have htopW : eLpNorm w ⊤ μD < ⊤ := hw.eLpNorm_lt_top
  have hessW : eLpNormEssSup w μD < ⊤ := by
    rw [← eLpNorm_exponent_top hw.aestronglyMeasurable]
    exact htopW
  let M : ℝ := (eLpNormEssSup w μD).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hboundW : ∀ᵐ z ∂μD, ‖w z‖ ≤ M := by
    filter_upwards [ae_le_eLpNormEssSup (f := w) (μ := μD)] with z hz
    have hreal := ENNReal.toReal_mono (ne_of_lt hessW) hz
    simpa [M] using hreal
  have hpositiveMeas : AEStronglyMeasurable (fun z : ℝ × Phase d => max (w z) 0 ^ 2) μD := by
    have hmax : AEStronglyMeasurable (fun z : ℝ × Phase d => max (w z) 0) μD :=
      continuous_max.comp_aestronglyMeasurable
        (hw.aestronglyMeasurable.prodMk aestronglyMeasurable_const)
    exact hmax.pow 2
  have hpositiveBound :
      ∀ᵐ z ∂μD, ‖max (w z) 0 ^ 2‖ ≤ M ^ 2 := by
    filter_upwards [hboundW] with z hz
    have hwabs : |w z| ≤ M := by simpa [Real.norm_eq_abs] using hz
    have hwmax : max (w z) 0 ≤ M :=
      (max_le_iff.mpr ⟨le_trans (le_abs_self _) hwabs, hM⟩)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hwmax)
      (add_nonneg hM (le_max_right (w z) 0))]
  have hpositiveMem : MemLp (fun z : ℝ × Phase d => max (w z) 0 ^ 2) ⊤ μD :=
    memLp_top_of_bound hpositiveMeas (M ^ 2) hpositiveBound
  let μG : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let μV : Measure (ℝ × Phase d) := volume.prod volume
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    have hUcont : Continuous U := hLip.continuous
    have hqcont : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      fun_prop
    have hpcont : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      fun_prop
    have hhamcont : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      fun_prop
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp (hhamcont.neg.div_const ε)
  letI comparisonPositivePartTestGibbsLocallyFinite :
      IsLocallyFiniteMeasure (gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity _)
    exact IsLocallyFiniteMeasure.withDensity_ofReal hρcont
  letI comparisonPositivePartTestProductLocallyFinite : IsLocallyFiniteMeasure μG := by
    dsimp [μG]
    infer_instance
  letI comparisonPositivePartTestProductFiniteOnCompacts : IsFiniteMeasureOnCompacts μG := by
    infer_instance
  have hGibbsAC : gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  have hProductAC : μG ≪ μV := by
    dsimp [μG, μV]
    exact Measure.AbsolutelyContinuous.rfl.prod hGibbsAC
  have hκ0V : ∀ᵐ z ∂μV, 0 ≤ κ z.2 := by
    have hκset : {x : Phase d | 0 ≤ κ x} =ᵐ[volume] Set.univ := by
      filter_upwards [hκ0] with x hx
      simp [hx]
    have hset : Prod.snd ⁻¹' {x : Phase d | 0 ≤ κ x} =ᵐ[μV]
        Prod.snd ⁻¹' (Set.univ : Set (Phase d)) := by
      exact (Measure.quasiMeasurePreserving_snd
        (μ := (volume : Measure ℝ)) (ν := (volume : Measure (Phase d)))).preimage_ae_eq hκset
    filter_upwards [hset] with z hz
    have hz' : z ∈ Prod.snd ⁻¹' {x : Phase d | 0 ≤ κ x} := hz.mpr (by simp)
    simpa using hz'
  have hκ0G : ∀ᵐ z ∂μG, 0 ≤ κ z.2 :=
    hκ0V.filter_mono hProductAC.ae_le
  have hκ0D : ∀ᵐ z ∂(μG.restrict D), 0 ≤ κ z.2 := by
    have hRestrictAC : μG.restrict D ≪ μG :=
      Measure.absolutelyContinuous_of_le Measure.restrict_le_self
    exact hκ0G.filter_mono hRestrictAC.ae_le
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U := by
    simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
  have hLipDomain : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U :=
    hLipAll.mono (Set.subset_univ _)
  have hcomparison :
      ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) →
        GibbsWeightedParabolicTestPairing .forward D U γ ε
          (fun z => max (w z) 0 ^ 2) ψ ≤ 0 := by
    intro ψ hψ hψD hψ0
    let K : Set (ℝ × Phase d) := tsupport ψ
    let μK : Measure (ℝ × Phase d) := μG.restrict K
    let G : ℝ × Phase d → ℝ := fun z =>
      -dT ψ z - gibbsAdjointTestOperator .forward U γ ε ψ z
    have hK : IsCompact K := hψ.2
    have hKmeas : MeasurableSet K := hK.measurableSet
    have hKD : K ⊆ D := hψD
    have hDmeas : MeasurableSet D := hD.measurableSet
    letI comparisonPositivePartTestCompactFinite : IsFiniteMeasure μK := by
      refine ⟨?_⟩
      change (μG.restrict K) Set.univ < ⊤
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact hK.measure_lt_top
    have hOpData := weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε
      D hD hLipDomain .forward ψ hψ hψD
    rcases hOpData with ⟨hGmeas, _, hGsupport, _, C, hC, hBounds⟩
    change Measurable G at hGmeas
    change tsupport G ⊆ K at hGsupport
    have hGzero : ∀ z, z ∉ K → G z = 0 := by
      intro z hz
      apply image_eq_zero_of_notMem_tsupport
      intro hzG
      exact hz (hGsupport hzG)
    have hProductACK : μG.restrict K ≪ μV.restrict K := hProductAC.restrict K
    have hWAC : μK ≪ μV.restrict D := by
      have hKDle : μG.restrict K ≤ μG.restrict D := Measure.restrict_mono hKD le_rfl
      exact (Measure.absolutelyContinuous_of_le hKDle).trans (hProductAC.restrict D)
    have hwK : AEStronglyMeasurable w μK := hw.aestronglyMeasurable.mono_ac hWAC
    have hGboundV : ∀ᵐ z ∂(μV.restrict K), ‖G z‖ ≤ C :=
      (hBounds.mono fun z hz => hz.1)
    have hGbound : ∀ᵐ z ∂μK, ‖G z‖ ≤ C :=
      hGboundV.filter_mono hProductACK.ae_le
    have hGsm : AEStronglyMeasurable G μK := hGmeas.aestronglyMeasurable
    have hboundWK : ∀ᵐ z ∂μK, ‖w z‖ ≤ M := hboundW.filter_mono hWAC.ae_le
    let aSeq : ℕ → {a : ℝ // 0 < a} := fun n => ⟨1 / ((n : ℝ) + 1), by positivity⟩
    let reg : {a : ℝ // 0 < a} → ℝ → ℝ :=
      fun a => positivePartRegularizer Real.smoothTransition a
    let limitIntegrand : (ℝ × Phase d) → ℝ :=
      fun z => (max (w z) 0 ^ 2 / 2) * G z
    let approxIntegrand : ℕ → (ℝ × Phase d) → ℝ :=
      fun n z => reg (aSeq n) (w z) * G z
    have hregProps (a : {a : ℝ // 0 < a}) := positivePartRegularizerProperties
      Real.smoothTransition Real.smoothTransition.contDiff Real.smoothTransition.monotone
      (fun x hx => Real.smoothTransition.zero_of_nonpos hx)
      (fun x hx => Real.smoothTransition.one_of_one_le hx) a
    have hsourceNonpos (a : {a : ℝ // 0 < a}) :
        ∀ᵐ z ∂(μG.restrict D),
          ((g z - κ z.2 * w z) * deriv (reg a) (w z)) * ψ z ≤ 0 := by
      filter_upwards [hg0, hκ0D] with z hg0z hκ0z
      have hderiv := (hregProps a).2.2.2.2.1 (w z)
      by_cases hwz : w z ≤ 0
      · have hderivZero : deriv (reg a) (w z) = 0 := by
          apply le_antisymm
          · exact hderiv.2.trans_eq (max_eq_right hwz)
          · exact hderiv.1
        simp [hderivZero]
      · have hwz' : 0 < w z := lt_of_not_ge hwz
        have hsource : g z - κ z.2 * w z ≤ 0 := by
          have hmul : 0 ≤ κ z.2 * w z := mul_nonneg hκ0z (le_of_lt hwz')
          linarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hsource hderiv.1) (hψ0 z)
    have hpair_eq (v : ℝ × Phase d → ℝ) :
        (∫ z in D, v z * G z ∂μG) = ∫ z in K, v z * G z ∂μG := by
      rw [← integral_indicator hDmeas, ← integral_indicator hKmeas]
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ K
      · simp [hz, hKD hz]
      · simp [hz, hGzero z hz]
    have hpairNonpos (n : ℕ) :
        (∫ z in K, approxIntegrand n z ∂μG) ≤ 0 := by
      have hstep := hβineq (aSeq n) ψ hψ hψD hψ0
      have hrhs :
          (∫ z in D, ((g z - κ z.2 * w z) * deriv (reg (aSeq n)) (w z)) * ψ z
            ∂μG) ≤ 0 := integral_nonpos_of_ae (hsourceNonpos (aSeq n))
      calc
        (∫ z in K, approxIntegrand n z ∂μG) =
            GibbsWeightedParabolicTestPairing .forward D U γ ε
              (fun z => reg (aSeq n) (w z)) ψ := by
            rw [← hpair_eq (fun z => reg (aSeq n) (w z))]
            rfl
        _ ≤ ∫ z in D, ((g z - κ z.2 * w z) * deriv (reg (aSeq n)) (w z)) * ψ z
              ∂μG := by
            simpa [reg, GibbsWeightedParabolicTestPairing, G, gibbsAdjointTestOperator,
              GKEK.gibbsAdjointTestOperator] using hstep
        _ ≤ 0 := hrhs
    have hseqReg (r : ℝ) :
        Tendsto (fun n => reg (aSeq n) r) atTop (𝓝 (max r 0 ^ 2 / 2)) := by
      simpa [reg, aSeq] using comparisonPositivePartRegularizerTendsto r
    have hFmeas : ∀ n, AEStronglyMeasurable (approxIntegrand n) μK := by
      intro n
      dsimp [approxIntegrand, reg]
      exact ((hregProps (aSeq n)).1.continuous.comp_aestronglyMeasurable hwK).mul hGsm
    have hFbound : ∀ n, ∀ᵐ z ∂μK, ‖approxIntegrand n z‖ ≤ M ^ 2 / 2 * C := by
      intro n
      filter_upwards [hboundWK, hGbound] with z hwz hGz
      have hwabs : |w z| ≤ M := by simpa [Real.norm_eq_abs] using hwz
      have hwmax : max (w z) 0 ≤ M :=
        max_le_iff.mpr ⟨le_trans (le_abs_self _) hwabs, hM⟩
      have hsquare : max (w z) 0 ^ 2 ≤ M ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hwmax)
          (add_nonneg hM (le_max_right (w z) 0))]
      have hβbounds := comparisonPositivePartRegularizerBounds (aSeq n) (w z)
      change 0 ≤ reg (aSeq n) (w z) ∧
        reg (aSeq n) (w z) ≤ max (w z) 0 ^ 2 / 2 at hβbounds
      have hβbound : |reg (aSeq n) (w z)| ≤ M ^ 2 / 2 := by
        rw [abs_of_nonneg hβbounds.1]
        exact hβbounds.2.trans (div_le_div_of_nonneg_right hsquare (by norm_num))
      calc
        ‖approxIntegrand n z‖ = |reg (aSeq n) (w z)| * ‖G z‖ := by
          calc
            ‖approxIntegrand n z‖ =
                |reg (aSeq n) (w z)| * |G z| := by
              simp [approxIntegrand, Real.norm_eq_abs]
            _ = |reg (aSeq n) (w z)| * ‖G z‖ := by rw [Real.norm_eq_abs]
        _ ≤ M ^ 2 / 2 * ‖G z‖ :=
          mul_le_mul_of_nonneg_right hβbound (norm_nonneg _)
        _ ≤ M ^ 2 / 2 * C := by
          exact mul_le_mul_of_nonneg_left hGz (by positivity)
    have hboundInt : Integrable (fun _ : ℝ × Phase d => M ^ 2 / 2 * C) μK :=
      integrable_const _
    have hlimitCont : Continuous (fun r : ℝ => max r 0 ^ 2 / 2) := by fun_prop
    have hFpoint : ∀ᵐ z ∂μK,
        Tendsto (fun n => approxIntegrand n z) atTop (𝓝 (limitIntegrand z)) := by
      filter_upwards [] with z
      simpa [approxIntegrand, limitIntegrand, reg] using
        (hseqReg (w z)).mul_const (G z)
    have hintegralLimit :
        Tendsto (fun n => ∫ z, approxIntegrand n z ∂μK) atTop
          (𝓝 (∫ z, limitIntegrand z ∂μK)) :=
      tendsto_integral_of_dominated_convergence (fun _ => M ^ 2 / 2 * C)
        hFmeas hboundInt hFbound hFpoint
    have hlimitNonpos : (∫ z, limitIntegrand z ∂μK) ≤ 0 :=
      le_of_tendsto hintegralLimit (Filter.Eventually.of_forall fun n => by
        simpa [μK, approxIntegrand] using hpairNonpos n)
    have hscale :
        (∫ z, limitIntegrand z ∂μK) =
          (1 / 2 : ℝ) * ∫ z in K, max (w z) 0 ^ 2 * G z ∂μG := by
      rw [show limitIntegrand = fun z => (1 / 2 : ℝ) * (max (w z) 0 ^ 2 * G z) by
        funext z
        dsimp [limitIntegrand]
        ring]
      simp [μK, integral_const_mul]
    have hlimitTest : (∫ z in K, max (w z) 0 ^ 2 * G z ∂μG) ≤ 0 := by
      rw [hscale] at hlimitNonpos
      nlinarith
    change (∫ z in D, max (w z) 0 ^ 2 * G z ∂μG) ≤ 0
    calc
      (∫ z in D, max (w z) 0 ^ 2 * G z ∂μG) =
          ∫ z in K, max (w z) 0 ^ 2 * G z ∂μG := hpair_eq _
      _ ≤ 0 := hlimitTest
  change MemLp (fun z : ℝ × Phase d => max (w z) 0 ^ 2) ⊤ μD ∧ _
  exact ⟨hpositiveMem, hcomparison⟩

end GKEK.Internal.Cauchy

