/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemBoundsSubtractBarrier
public import GeometricKineticEK.Helper.Cauchy.LcLemChain
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartRegularizer
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # The Lions positive-part maximum principle -/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal ContDiff

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem lionsPositivePart_regularizerData (a : {a : ℝ // 0 < a}) :
    ContDiff ℝ 2 (positivePartRegularizer Real.smoothTransition a) ∧
      (deriv (deriv (positivePartRegularizer Real.smoothTransition a)) =
        fun r => Real.smoothTransition (r / a.1)) ∧
      positivePartRegularizer Real.smoothTransition a 0 = 0 ∧
      deriv (positivePartRegularizer Real.smoothTransition a) 0 = 0 ∧
      (∀ r : ℝ,
        0 ≤ deriv (positivePartRegularizer Real.smoothTransition a) r ∧
          deriv (positivePartRegularizer Real.smoothTransition a) r ≤ max r 0) ∧
      (∀ r : ℝ,
        0 ≤ deriv (deriv (positivePartRegularizer Real.smoothTransition a)) r ∧
          deriv (deriv (positivePartRegularizer Real.smoothTransition a)) r ≤ 1) ∧
      (∀ r : ℝ, ∀ η : ℝ, 0 < η → ∃ a₀ : ℝ, 0 < a₀ ∧
        ∀ a₁ : {r : ℝ // 0 < r}, a₁.1 < a₀ →
          |positivePartRegularizer Real.smoothTransition a₁ r -
            (max r 0) ^ 2 / 2| < η) := by
  have hprops := GKEK.Internal.Cauchy.positivePartRegularizerProperties
    Real.smoothTransition Real.smoothTransition.contDiff
    Real.smoothTransition.monotone (fun r hr => Real.smoothTransition.zero_of_nonpos hr)
    (fun r hr => Real.smoothTransition.one_of_one_le hr) a
  exact ⟨hprops.1, hprops.2.1, hprops.2.2.1, hprops.2.2.2.1,
    hprops.2.2.2.2.1, hprops.2.2.2.2.2.1, hprops.2.2.2.2.2.2.1⟩

private theorem lionsPositivePart_regularizerNonneg (a : {a : ℝ // 0 < a})
    (r : ℝ) :
    0 ≤ positivePartRegularizer Real.smoothTransition a r := by
  have hprops := lionsPositivePart_regularizerData a
  let β := positivePartRegularizer Real.smoothTransition a
  have hβdiff : Differentiable ℝ β := hprops.1.differentiable (by norm_num)
  have hβmono : Monotone β :=
    monotone_of_deriv_nonneg hβdiff (fun x => (hprops.2.2.2.2.1 x).1)
  have hβanti : AntitoneOn β (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      hprops.1.continuous.continuousOn hβdiff.differentiableOn
    intro x hx
    have hx' : x ≤ 0 := le_of_lt (by simpa using hx)
    have hderiv := (hprops.2.2.2.2.1 x).2
    rw [max_eq_right hx'] at hderiv
    exact hderiv
  by_cases hr : r ≤ 0
  · have hle := hβanti (by simp [hr]) (by simp) hr
    rw [show β 0 = 0 from hprops.2.2.1] at hle
    exact hle
  · have hr' : 0 ≤ r := le_of_not_ge hr
    have hle := hβmono hr'
    simpa [β, hprops.2.2.1] using hle

private theorem lionsPositivePart_regularizerZeroOfNonpos (a : {a : ℝ // 0 < a})
    {r : ℝ} (hr : r ≤ 0) :
    positivePartRegularizer Real.smoothTransition a r = 0 := by
  have hprops := lionsPositivePart_regularizerData a
  let β := positivePartRegularizer Real.smoothTransition a
  have hβdiff : Differentiable ℝ β := hprops.1.differentiable (by norm_num)
  have hβmono : Monotone β :=
    monotone_of_deriv_nonneg hβdiff (fun x => (hprops.2.2.2.2.1 x).1)
  have hβanti : AntitoneOn β (Iic 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
      hprops.1.continuous.continuousOn hβdiff.differentiableOn
    intro x hx
    have hx' : x ≤ 0 := le_of_lt (by simpa using hx)
    have hderiv := (hprops.2.2.2.2.1 x).2
    rw [max_eq_right hx'] at hderiv
    exact hderiv
  have hle₁ := hβmono hr
  have hle₂ := hβanti (by simp [hr]) (by simp) hr
  have hzero : β r = β 0 := le_antisymm hle₁ hle₂
  simpa [β, hprops.2.2.1] using hzero

private theorem lionsPositivePart_gibbsFinite {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) : IsFiniteMeasure (GKEK.gibbs U ε) := by
  have hmass :=
    kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hmass.1

private theorem lionsPositivePart_memLpInitial {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (hf : MemLp f (⊤ : ℝ≥0∞) volume) :
    MemLp f 2 (GKEK.gibbs U ε) := by
  letI instCauchyPositivePartGibbsFinite :=
    lionsPositivePart_gibbsFinite hd U ε hε hLip hU0 hConf
  have hGibbsLe : GKEK.gibbs U ε ≤ volume := by
    have hDensity : ∀ x : Phase d,
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤ 1 := by
      intro x
      have hham : 0 ≤ GKEK.ham U x := by
        dsimp [GKEK.ham]
        exact add_nonneg (hU0 x.q)
          (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      simpa using ENNReal.ofReal_le_ofReal hexp
    rw [GKEK.gibbs]
    calc
      volume.withDensity
          (fun x : Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) :=
        withDensity_mono (ae_of_all _ hDensity)
      _ = volume := withDensity_one
  have hfBound : ∀ᵐ x ∂volume, ‖f x‖ ≤ (eLpNorm f ⊤ volume).toReal := by
    have htop : eLpNorm f ⊤ volume = eLpNormEssSup f volume :=
      eLpNorm_exponent_top hf.aestronglyMeasurable
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    have hreal := ENNReal.toReal_mono
      (ne_of_lt (by rw [← htop]; exact hf.eLpNorm_lt_top)) hx
    rw [← htop] at hreal
    simpa using hreal
  have hfBoundG : ∀ᵐ x ∂GKEK.gibbs U ε,
      ‖f x‖ ≤ (eLpNorm f ⊤ volume).toReal :=
    (Measure.absolutelyContinuous_of_le hGibbsLe) hfBound
  have hfMeas : AEStronglyMeasurable f (GKEK.gibbs U ε) :=
    hf.aestronglyMeasurable.mono_measure hGibbsLe
  exact MemLp.of_bound hfMeas (eLpNorm f ⊤ volume).toReal hfBoundG

private theorem lionsPositivePart_stripMeasureEq {d : ℕ} (T : ℝ) :
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
  rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]

private theorem lionsPositivePart_aeProdOfSections {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
    (f : α × β → ℝ) (hf : AEStronglyMeasurable f (μ.prod ν))
    (hsections : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f (a, b) = 0) :
    ∀ᵐ z ∂(μ.prod ν), f z = 0 := by
  rcases hf with ⟨f', hf'meas, hff'⟩
  have hsections' : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, f' (a, b) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hff', hsections] with a hEq hzero
    filter_upwards [hEq, hzero] with b hEqb hzerob
    rw [← hEqb]
    exact hzerob
  have hzero' : ∀ᵐ z ∂(μ.prod ν), f' z = 0 :=
    (Measure.ae_prod_iff_ae_ae (hf'meas.measurable (measurableSet_singleton 0))).2 hsections'
  filter_upwards [hzero', hff'] with z hz hEq
  rw [hEq]
  exact hz

private theorem lionsPositivePart_shiftedMaximumPrinciple {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ)
    (f : Phase d → ℝ) (b : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (hinit : ∀ᵐ x ∂GKEK.gibbs U ε, f x ≤ 0)
    (hbase : ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))),
      b y ≤ 0)
    (hκ : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (hrel : ∀ y, r y = b y - κ y.2 * u y.1 y.2) :
    ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))),
      u y.1 y.2 ≤ 0 := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μg : Measure (Phase d) := GKEK.gibbs U ε
  let μw : Measure (ℝ × Phase d) := μt.prod μg
  let β (a : {a : ℝ // 0 < a}) : ℝ → ℝ := positivePartRegularizer Real.smoothTransition a
  letI instCauchyPositivePartGibbsSFinite : SFinite μg := by
    dsimp [μg]
    rw [GKEK.gibbs]
    infer_instance
  have hGibbsLe : μg ≤ volume := by
    have hDensity : ∀ x : Phase d,
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤ 1 := by
      intro x
      have hham : 0 ≤ GKEK.ham U x := by
        dsimp [GKEK.ham]
        exact add_nonneg (hU0 x.q)
          (div_nonneg (sq_nonneg ‖x.p‖) (by norm_num))
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      simpa using ENNReal.ofReal_le_ofReal hexp
    dsimp [μg]
    rw [GKEK.gibbs]
    calc
      volume.withDensity
          (fun x : Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) :=
        withDensity_mono (ae_of_all _ hDensity)
      _ = volume := withDensity_one
  have hsourceLeb : ∀ᵐ y ∂(μt.prod (volume : Measure (Phase d))), b y ≤ 0 := by
    rw [lionsPositivePart_stripMeasureEq T]
    exact hbase
  have hprodLe : μw ≤ μt.prod (volume : Measure (Phase d)) := by
    exact Measure.prod_mono le_rfl hGibbsLe
  have hsourceWeighted : ∀ᵐ y ∂μw, b y ≤ 0 := ae_mono hprodLe hsourceLeb
  have hκWeighted : ∀ᵐ y ∂μw, 0 ≤ κ y.2 := by
    have hκG : ∀ᵐ x ∂μg, 0 ≤ κ x := ae_mono hGibbsLe hκ
    exact (Measure.quasiMeasurePreserving_snd (μ := μt) (ν := μg)).ae hκG
  have hsourceProduct : ∀ a : {a : ℝ // 0 < a},
      ∀ᵐ y ∂μw, deriv (β a) (u y.1 y.2) * r y ≤ 0 := by
    intro a
    have hβdata := lionsPositivePart_regularizerData a
    filter_upwards [hsourceWeighted, hκWeighted] with y hby hκy
    have hβ' := hβdata.2.2.2.2.1 (u y.1 y.2)
    by_cases hu : u y.1 y.2 ≤ 0
    · have hβ'zero : deriv (β a) (u y.1 y.2) = 0 := by
        have hupper := hβ'.2
        rw [max_eq_right hu] at hupper
        linarith [hβ'.1]
      rw [hβ'zero]
      simp
    · have hu' : 0 < u y.1 y.2 := lt_of_not_ge hu
      have hrle : r y ≤ 0 := by
        rw [hrel y]
        have hmul : 0 ≤ κ y.2 * u y.1 y.2 :=
          mul_nonneg hκy hu'.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos hβ'.1 hrle
  have hsourceSlices (a : {a : ℝ // 0 < a}) :
      ∀ᵐ s ∂μt, (∫ x, deriv (β a) (u s x) * r (s, x) ∂μg) ≤ 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod (hsourceProduct a)] with s hs
    exact integral_nonpos_of_ae hs
  have hβzeroEach : ∀ a : {a : ℝ // 0 < a},
      ∀ᵐ t ∂μt, ∀ᵐ x ∂μg, β a (u t x) = 0 := by
    intro a
    have hβdata := lionsPositivePart_regularizerData a
    rcases hgraph with ⟨G, hu, hGmem, hG⟩
    have hchain := lionsChainLemma hd U γ ε T hγ hε hT hLip hU0 hConf
      u r f hf hr ⟨G, hu, hGmem, hG⟩ hweak (β a) hβdata.1 hβdata.2.2.1
      hβdata.2.2.2.1 hβdata.2.2.2.2.2.1
    rcases hchain with ⟨G', hG', hG'mem, hIntegrable, hEnergy⟩
    have hβinit : ∀ᵐ x ∂μg, β a (f x) = 0 := by
      filter_upwards [hinit] with x hx
      exact lionsPositivePart_regularizerZeroOfNonpos a hx
    filter_upwards [hIntegrable, hEnergy, ae_restrict_mem measurableSet_Ioo]
      with t htInt htEnergy ht
    have htpos : 0 < t := ht.1
    have htupper : t < T := ht.2
    have hsourceT :
        (∫ s in Ioo 0 t, ∫ x, deriv (β a) (u s x) * r (s, x) ∂μg ∂volume) ≤ 0 := by
      have hsubset : Ioo (0 : ℝ) t ⊆ Ioo 0 T := by
        rintro s ⟨hs0, hst⟩
        exact ⟨hs0, lt_trans hst htupper⟩
      have hsourceT' := ae_mono
        (Measure.restrict_mono_set volume hsubset) (hsourceSlices a)
      exact integral_nonpos_of_ae hsourceT'
    have hdissInner (s : ℝ) :
        0 ≤ ∫ x, deriv (deriv (β a)) (u s x) * ‖G' (s, x)‖ ^ 2 ∂μg :=
      integral_nonneg (fun x => mul_nonneg (hβdata.2.2.2.2.2.1 (u s x)).1
        (sq_nonneg ‖G' (s, x)‖))
    have hdissT :
        0 ≤ ∫ s in Ioo 0 t,
          ∫ x, deriv (deriv (β a)) (u s x) * ‖G' (s, x)‖ ^ 2 ∂μg ∂volume :=
      integral_nonneg_of_ae (ae_of_all _ hdissInner)
    have hinitIntegral : ∫ x, β a (f x) ∂μg = 0 := by
      rw [integral_congr_ae hβinit]
      simp
    have hzeroIntegral : ∫ x, β a (u t x) ∂μg = 0 := by
      apply le_antisymm
      · have hEq := htEnergy
        rw [hinitIntegral] at hEq
        have hγε : 0 ≤ γ * ε := mul_nonneg hγ.le hε.le
        nlinarith [hsourceT, hdissT]
      · exact integral_nonneg_of_ae (ae_of_all μg (fun x =>
          lionsPositivePart_regularizerNonneg a (u t x)))
    have hzeroAE := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all μg (fun x => lionsPositivePart_regularizerNonneg a (u t x)))
      htInt.1).mp hzeroIntegral
    exact hzeroAE
  let aSeq (n : ℕ) : {a : ℝ // 0 < a} :=
    ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hβzeroProductEach : ∀ n : ℕ, ∀ᵐ y ∂μw,
      β (aSeq n) (u y.1 y.2) = 0 := by
    intro n
    have hβdata := lionsPositivePart_regularizerData (aSeq n)
    rcases hgraph with ⟨G, hu, hGmem, hG⟩
    have huMeas : AEStronglyMeasurable (Function.uncurry u) μw := hu.aestronglyMeasurable
    have hβMeas : AEStronglyMeasurable
        (fun y : ℝ × Phase d => β (aSeq n) (u y.1 y.2)) μw := by
      exact hβdata.1.continuous.comp_aestronglyMeasurable huMeas
    exact lionsPositivePart_aeProdOfSections
      (fun y : ℝ × Phase d => β (aSeq n) (u y.1 y.2)) hβMeas
      (hβzeroEach (aSeq n))
  have hβzeroProduct : ∀ᵐ y ∂μw, ∀ n : ℕ,
      β (aSeq n) (u y.1 y.2) = 0 := ae_all_iff.2 hβzeroProductEach
  have hpointwise (y : ℝ × Phase d)
      (hzeros : ∀ n : ℕ, β (aSeq n) (u y.1 y.2) = 0) : u y.1 y.2 ≤ 0 := by
    by_contra hnot
    have hypos : 0 < u y.1 y.2 := lt_of_not_ge hnot
    let η : ℝ := (u y.1 y.2) ^ 2 / 4
    have hη : 0 < η := by
      dsimp [η]
      positivity
    rcases lionsPositivePart_regularizerData ⟨1, by norm_num⟩ with
      ⟨_, _, _, _, _, _, happrox⟩
    obtain ⟨a₀, ha₀, happrox⟩ := happrox (u y.1 y.2) η hη
    obtain ⟨n, hn⟩ := exists_nat_gt (a₀⁻¹)
    have hnR : a₀⁻¹ < (n : ℝ) := by exact_mod_cast hn
    have hnR'' : 1 / a₀ < (n : ℝ) := by simpa [one_div] using hnR
    have hdenom : 0 < (n : ℝ) + 1 := by positivity
    have hnR' : a₀⁻¹ < (n : ℝ) + 1 := by linarith
    have hprod : 1 < a₀ * ((n : ℝ) + 1) := by
      have hmul : 1 < (n : ℝ) * a₀ := (div_lt_iff₀ ha₀).mp hnR''
      nlinarith [hmul]
    have hsmall : (aSeq n).1 < a₀ := by
      dsimp [aSeq]
      apply (div_lt_iff₀ hdenom).2
      nlinarith [hprod]
    have herror := happrox (aSeq n) hsmall
    have hzero : β (aSeq n) (u y.1 y.2) = 0 := hzeros n
    have happrox' : |0 - (u y.1 y.2) ^ 2 / 2| < (u y.1 y.2) ^ 2 / 4 := by
      simpa [β, max_eq_left hypos.le, hzero, η] using herror
    have hneg : 0 - (u y.1 y.2) ^ 2 / 2 < 0 := by
      nlinarith [sq_pos_of_pos hypos]
    rw [abs_of_neg hneg] at happrox'
    nlinarith [sq_pos_of_pos hypos, happrox']
  have hweightedBound : ∀ᵐ y ∂μw, u y.1 y.2 ≤ 0 := by
    filter_upwards [hβzeroProduct] with y hzeros
    exact hpointwise y hzeros
  have hρ : Measurable (fun x : Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := by
    have hUcont : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      fun_prop
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      fun_prop
    have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact ENNReal.measurable_ofReal.comp hρcont.measurable
  have hprodDensity : μw =
      (μt.prod (volume : Measure (Phase d))).withDensity (fun y =>
        ENNReal.ofReal (GKEK.gibbsDensity U ε y.2)) := by
    dsimp [μw, μt, μg]
    rw [GKEK.gibbs]
    have hρ' : Measurable (fun x : Phase d =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
      simpa [GKEK.gibbsDensity] using hρ
    simpa [GKEK.gibbsDensity] using
      (MeasureTheory.prod_withDensity_right (μ := volume.restrict (Ioo 0 T)) hρ')
  have hunweightedBound :
      ∀ᵐ y ∂(μt.prod (volume : Measure (Phase d))), u y.1 y.2 ≤ 0 := by
    rw [hprodDensity] at hweightedBound
    have h := (ae_withDensity_iff (hρ.comp measurable_snd)).mp hweightedBound
    filter_upwards [h] with y hy
    have hρpos : ENNReal.ofReal (GKEK.gibbsDensity U ε y.2) ≠ 0 := by
      have hρreal : 0 < GKEK.gibbsDensity U ε y.2 := by
        rw [GKEK.gibbsDensity]
        exact Real.exp_pos _
      exact ne_of_gt ((ENNReal.ofReal_pos).2 hρreal)
    exact hy hρpos
  rw [← lionsPositivePart_stripMeasureEq T]
  exact hunweightedBound

private theorem lionsPositivePart_negGraph {d : ℕ} (U : Pos d → ℝ)
    (ε T : ℝ) (u : ℝ → Phase d → ℝ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u) :
    GKEK.KineticCauchyGraphSpace U ε T (fun t x => -u t x) := by
  rcases hgraph with ⟨G, hu, hGmem, hGweak⟩
  refine ⟨fun y => -G y, ?_, hGmem.neg, ?_⟩
  · change MemLp (-Function.uncurry u) (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
    exact hu.neg
  · rcases hGweak with ⟨hopen, hGmeas, huLoc, hGLoc, hderiv⟩
    refine ⟨hopen, hGmeas.neg, ?_, ?_, ?_⟩
    · intro K hK hKD
      change MemLp (-Function.uncurry u) (2 : ℝ≥0∞) (volume.restrict K)
      exact (huLoc K hK hKD).neg
    · intro K hK hKD
      change MemLp (-G) (2 : ℝ≥0∞) (volume.restrict K)
      exact (hGLoc K hK hKD).neg
    · intro φ hφ hts i
      calc
        ∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
            Function.uncurry (fun t x => -u t x) z * spacetimeMomentumPartial φ i z ∂volume =
          -∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
            Function.uncurry u z * spacetimeMomentumPartial φ i z ∂volume := by
              simp only [Function.uncurry, neg_mul, integral_neg]
        _ = -(-∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
            G z i * φ z ∂volume) := congrArg Neg.neg (hderiv φ hφ hts i)
        _ = -∫ z in Ioo 0 T ×ˢ (Set.univ : Set (Phase d)),
            (-G z).ofLp i * φ z ∂volume := by
              simp only [WithLp.ofLp_neg, Pi.neg_apply, neg_mul, integral_neg]

private theorem lionsPositivePart_negWeakForm {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    GKEK.LionsWeakForm U γ ε T (fun x => -f x) (fun y => -g y) κ
      (fun t x => -u t x) := by
  intro ψ hψ
  have heq := congrArg (fun value : ℝ => -value) (hweak ψ hψ)
  have heq' :
      -∫ t in Ioo 0 T, ∫ x,
        u t x * (-dT ψ (t, x) - gibbsAdjointTestOperator .forward U γ ε ψ (t, x) +
          κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume =
      -∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε +
        -∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume := by
    simpa [GKEK.LionsWeakForm, GKEK.KineticCauchyWeakForm, integral_neg] using heq
  simp only [neg_mul, integral_neg]
  linear_combination heq'

/-- The positive part step in the proof of the energy and boundedness estimates for L² weak
solutions: the a.e. positive-part maximum bound for the Lions solution. -/
theorem lionsPositivePartBound {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      |u z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
  let M : ℝ := (eLpNorm f ⊤ volume).toReal
  let S : ℝ := (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
  letI instCauchyPositivePartBoundGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    lionsPositivePart_gibbsFinite hd U ε hε hLip hU0 hConf
  have hbarrier := lionsSubtractBarrier U γ ε T hγ hε hT hLip hU0 hConf
    f g κ u hdata hgraph hweak
  dsimp at hbarrier
  rcases hbarrier with ⟨z, hz, hzGraph, hr, hweakR, hinit, hbase⟩
  have hfGlobal : MemLp f (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hdata.1
  have hfGibbs := lionsPositivePart_memLpInitial hd U ε hε hLip hU0 hConf f hfGlobal
  have hfShift : MemLp (fun x => f x - M) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    have hconst : MemLp (fun _ : Phase d => M) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
      memLp_const M
    change MemLp (f - fun _ : Phase d => M) (2 : ℝ≥0∞) (GKEK.gibbs U ε)
    exact hfGibbs.sub hconst
  let b : ℝ × Phase d → ℝ := fun y => g y - S - κ y.2 * (M + y.1 * S)
  let r : ℝ × Phase d → ℝ := fun y => b y - κ y.2 * z y.1 y.2
  have hr' : MemLp r (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa [b, r, hz] using hr
  have hweakR' : GKEK.LionsWeakFormR U γ ε T (fun x => f x - M) r z := by
    simpa [GKEK.LionsWeakFormR, b, r, hz] using hweakR
  have hinit' : ∀ᵐ x ∂GKEK.gibbs U ε, (fun x => f x - M) x ≤ 0 := by
    simpa using hinit
  have hbase' : ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)), b y ≤ 0 := by
    simpa [b] using hbase
  have hκ : ∀ᵐ x ∂volume, 0 ≤ κ x := hdata.2.2.2
  have hrel : ∀ y, r y = b y - κ y.2 * z y.1 y.2 := by
    intro y
    rfl
  have hshifted := lionsPositivePart_shiftedMaximumPrinciple hd U γ ε T
    hγ hε hT hLip hU0 hConf z r (fun x => f x - M) b κ hfShift hr'
    hzGraph hweakR' hinit' hbase' hκ hrel
  have hupper : ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      u y.1 y.2 ≤ M + y.1 * S := by
    filter_upwards [hshifted] with y hy
    rw [hz y.1 y.2] at hy
    linarith
  have hdataNeg : GKEK.IsBoundedKineticCauchyData T (fun x => -f x)
      (fun y => -g y) κ := by
    refine ⟨?_, ?_, hdata.2.2.1, hdata.2.2.2⟩
    · have hf : MemLp f (⊤ : ℝ≥0∞) volume := by
        simpa [GKEK.EssentiallyBoundedOn] using hdata.1
      change GKEK.EssentiallyBoundedOn volume Set.univ (-f)
      simpa [GKEK.EssentiallyBoundedOn] using hf.neg
    · have hg : MemLp g (⊤ : ℝ≥0∞) (volume.restrict (Ioo 0 T ×ˢ Set.univ)) := by
        simpa [GKEK.EssentiallyBoundedOn] using hdata.2.1
      change GKEK.EssentiallyBoundedOn volume (Ioo 0 T ×ˢ Set.univ) (-g)
      simpa [GKEK.EssentiallyBoundedOn] using hg.neg
  have hgraphNeg := lionsPositivePart_negGraph U ε T u hgraph
  have hweakNeg := lionsPositivePart_negWeakForm U γ ε T f g κ u hweak
  have hbarrierNeg := lionsSubtractBarrier U γ ε T hγ hε hT hLip hU0 hConf
    (fun x => -f x) (fun y => -g y) κ (fun t x => -u t x) hdataNeg hgraphNeg hweakNeg
  dsimp at hbarrierNeg
  rcases hbarrierNeg with ⟨zNeg, hzNeg, hzNegGraph, hrNeg, hweakRNeg,
    hinitNeg, hbaseNeg⟩
  have hMNeg : (eLpNorm (fun x => -f x) ⊤ volume).toReal = M := by
    change (eLpNorm (-f) ⊤ volume).toReal = M
    rw [eLpNorm_neg]
  have hSNeg : (eLpNorm (fun y : ℝ × Phase d => -g y) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume)).toReal = S := by
    change (eLpNorm (-g) ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal = S
    rw [eLpNorm_neg]
  have hfNegGlobal : MemLp (fun x => -f x) (⊤ : ℝ≥0∞) volume := hfGlobal.neg
  have hfNegGibbs := lionsPositivePart_memLpInitial hd U ε hε hLip hU0 hConf
    (fun x => -f x) hfNegGlobal
  have hfNegShift : MemLp (fun x => -f x - M) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε) := by
    have hconst : MemLp (fun _ : Phase d => M) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
      memLp_const M
    change MemLp ((fun x => -f x) - fun _ : Phase d => M) (2 : ℝ≥0∞)
      (GKEK.gibbs U ε)
    exact hfNegGibbs.sub hconst
  let bNeg : ℝ × Phase d → ℝ := fun y => -g y - S - κ y.2 * (M + y.1 * S)
  let rNeg : ℝ × Phase d → ℝ := fun y => bNeg y - κ y.2 * zNeg y.1 y.2
  have hrNeg' : MemLp rNeg (2 : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa [bNeg, rNeg, hMNeg, hSNeg, hzNeg] using hrNeg
  have hweakRNeg' : GKEK.LionsWeakFormR U γ ε T
      (fun x => -f x - M) rNeg zNeg := by
    simpa [GKEK.LionsWeakFormR, bNeg, rNeg, hMNeg, hSNeg, hzNeg] using hweakRNeg
  have hinitNeg' : ∀ᵐ x ∂GKEK.gibbs U ε, (fun x => -f x - M) x ≤ 0 := by
    simpa [hMNeg] using hinitNeg
  have hbaseNeg' : ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      bNeg y ≤ 0 := by
    simpa [bNeg, hMNeg, hSNeg] using hbaseNeg
  have hrelNeg : ∀ y, rNeg y = bNeg y - κ y.2 * zNeg y.1 y.2 := by
    intro y
    rfl
  have hshiftedNeg := lionsPositivePart_shiftedMaximumPrinciple hd U γ ε T
    hγ hε hT hLip hU0 hConf zNeg rNeg (fun x => -f x - M) bNeg κ hfNegShift
    hrNeg' hzNegGraph hweakRNeg' hinitNeg' hbaseNeg' hκ hrelNeg
  have hlower : ∀ᵐ y ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      -u y.1 y.2 ≤ M + y.1 * S := by
    filter_upwards [hshiftedNeg] with y hy
    rw [hzNeg y.1 y.2] at hy
    rw [hMNeg, hSNeg] at hy
    linarith
  filter_upwards [hupper, hlower] with y hyupper hylower
  apply abs_le.mpr
  constructor <;> linarith

end GKEK.Internal.Cauchy

end
