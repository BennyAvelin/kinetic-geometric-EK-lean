/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyEnergy
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Strong time continuity for finite-strip kinetic evolution -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem pdeKineticEvolutionStrongTimeContinuity_integrability {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))) :
    Integrable (fun z : ℝ × Phase d => g z * u z.1 z.2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z : ℝ × Phase d => κ z.2 * (u z.1 z.2) ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      Integrable (fun z : ℝ × Phase d => ‖G z‖ ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  classical
  rcases hstrip with ⟨_, hbounded, hgraph, _, _, _, _⟩
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) := (volume.restrict (Ioo 0 T)).prod volume
  letI instStrongTimeContinuityGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) :=
    kineticCauchyEnergyGibbsFinite U ε hε hLip hConf
  letI instStrongTimeContinuityHelperGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI instStrongTimeContinuityTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instStrongTimeContinuityStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hGibbsLe : GKEK.gibbs U ε ≤ volume := by
    change volume.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
    calc
      volume.withDensity (fun x =>
          ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        apply ENNReal.ofReal_le_one.mpr
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ GKEK.ham U x := by
          rw [GKEK.ham]
          exact add_nonneg (hU0 x.q) (by positivity)
        have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
        have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
        rw [hneg]
        linarith
      _ = volume := by
        change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
        exact withDensity_one
  have hμν : μ ≤ ν := by
    dsimp [μ, ν]
    exact Measure.prod_mono le_rfl hGibbsLe
  have huVol : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
      ((volume.restrict (Ioo 0 T)).prod volume) := by
    have huClosed : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞)
        ((volume.restrict (Icc 0 T)).prod volume) := by
      simpa [GKEK.EssentiallyBoundedOn, Measure.restrict_prod_eq_prod_univ,
        Measure.volume_eq_prod] using hbounded
    apply huClosed.mono_measure
    apply Measure.prod_mono
    · exact Measure.restrict_mono_set volume (by
        intro t ht
        exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩)
    · exact le_rfl
  have huTop : MemLp (Function.uncurry u) (⊤ : ℝ≥0∞) μ :=
    huVol.mono_measure hμν
  have hνeq : ν = volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    dsimp [ν]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hgVol : MemLp g (⊤ : ℝ≥0∞) ν := by
    simpa [GKEK.EssentiallyBoundedOn, hνeq] using hdata.2.1
  have hgTop : MemLp g (⊤ : ℝ≥0∞) μ := hgVol.mono_measure hμν
  have hκGibbs : MemLp κ (⊤ : ℝ≥0∞) (GKEK.gibbs U ε) := by
    have hκVol : MemLp κ (⊤ : ℝ≥0∞) volume := by
      simpa [GKEK.EssentiallyBoundedOn] using hdata.2.2.1
    exact hκVol.mono_measure hGibbsLe
  have hκTop : MemLp (fun z : ℝ × Phase d => κ z.2) (⊤ : ℝ≥0∞) μ := by
    simpa [μ] using hκGibbs.comp_snd (volume.restrict (Ioo 0 T))
  obtain ⟨_, hu₂, _, _⟩ := hgraph
  have huSqTop : MemLp (fun z : ℝ × Phase d => (Function.uncurry u z) ^ 2)
      (⊤ : ℝ≥0∞) μ := by
    have hmul := MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) huTop huTop
    have heq : (fun z : ℝ × Phase d => (Function.uncurry u z) ^ 2) =
        fun z => Function.uncurry u z * Function.uncurry u z := by
      funext z
      ring
    rw [heq]
    exact hmul
  have hκuSqTop : MemLp
      (fun z : ℝ × Phase d => κ z.2 * (Function.uncurry u z) ^ 2)
      (⊤ : ℝ≥0∞) μ :=
    MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hκTop huSqTop
  have hguTop : MemLp (fun z : ℝ × Phase d => g z * Function.uncurry u z)
      (⊤ : ℝ≥0∞) μ :=
    MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := (⊤ : ℝ≥0∞))
      (r := (⊤ : ℝ≥0∞)) hgTop huTop
  have hκuSq : Integrable (fun z : ℝ × Phase d => κ z.2 * (Function.uncurry u z) ^ 2) μ :=
    memLp_one_iff_integrable.mp (hκuSqTop.mono_exponent (by norm_num))
  have hgu : Integrable (fun z : ℝ × Phase d => g z * Function.uncurry u z) μ :=
    memLp_one_iff_integrable.mp (hguTop.mono_exponent (by norm_num))
  have hGsq : Integrable (fun z : ℝ × Phase d => ‖G z‖ ^ 2) μ := by
    simpa [μ] using hGmem.integrable_norm_rpow (by norm_num) (by norm_num)
  exact ⟨by simpa [μ, Function.uncurry] using hgu,
    by simpa [μ, Function.uncurry] using hκuSq, by simpa [μ] using hGsq⟩

set_option linter.style.haveILetI false in
/-- The strong time continuity step in the proof of Lemma (ca:lem:pde-kinetic-evolution). The
all-time energy identity gives continuity of the squared norm, which combines with the weakly
continuous representative to give strong continuity. -/
theorem pdeKineticEvolutionStrongTimeContinuity {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hstrip : LionsFiniteStripOutput U γ ε T f g κ u)
    (G : ℝ × Phase d → Pos d)
    (hGmem : MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G) :
    GKEK.KineticL2ContinuousOnStrip U ε T u := by
  classical
  rcases hstrip with ⟨hweak, hbounded, hgraph, hweakCont, htrace, hbound, hstrong⟩
  let hstrip' : LionsFiniteStripOutput U γ ε T f g κ u :=
    ⟨hweak, hbounded, hgraph, hweakCont, htrace, hbound, hstrong⟩
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let source : ℝ → ℝ := fun s => ∫ x, g (s, x) * u s x ∂μ
  let diss : ℝ → ℝ := fun s =>
    γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂μ + ∫ x, κ x * (u s x) ^ 2 ∂μ
  let energy₀ : ℝ := (1 / 2) * ∫ x, f x ^ 2 ∂μ
  let sourcePrefix : ℝ → ℝ := fun t => ∫ s in Ioo 0 t, source s ∂volume
  let dissPrefix : ℝ → ℝ := fun t => ∫ s in Ioo 0 t, diss s ∂volume
  let energyRhs : ℝ → ℝ := fun t =>
    2 * (((fun _ : ℝ => energy₀) + sourcePrefix - dissPrefix) t)
  letI instStrongTimeContinuityMainGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hProdInt := pdeKineticEvolutionStrongTimeContinuity_integrability
    U γ ε T hε hLip hU0 hConf f g κ u hdata hstrip' G hGmem
  rcases hProdInt with ⟨hsourceProd, habsProd, hgradProd⟩
  have hsourceTime : Integrable source (volume.restrict (Ioo 0 T)) := by
    have h := hsourceProd.integral_prod_left
    simpa [source, μ, Function.uncurry] using h
  have habsTime : Integrable
      (fun s => ∫ x, κ x * (u s x) ^ 2 ∂μ) (volume.restrict (Ioo 0 T)) := by
    have h := habsProd.integral_prod_left
    simpa [μ, Function.uncurry] using h
  have hgradTime : Integrable
      (fun s => ∫ x, ‖G (s, x)‖ ^ 2 ∂μ) (volume.restrict (Ioo 0 T)) := by
    have h := hgradProd.integral_prod_left
    simpa [μ] using h
  have hdissTime : Integrable diss (volume.restrict (Ioo 0 T)) := by
    dsimp [diss]
    exact (hgradTime.const_mul (γ * ε)).add habsTime
  have hsourceIcc : IntegrableOn source (Icc 0 T) volume :=
    (integrableOn_congr_set_ae (μ := volume) (f := source) Ioo_ae_eq_Icc).mp hsourceTime
  have hdissIcc : IntegrableOn diss (Icc 0 T) volume :=
    (integrableOn_congr_set_ae (μ := volume) (f := diss) Ioo_ae_eq_Icc).mp hdissTime
  have hsourcePrimitive : ContinuousOn
      (fun t => ∫ s in Ioc 0 t, source s ∂volume) (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive (μ := volume) (a := 0) (b := T) hsourceIcc
  have hdissPrimitive : ContinuousOn
      (fun t => ∫ s in Ioc 0 t, diss s ∂volume) (Icc 0 T) :=
    intervalIntegral.continuousOn_primitive (μ := volume) (a := 0) (b := T) hdissIcc
  have hsourceCont : ContinuousOn
      (fun t => ∫ s in Ioo 0 t, source s ∂volume) (Icc 0 T) := by
    apply hsourcePrimitive.congr
    intro t ht
    change (∫ s in Ioo 0 t, source s ∂volume) =
      ∫ s in Ioc 0 t, source s ∂volume
    exact integral_Ioc_eq_integral_Ioo.symm
  have hdissCont : ContinuousOn
      (fun t => ∫ s in Ioo 0 t, diss s ∂volume) (Icc 0 T) := by
    apply hdissPrimitive.congr
    intro t ht
    change (∫ s in Ioo 0 t, diss s ∂volume) =
      ∫ s in Ioc 0 t, diss s ∂volume
    exact integral_Ioc_eq_integral_Ioo.symm
  have hnormSqCont : ContinuousOn
      (fun t => ∫ x, (u t x) ^ 2 ∂μ) (Icc 0 T) := by
    have hsourcePrefixCont : ContinuousOn sourcePrefix (Icc 0 T) := by
      simpa only [sourcePrefix] using hsourceCont
    have hdissPrefixCont : ContinuousOn dissPrefix (Icc 0 T) := by
      simpa only [dissPrefix] using hdissCont
    have hRhsCont : ContinuousOn energyRhs (Icc 0 T) := by
      have hEnergyConst : ContinuousOn (fun _ : ℝ => energy₀) (Icc 0 T) :=
        continuousOn_const
      have hcont := ((hEnergyConst.add hsourcePrefixCont).sub hdissPrefixCont).const_mul 2
      simpa only [energyRhs] using hcont
    apply hRhsCont.congr
    intro t ht
    have hEnergy := kineticCauchyEnergy hd U γ ε T hγ hε hT hLip hU0 hConf
      f g κ u hdata hstrip' G hGmem hG t ht
    change (∫ x, (u t x) ^ 2 ∂μ) = energyRhs t
    dsimp [energyRhs, energy₀, sourcePrefix, dissPrefix, source, diss, μ] at hEnergy ⊢
    linarith
  change (∀ t, t ∈ Icc 0 T → MemLp (u t) 2 μ) ∧
    (∀ t₀, t₀ ∈ Icc 0 T →
      Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂μ) (𝓝[Icc 0 T] t₀) (𝓝 0))
  refine ⟨?_, ?_⟩
  · intro t ht
    exact hweakCont.1 t ht
  · intro t₀ ht₀
    let v : Lp ℝ 2 μ := (hweakCont.1 t₀ ht₀).toLp (u t₀)
    have hpairCont : ContinuousOn
        (fun t => ∫ x, u t₀ x * u t x ∂μ) (Icc 0 T) := by
      have hvCont := hweakCont.2 v
      apply hvCont.congr
      intro t ht
      symm
      apply integral_congr_ae
      filter_upwards [(hweakCont.1 t₀ ht₀).coeFn_toLp] with x hx
      rw [hx]
    let normSq : ℝ → ℝ := fun t => ∫ x, (u t x) ^ 2 ∂μ
    let pair : ℝ → ℝ := fun t => ∫ x, u t₀ x * u t x ∂μ
    have hnormSq : ContinuousOn normSq (Icc 0 T) := by
      simpa only [normSq] using hnormSqCont
    have hpair : ContinuousOn pair (Icc 0 T) := by
      simpa only [pair] using hpairCont
    have hdiffCont : ContinuousOn
        (fun t => normSq t + normSq t₀ - 2 * pair t) (Icc 0 T) :=
      (hnormSq.add continuousOn_const).sub (hpair.const_mul 2)
    have hdiffEq (t : ℝ) (ht : t ∈ Icc 0 T) :
        (∫ x, (u t x - u t₀ x) ^ 2 ∂μ) = normSq t + normSq t₀ - 2 * pair t := by
      have htMem := hweakCont.1 t ht
      have ht₀Mem := hweakCont.1 t₀ ht₀
      have htSq : Integrable (fun x => (u t x) ^ 2) μ := by
        simpa [Real.norm_eq_abs] using htMem.integrable_norm_rpow (by norm_num) (by norm_num)
      have ht₀Sq : Integrable (fun x => (u t₀ x) ^ 2) μ := by
        simpa [Real.norm_eq_abs] using ht₀Mem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hcross : Integrable (fun x => u t₀ x * u t x) μ :=
        memLp_one_iff_integrable.mp <| MemLp.mul (p := (2 : ℝ≥0∞))
          (q := 2) (r := 1) ht₀Mem htMem
      have hcrossTwo : Integrable (fun x => 2 * (u t₀ x * u t x)) μ := hcross.const_mul 2
      have hpoint (x : Phase d) :
          (u t x - u t₀ x) ^ 2 = (u t x) ^ 2 + (u t₀ x) ^ 2 -
            2 * (u t₀ x * u t x) := by ring
      rw [integral_congr_ae (ae_of_all μ hpoint)]
      change (∫ x, ((u t x) ^ 2 + (u t₀ x) ^ 2) -
        2 * (u t₀ x * u t x) ∂μ) = _
      have hsplit :
          (∫ x, (u t x) ^ 2 + (u t₀ x) ^ 2 -
            2 * (u t₀ x * u t x) ∂μ) =
            (∫ x, (u t x) ^ 2 + (u t₀ x) ^ 2 ∂μ) -
              ∫ x, 2 * (u t₀ x * u t x) ∂μ :=
        integral_sub (htSq.add ht₀Sq) hcrossTwo
      rw [hsplit, integral_add htSq ht₀Sq, integral_const_mul]
    have hdiffCont' : ContinuousOn
        (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂μ) (Icc 0 T) := by
      apply hdiffCont.congr
      intro t ht
      change (∫ x, (u t x - u t₀ x) ^ 2 ∂μ) =
        normSq t + normSq t₀ - 2 * pair t
      exact hdiffEq t ht
    have hpairDiag : pair t₀ = normSq t₀ := by
      dsimp [pair, normSq]
      apply integral_congr_ae
      filter_upwards [] with x
      ring
    have hzero : (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂μ) t₀ = 0 := by
      change (∫ x, (u t₀ x - u t₀ x) ^ 2 ∂μ) = 0
      rw [hdiffEq t₀ ht₀, hpairDiag]
      ring
    simpa only [μ, hzero] using (hdiffCont'.continuousWithinAt ht₀).tendsto

end GKEK.Internal.Cauchy

end
