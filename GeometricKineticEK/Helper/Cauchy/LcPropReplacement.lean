/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemLionsExistence
public import GeometricKineticEK.Helper.Cauchy.LcLemBounds
public import GeometricKineticEK.Helper.Cauchy.LcLemRep
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight

/-! # Whole-space replacement for Lions' finite-strip construction -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem lionsReplacementGibbsLeVolume {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x : Phase d =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        dsimp [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

private theorem lionsReplacementInitialMemLp {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (hf : EssentiallyBoundedOn volume Set.univ f) :
    MemLp f 2 (GKEK.gibbs U ε) := by
  letI instCauchyReplacementGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using
      (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  have hfVolume : MemLp f ⊤ volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hf
  have hGibbsLe := lionsReplacementGibbsLeVolume U ε hε hU0
  have hfTop : eLpNorm f ⊤ volume = eLpNormEssSup f volume :=
    eLpNorm_exponent_top hfVolume.aestronglyMeasurable
  have hfBound : ∀ᵐ x ∂volume, ‖f x‖ ≤ (eLpNorm f ⊤ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
    have hreal := ENNReal.toReal_mono
      (ne_of_lt (by rw [← hfTop]; exact hfVolume.eLpNorm_lt_top)) hx
    rw [← hfTop] at hreal
    simpa using hreal
  have hfBoundG : ∀ᵐ x ∂GKEK.gibbs U ε,
      ‖f x‖ ≤ (eLpNorm f ⊤ volume).toReal :=
    (Measure.absolutelyContinuous_of_le hGibbsLe) hfBound
  have hfMeas : AEStronglyMeasurable f (GKEK.gibbs U ε) :=
    hfVolume.aestronglyMeasurable.mono_measure hGibbsLe
  exact MemLp.of_bound hfMeas (eLpNorm f ⊤ volume).toReal hfBoundG

private theorem lionsReplacementStripMeasureEq {d : ℕ} (T : ℝ) :
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
      volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
  rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]

/-- The whole-space construction of the Cauchy solution. The proof combines whole-space existence,
the maximum principle, and the common representative. -/
theorem lionsReplacement {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ) :
    ∃ u : ℝ → Phase d → ℝ,
      GKEK.Internal.Cauchy.LionsFiniteStripOutput U γ ε T f g κ u := by
  have hf : MemLp f 2 (GKEK.gibbs U ε) :=
    lionsReplacementInitialMemLp hd U ε hε hLip hU0 hConf f
      hdata.1
  let ν : Measure (ℝ × Phase d) :=
    volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ρ : Phase d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))
  let w : ℝ × Phase d → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U z.2 / ε))
  let Dsp : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  have hνeq : (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) = ν :=
    lionsReplacementStripMeasureEq T
  have hgLeb : MemLp g ⊤ ν := by
    simpa [ν, Dsp, GKEK.EssentiallyBoundedOn] using hdata.2.1
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsReplacementGibbsLeVolume U ε hε hU0
  have hμle : μ ≤ ν := by
    calc
      μ ≤ (volume.restrict (Ioo 0 T)).prod volume := Measure.prod_mono le_rfl hGibbsLe
      _ = ν := hνeq
  letI instCauchyReplacementGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using
      (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  letI instCauchyReplacementTimeFinite : IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := T)
  letI instCauchyReplacementStripFinite : IsFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  have hgμTop : MemLp g ⊤ μ := MemLp.mono_measure hμle hgLeb
  have hg : MemLp g 2 μ := hgμTop.mono_exponent (by norm_num)
  have hκ : EssentiallyBoundedOn volume Set.univ κ := hdata.2.2.1
  have hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x := hdata.2.2.2
  obtain ⟨u, hgraph, hweak⟩ :=
    lionsExistence hd U γ ε T hγ hε hT hLip hU0 hConf f g κ hf hg hκ hκnonneg
  have hbound := (lionsBounds hd U γ ε T hγ hε hT hLip hU0 hConf
    f g κ u hdata hgraph hweak).1
  obtain ⟨uRep, hRepAE, htrace, hMem, hcont, hRepBound, hStrong⟩ :=
    lionsRepresentative hd U γ ε T hγ hε hT hLip hU0 hConf
      f g κ u hdata hgraph hweak
  have hRepAEuncurry : Function.uncurry uRep =ᵐ[ν] Function.uncurry u := by
    filter_upwards [hRepAE] with z hz
    exact hz
  have hRepAEμ : Function.uncurry uRep =ᵐ[μ] Function.uncurry u :=
    ae_mono hμle hRepAEuncurry
  have hgraphRep : GKEK.KineticCauchyGraphSpace U ε T uRep := by
    rcases hgraph with ⟨gradWitness, hu, hGradMem, hgrad⟩
    have hMemRep : MemLp (Function.uncurry uRep) 2 μ :=
      (memLp_congr_ae hRepAEμ).2 hu
    have hLocRep : GKEK.LocallyMemLpOn volume Dsp (Function.uncurry uRep) := by
      intro K hKcompact hKsub
      have hEqK : Function.uncurry uRep =ᵐ[volume.restrict K]
          Function.uncurry u :=
        ae_mono (Measure.restrict_mono_set volume hKsub) hRepAEuncurry
      exact (memLp_congr_ae hEqK).2 (hgrad.2.2.1 K hKcompact hKsub)
    have hgradRep : GKEK.HasWeakMomentumGradientSpacetimeOn Dsp
        (Function.uncurry uRep) gradWitness := by
      refine ⟨hgrad.1, hgrad.2.1, hLocRep, hgrad.2.2.2.1, ?_⟩
      intro φ hφ hφsupport i
      have hleft :
          (∫ z in Dsp, Function.uncurry uRep z *
            GKEK.spacetimeMomentumPartial φ i z ∂volume) =
          ∫ z in Dsp, Function.uncurry u z *
            GKEK.spacetimeMomentumPartial φ i z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hRepAEuncurry] with z hz
        rw [hz]
      calc
        _ = ∫ z in Dsp, Function.uncurry u z *
            GKEK.spacetimeMomentumPartial φ i z ∂volume := hleft
        _ = -∫ z in Dsp, (gradWitness z) i * φ z ∂volume :=
          hgrad.2.2.2.2 φ hφ hφsupport i
    exact ⟨gradWitness, hMemRep, hGradMem, hgradRep⟩
  have hweakRep : GKEK.LionsWeakForm U γ ε T f g κ uRep := by
    unfold GKEK.LionsWeakForm GKEK.KineticCauchyWeakForm at hweak ⊢
    intro ψ hψ
    have hpairEq :
        (∫ t in Ioo 0 T, ∫ x,
          uRep t x * (-GKEK.dT ψ (t, x)
            - GKEK.gibbsAdjointTestOperator .forward U γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume) =
        ∫ t in Ioo 0 T, ∫ x,
          u t x * (-GKEK.dT ψ (t, x)
            - GKEK.gibbsAdjointTestOperator .forward U γ ε ψ (t, x)
            + κ x * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
      apply integral_congr_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hRepAEμ] with t ht
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      change uRep t x = u t x at hx
      rw [hx]
    rw [hpairEq]
    exact hweak ψ hψ
  let Dclosed : Set (ℝ × Phase d) := Icc 0 T ×ˢ (Set.univ : Set (Phase d))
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
  have hρMeas : Measurable ρ := by
    have hρ : Continuous (fun x : Phase d =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
      exact ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (hhamcont.neg.div_const ε))
    simpa [ρ] using hρ.measurable
  have hweightMeas : Measurable w := by
    change Measurable ((fun x : Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ∘ Prod.snd)
    exact hρMeas.comp measurable_snd
  have hweightPos : ∀ z : ℝ × Phase d, w z ≠ 0 := by
    intro z
    dsimp [w]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  have hμDensity : μ = ν.withDensity w := by
    dsimp [μ, ν, w, Dsp]
    rw [GKEK.gibbs, MeasureTheory.prod_withDensity_right hρMeas]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hνac : ν ≪ μ := by
    rw [hμDensity]
    exact MeasureTheory.withDensity_absolutelyContinuous' hweightMeas.aemeasurable
      (ae_of_all _ hweightPos)
  rcases hgraph with ⟨gradWitness, hu, hGradMem, hgrad⟩
  have huMeas : AEStronglyMeasurable (Function.uncurry u) ν :=
    hu.aestronglyMeasurable.mono_ac hνac
  have hRepMeas : AEStronglyMeasurable (Function.uncurry uRep) ν :=
    huMeas.congr hRepAEuncurry.symm
  have hRepConst : ∀ᵐ z ∂ν,
      ‖Function.uncurry uRep z‖ ≤ (eLpNorm f ⊤ volume).toReal +
        T * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
    have htime : ∀ᵐ z ∂ν, z.1 ∈ Ioo 0 T := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with z hz
      exact hz.1
    have hbound' : ∀ᵐ z ∂ν, |u z.1 z.2| ≤
        (eLpNorm f ⊤ volume).toReal +
          z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
      simpa [ν, Dsp] using hbound
    have hM : 0 ≤ (eLpNorm f ⊤ volume).toReal := ENNReal.toReal_nonneg
    have hS : 0 ≤ (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal :=
      ENNReal.toReal_nonneg
    filter_upwards [hRepAEuncurry, hbound', htime] with z hrep huBound hztime
    rw [hrep]
    have htimeLe : z.1 ≤ T := le_of_lt hztime.2
    have hcoef := mul_nonneg hS (sub_nonneg.mpr htimeLe)
    have hle : (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal ≤
        (eLpNorm f ⊤ volume).toReal +
          T * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
      nlinarith
    change ‖u z.1 z.2‖ ≤ _
    rw [Real.norm_eq_abs]
    exact le_trans huBound hle
  have hRepMemTop : MemLp (Function.uncurry uRep) ⊤ ν :=
    memLp_top_of_bound hRepMeas _ hRepConst
  have htimeAE : Icc (0 : ℝ) T =ᵐ[volume] Ioo 0 T :=
    (Ioo_ae_eq_Icc (μ := volume) (a := (0 : ℝ)) (b := T)).symm
  have hDae : Dclosed =ᵐ[volume] Dsp := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq htimeAE (ae_of_all _ fun _ => Iff.rfl)
  have hrestrict : volume.restrict Dclosed = ν := by
    rw [Measure.restrict_congr_set hDae]
  have hbounded : EssentiallyBoundedOn volume Dclosed (Function.uncurry uRep) := by
    change MemLp (Function.uncurry uRep) ⊤ (volume.restrict Dclosed)
    rw [hrestrict]
    exact hRepMemTop
  have hweakCont : WeaklyContinuousL2OnStrip U ε T uRep := ⟨hMem, hcont⟩
  exact ⟨uRep, ⟨hweakRep, hbounded, hgraphRep, hweakCont, htrace, hRepBound, hStrong⟩⟩

end GKEK.Internal.Cauchy
