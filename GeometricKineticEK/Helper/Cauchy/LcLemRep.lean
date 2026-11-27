/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemRepInitialStrongLimit

/-! # Weakly continuous representative for Lions' equation -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem lionsRepresentativeGibbsLeVolume {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x : Phase d =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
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
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

/-- The weakly continuous representative with strong initial trace, with. -/
theorem lionsRepresentative {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    ∃ uRep : ℝ → Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uRep z.1 z.2 = u z.1 z.2) ∧
      uRep 0 =ᵐ[GKEK.gibbs U ε] f ∧
      (∀ t, t ∈ Icc 0 T → MemLp (uRep t) 2 (GKEK.gibbs U ε)) ∧
      (∀ ψ : Lp ℝ 2 (GKEK.gibbs U ε),
        ContinuousOn (fun t : ℝ =>
          ∫ x, ψ x * uRep t x ∂GKEK.gibbs U ε) (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂GKEK.gibbs U ε,
        |uRep t x| ≤ (eLpNorm f ⊤ volume).toReal +
          t * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
      Tendsto (fun t : ℝ =>
        eLpNorm (fun x => uRep t x - f x) 2 (GKEK.gibbs U ε))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  let M : ℝ := (eLpNorm f ⊤ volume).toReal
  let S : ℝ := (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal
  obtain ⟨D, hDcountable, hDtests, hDdense, m, hmLip, hm0,
      S₀, hSsub, hSfull, _G, _hGmem, _hGweak, _hpairAE, hSdata, _henergy⟩ :=
    lionsDenseTestPairings hd U γ ε T hγ hε hT hLip hU0 hConf
      u f g κ hdata hgraph hweak
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hbound : ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      |u z.1 z.2| ≤ M + z.1 * S := by
    simpa [M, S] using
      (lionsBounds hd U γ ε T hγ hε hT hLip hU0 hConf
        f g κ u hdata hgraph hweak).1
  have hSactual : ∀ t ∈ S₀, MemLp (u t) 2 (GKEK.gibbs U ε) :=
    fun t ht => (hSdata t ht).1
  have hpair : ∀ t : ℝ, t ∈ S₀ → ∀ φ : Phase d → ℝ, φ ∈ D →
      m φ t = ∫ x, u t x * φ x ∂GKEK.gibbs U ε :=
    fun t ht φ hφ => (hSdata t ht).2.1 φ hφ
  have hSbound : ∀ t : ℝ, t ∈ S₀ →
      ∀ᵐ x ∂GKEK.gibbs U ε, |u t x| ≤ M + t * S := by
    intro t ht
    simpa [M, S] using (hSdata t ht).2.2
  obtain ⟨uRep, hRepAE, htrace, hMem, hcont, _hseq, hRepBound, _hSrep⟩ :=
    lionsAllTimeWeakRepresentative U γ ε T hγ hε hT hLip hU0 hConf
      u f g κ hdata hweak M S hM hS hbound D hDcountable hDtests hDdense
      m S₀ hSsub hSfull hSactual
      (fun φ hφ => hmLip φ (hDtests φ hφ))
      (fun φ hφ => hm0 φ (hDtests φ hφ)) hpair hSbound
  let Dsp : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hRepAEuncurry : Function.uncurry uRep =ᵐ[volume.restrict Dsp]
      Function.uncurry u := by
    filter_upwards [hRepAE] with z hz
    exact hz
  have hGibbsLe : GKEK.gibbs U ε ≤ volume :=
    lionsRepresentativeGibbsLeVolume U ε hε hU0
  have hGibbsMass : GKEK.gibbsTotalMass U ε < ⊤ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  letI instCauchyLionsRepresentativeGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hGibbsMass
  have hProdVol : (volume.restrict (Ioo 0 T)).prod volume = volume.restrict Dsp := by
    dsimp [Dsp]
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hμle : μ ≤ volume.restrict Dsp := by
    calc
      μ ≤ (volume.restrict (Ioo 0 T)).prod volume :=
        Measure.prod_mono le_rfl hGibbsLe
      _ = volume.restrict Dsp := hProdVol
  have hRepAEμ : Function.uncurry uRep =ᵐ[μ] Function.uncurry u :=
    ae_mono hμle hRepAEuncurry
  have hRepAEsections : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      ∀ᵐ x ∂GKEK.gibbs U ε, uRep t x = u t x := by
    simpa only [Function.uncurry_apply_pair] using
      (Measure.ae_ae_of_ae_prod hRepAEμ)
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
      filter_upwards [hRepAEsections] with t ht
      apply integral_congr_ae
      filter_upwards [ht] with x hx
      rw [hx]
    rw [hpairEq]
    exact hweak ψ hψ
  have hweakCont : GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T uRep :=
    ⟨hMem, hcont⟩
  have hRepSpaceBound : ∀ᵐ z ∂(volume.restrict Dsp),
      |uRep z.1 z.2| ≤ M + z.1 * S := by
    filter_upwards [hbound, hRepAE] with z hz hEq
    rw [hEq]
    exact hz
  have hRepBound' : ∀ᵐ z ∂(volume.restrict Dsp),
      |uRep z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal := by
    simpa [M, S, Dsp] using hRepSpaceBound
  have hStrong := lionsInitialStrongLimit hd U γ ε T hγ hε hT hLip hU0 hConf
    f g κ uRep hdata hweakRep hgraphRep hweakCont htrace hRepBound'
  refine ⟨uRep, hRepAE, htrace, hMem, hcont, ?_, hStrong.2⟩
  intro t ht
  simpa [M, S] using hRepBound t ht

end GKEK.Internal.Cauchy
