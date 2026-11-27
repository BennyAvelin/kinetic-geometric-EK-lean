/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRuleMollifiedChain
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.LocalL1
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation.PhaseSmoothness
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule.CompactGibbsDensity

/-! # The raw mollified balance for the local chain rule -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem localChainRawGradPCongr {d : ℕ}
    (f g : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d)
    (hfg : (fun y : Phase d => f (t, y)) =ᶠ[𝓝 x]
      fun y => g (t, y)) :
    GKEK.gradP f (t, x) = GKEK.gradP g (t, x) := by
  have hcenter : Phase.mk x.q x.p = x := by
    apply WithLp.ofLp_injective
    rfl
  have hcont : Continuous (fun p : Pos d => Phase.mk x.q p) := by
    change Continuous (fun p => WithLp.toLp 2 (x.q, p))
    exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
      (continuous_const.prodMk continuous_id)
  have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    rw [← hcenter]
    exact hcont.continuousAt.tendsto
  have hp : (fun p : Pos d => f (t, Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      fun p => g (t, Phase.mk x.q p) := hfg.comp_tendsto hmap
  change gradient (fun p : Pos d => f (t, Phase.mk x.q p)) x.p = _
  exact hp.gradient_eq

set_option linter.style.haveILetI false in
/-- A step in the proof of Lemma (ca:lem:local-chain-rule): transfer the compact Gibbs-weighted
balance from the smooth mollified representative to the raw phase convolution. -/
theorem local_chain_raw_mollified_balance {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (projQ D) U)
    (K K₁ : Set (ℝ × Phase d)) (hK : IsCompact K) (hK₁ : IsCompact K₁)
    (hKK₁ : K ⊆ interior K₁) (hK₁D : K₁ ⊆ I ×ˢ D)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (hEq : ∀ ψ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ I ×ˢ D →
      OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε u ψ =
        ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume))
    (hbounded : LocallyEssentiallyBoundedOn (volume.prod volume) (I ×ˢ D) u)
    (hs : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) s)
    (hG : HasWeakMomentumGradientSpacetimeOn (I ×ˢ D) u G)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {r : ℝ // 0 < r})
    (hδ : ∀ z ∈ K₁, Metric.closedBall z.2 δ.1 ⊆ D)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψK : tsupport ψ ⊆ K) :
    let v := fun z : ℝ × Phase d => spacetimePhaseMollify φ δ u z.1 z.2
    (∫ z in K, β (v z) * (-dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z)
        ∂(volume.prod (gibbs U ε))) +
      γ * ε * (∫ z in K,
        ψ z * deriv (deriv β) (v z) * ‖gradP v z‖ ^ 2
          ∂(volume.prod (gibbs U ε))) =
    (∫ z in K,
      ψ z * deriv β (v z) *
        (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2)
        ∂(volume.prod (gibbs U ε))) -
      (if direction = .forward then 1 else -1) *
        (∫ z in K,
          inner ℝ (forceCommutator U φ δ u z.1 z.2)
            (gradP (fun y => ψ y * deriv β (v y) * gibbsDensity U ε y.2) z)
            ∂(volume.prod volume)) := by
  classical
  let v : ℝ × Phase d → ℝ := fun z => spacetimePhaseMollify φ δ u z.1 z.2
  let μL : Measure (ℝ × Phase d) := (volume.prod volume).restrict K
  let μG : Measure (ℝ × Phase d) := (volume.prod (gibbs U ε)).restrict K
  let ρ : ℝ × Phase d → ℝ≥0∞ := fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  have hKsubsetK₁ : K ⊆ K₁ := hKK₁.trans interior_subset
  have hKphase : Prod.snd '' K ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hK₁D (hKsubsetK₁ hz)).2
  have hUcont : ContinuousOn U (Phase.q '' (Prod.snd '' K)) := by
    apply (continuousOn_iff_continuous_domRestrict.mpr
      hUloc.restrict.continuous).mono
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKphase hx, rfl⟩
  have hDensity := local_chain_compact_gibbs_density U ε hε K hK hUcont
  have hMeasure : μG = μL.withDensity ρ := by
    simpa [μG, μL, ρ] using hDensity.2
  have hGibbsAC : μG ≪ μL := by
    rw [hMeasure]
    exact withDensity_absolutelyContinuous μL ρ
  have huMem : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) u := by
    intro C hC hCD
    have hCfinite : (volume.prod volume) C < ⊤ :=
      IsFiniteMeasureOnCompacts.lt_top_of_isCompact hC
    letI localChainRawMollifiedBalanceFiniteC :
        IsFiniteMeasure ((volume.prod volume).restrict C) :=
      ⟨by simpa using hCfinite⟩
    exact (hbounded C hC hCD).mono_exponent (by norm_num)
  have huLI : LocallyIntegrableOn u (I ×ˢ D) (volume.prod volume) :=
    locallyIntegrableOn_of_locallyMemLpOn (volume.prod volume) (I ×ˢ D)
      (hI.prod hD) u huMem
  obtain ⟨uδ, Dδ, hRep, hSmooth, _hTimeDerivative, _hDmem, _hEquation,
      _hPrimitive, hBalance⟩ :=
    localChainRuleMollifiedChain U γ ε hγ hε direction I D hI hD hUloc
      K K₁ hK hK₁ hKK₁ hK₁D u s G hEq hbounded hs hG hG.2.2.2.1
      φ hφ δ hδ β hβ
  have hRepK : uδ =ᵐ[μL] v := by
    have hRepAmbient : uδ =ᵐ[volume.restrict K]
        (fun z => spacetimePhaseMollify φ δ u z.1 z.2) :=
      ae_mono (Measure.restrict_mono hKsubsetK₁ le_rfl) hRep
    rw [Measure.volume_eq_prod] at hRepAmbient
    simpa [μL, v] using hRepAmbient
  have hRepInteriorAmbient : ∀ᵐ z ∂volume,
      z ∈ interior K₁ → uδ z = v z := by
    filter_upwards [(ae_restrict_iff' hK₁.measurableSet).1 hRep] with z hz hzint
    exact hz (interior_subset hzint)
  have hRepInterior : ∀ᵐ z ∂(volume.prod volume),
      z ∈ interior K₁ → uδ z = v z := by
    simpa only [Measure.volume_eq_prod] using hRepInteriorAmbient
  have hRepSlices := Measure.ae_ae_of_ae_prod hRepInterior
  have hSlice := aeLocallyIntegrableOnTimeSlice I D hI hD u huLI
  let P : Set (Phase d) := Prod.snd '' K
  let μt : Measure ℝ := volume.restrict I
  let μP : Measure (Phase d) := volume.restrict P
  have hSliceRep : ∀ᵐ t ∂μt, ∀ᵐ x ∂volume,
      (t, x) ∈ interior K₁ → uδ (t, x) = v (t, x) := by
    simpa [μt] using (ae_restrict_of_ae hRepSlices)
  have hGoodTime : ∀ᵐ t ∂μt,
      LocallyIntegrableOn (fun x => u (t, x)) D volume ∧
        ∀ᵐ x ∂volume, (t, x) ∈ interior K₁ → uδ (t, x) = v (t, x) := by
    filter_upwards [hSlice, hSliceRep] with t htSlice htRep
    exact ⟨htSlice, htRep⟩
  have hKsubIP : K ⊆ I ×ˢ P := by
    rintro z hz
    exact ⟨(hK₁D (hKsubsetK₁ hz)).1, ⟨z, hz, rfl⟩⟩
  have hμKle : μL ≤ μt.prod μP := by
    change (volume.prod volume).restrict K ≤ _
    dsimp [μt, μP]
    rw [Measure.prod_restrict]
    exact Measure.restrict_mono hKsubIP le_rfl
  have hGoodProd :=
    (Measure.quasiMeasurePreserving_fst (μ := μt) (ν := μP)).ae hGoodTime
  have hGoodK : ∀ᵐ z ∂μL,
      LocallyIntegrableOn (fun x => u (z.1, x)) D volume ∧
        ∀ᵐ x ∂volume, (z.1, x) ∈ interior K₁ → uδ (z.1, x) = v (z.1, x) :=
    ae_mono hμKle hGoodProd
  have hGradK : ∀ᵐ z ∂μL, GKEK.gradP uδ z = GKEK.gradP v z := by
    filter_upwards [hGoodK, ae_restrict_mem hK.measurableSet] with z hzGood hzK
    obtain ⟨huSlice, hEqSlice⟩ := hzGood
    let O : Set (Phase d) := (fun x => (z.1, x)) ⁻¹' interior K₁
    have hOopen : IsOpen O :=
      isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    have hzO : z.2 ∈ O := hKK₁ hzK
    have hOδ : O ⊆ phaseδInterior D δ.1 := by
      intro x hx
      exact hδ (z.1, x) (interior_subset hx)
    have hvSmooth : ContDiffOn ℝ ∞ (fun x => v (z.1, x)) O := by
      have hphase := phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ
        (fun x => u (z.1, x)) huSlice
      have hphase' : ContDiffOn ℝ ∞
          (fun x => v (z.1, x)) (phaseδInterior D δ.1) := by
        simpa [v, spacetimePhaseMollify] using hphase
      exact hphase'.mono hOδ
    have huδContinuous : ContinuousOn (fun x => uδ (z.1, x)) O :=
      (hSmooth z.1).continuous.continuousOn
    have hvContinuous : ContinuousOn (fun x => v (z.1, x)) O :=
      hvSmooth.continuousOn
    have hEqOpenAE : (fun x => uδ (z.1, x)) =ᵐ[volume.restrict O]
        (fun x => v (z.1, x)) := by
      apply (ae_restrict_iff' hOopen.measurableSet).2
      filter_upwards [hEqSlice] with x hx hxO
      exact hx hxO
    have hEqOpen := MeasureTheory.Measure.eqOn_open_of_ae_eq hEqOpenAE hOopen
      huδContinuous hvContinuous
    have hfg : (fun x => uδ (z.1, x)) =ᶠ[𝓝 z.2] fun x => v (z.1, x) := by
      filter_upwards [hOopen.mem_nhds hzO] with x hx
      exact hEqOpen hx
    exact localChainRawGradPCongr uδ v z.1 z.2 hfg
  have hTestGradK : ∀ᵐ z ∂μL,
      GKEK.gradP (fun y => ψ y * deriv β (uδ y) * gibbsDensity U ε y.2) z =
        GKEK.gradP (fun y => ψ y * deriv β (v y) * gibbsDensity U ε y.2) z := by
    filter_upwards [hGoodK, ae_restrict_mem hK.measurableSet] with z hzGood hzK
    obtain ⟨huSlice, hEqSlice⟩ := hzGood
    let O : Set (Phase d) := (fun x => (z.1, x)) ⁻¹' interior K₁
    have hOopen : IsOpen O :=
      isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    have hzO : z.2 ∈ O := hKK₁ hzK
    have hOδ : O ⊆ phaseδInterior D δ.1 := by
      intro x hx
      exact hδ (z.1, x) (interior_subset hx)
    have hvSmooth : ContDiffOn ℝ ∞ (fun x => v (z.1, x)) O := by
      have hphase := phaseMollify_contDiffOn_phaseδInterior D hD φ hφ δ
        (fun x => u (z.1, x)) huSlice
      have hphase' : ContDiffOn ℝ ∞
          (fun x => v (z.1, x)) (phaseδInterior D δ.1) := by
        simpa [v, spacetimePhaseMollify] using hphase
      exact hphase'.mono hOδ
    have huδContinuous : ContinuousOn (fun x => uδ (z.1, x)) O :=
      (hSmooth z.1).continuous.continuousOn
    have hvContinuous : ContinuousOn (fun x => v (z.1, x)) O :=
      hvSmooth.continuousOn
    have hEqOpenAE : (fun x => uδ (z.1, x)) =ᵐ[volume.restrict O]
        (fun x => v (z.1, x)) := by
      apply (ae_restrict_iff' hOopen.measurableSet).2
      filter_upwards [hEqSlice] with x hx hxO
      exact hx hxO
    have hEqOpen := MeasureTheory.Measure.eqOn_open_of_ae_eq hEqOpenAE hOopen
      huδContinuous hvContinuous
    have hfg : (fun x =>
        ψ (z.1, x) * deriv β (uδ (z.1, x)) * gibbsDensity U ε x) =ᶠ[𝓝 z.2]
        fun x => ψ (z.1, x) * deriv β (v (z.1, x)) * gibbsDensity U ε x := by
      filter_upwards [hOopen.mem_nhds hzO] with x hx
      have hpoint : uδ (z.1, x) = v (z.1, x) := hEqOpen hx
      rw [hpoint]
    exact localChainRawGradPCongr
      (fun y => ψ y * deriv β (uδ y) * gibbsDensity U ε y.2)
      (fun y => ψ y * deriv β (v y) * gibbsDensity U ε y.2) z.1 z.2 hfg
  have hRepG : uδ =ᵐ[μG] v := hGibbsAC.ae_eq hRepK
  have hGradG : (fun z => GKEK.gradP uδ z) =ᵐ[μG]
      fun z => GKEK.gradP v z := hGibbsAC.ae_eq hGradK
  have hValueLhs : (fun z => β (v z) *
      (-dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z)) =ᵐ[μG]
      fun z => β (uδ z) *
        (-dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z) := by
    filter_upwards [hRepG] with z hz
    rw [hz]
  have hValueEnergy : (fun z => ψ z * deriv (deriv β) (v z) *
      ‖GKEK.gradP v z‖ ^ 2) =ᵐ[μG]
      fun z => ψ z * deriv (deriv β) (uδ z) * ‖GKEK.gradP uδ z‖ ^ 2 := by
    filter_upwards [hRepG, hGradG] with z hz hgrad
    rw [hz, hgrad]
  have hValueSource : (fun z => ψ z * deriv β (v z) *
      (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2)) =ᵐ[μG]
      fun z => ψ z * deriv β (uδ z) *
        (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2) := by
    filter_upwards [hRepG] with z hz
    rw [hz]
  have hValueForce : (fun z => inner ℝ (forceCommutator U φ δ u z.1 z.2)
      (GKEK.gradP (fun y => ψ y * deriv β (v y) * gibbsDensity U ε y.2) z)) =ᵐ[μL]
      fun z => inner ℝ (forceCommutator U φ δ u z.1 z.2)
        (GKEK.gradP (fun y => ψ y * deriv β (uδ y) * gibbsDensity U ε y.2) z) := by
    filter_upwards [hTestGradK] with z hz
    rw [hz]
  have hBalance' := hBalance ψ hψ hψK
  calc
    (∫ z in K, β (v z) *
        (-dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z)
        ∂(volume.prod (gibbs U ε))) +
      γ * ε * (∫ z in K,
        ψ z * deriv (deriv β) (v z) * ‖GKEK.gradP v z‖ ^ 2
          ∂(volume.prod (gibbs U ε))) =
      (∫ z in K, β (uδ z) *
        (-dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z)
        ∂(volume.prod (gibbs U ε))) +
      γ * ε * (∫ z in K,
        ψ z * deriv (deriv β) (uδ z) * ‖GKEK.gradP uδ z‖ ^ 2
          ∂(volume.prod (gibbs U ε))) := by
        rw [integral_congr_ae hValueLhs, integral_congr_ae hValueEnergy]
    _ =
      (∫ z in K, ψ z * deriv β (uδ z) *
        (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2)
        ∂(volume.prod (gibbs U ε))) -
      (if direction = .forward then 1 else -1) *
        (∫ z in K, inner ℝ (forceCommutator U φ δ u z.1 z.2)
          (GKEK.gradP (fun y => ψ y * deriv β (uδ y) * gibbsDensity U ε y.2) z)
          ∂(volume.prod volume)) := hBalance'
    _ =
      (∫ z in K, ψ z * deriv β (v z) *
        (spacetimePhaseMollify φ δ s z.1 z.2 - commutator u direction γ φ δ z.1 z.2)
        ∂(volume.prod (gibbs U ε))) -
      (if direction = .forward then 1 else -1) *
        (∫ z in K, inner ℝ (forceCommutator U φ δ u z.1 z.2)
          (GKEK.gradP (fun y => ψ y * deriv β (v y) * gibbsDensity U ε y.2) z)
          ∂(volume.prod volume)) := by
        rw [integral_congr_ae hValueSource, integral_congr_ae hValueForce]

end GKEK.Internal.Cauchy

end
