/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutatorBound
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation

/-!
# Phase mollification commutators
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Convolution Pointwise

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
private theorem commutatorLemma_constantSpacetimeLocallyMemLp {d : ℕ}
    (I : Set ℝ) (D : Set (Phase d))
    (w₀ : Phase d → ℝ) (hw₀ : LocallyMemLpOn volume D w₀) :
    LocallyMemLpOn (volume.prod volume) (I ×ˢ D)
      (fun z : ℝ × Phase d => w₀ z.2) := by
  intro K hK hKID
  let Kt : Set ℝ := Prod.fst '' K
  let Kx : Set (Phase d) := Prod.snd '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  have hKx : IsCompact Kx := hK.image continuous_snd
  have hKxD : Kx ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKID hz).2
  have hLp : MemLp w₀ (2 : ℝ≥0∞) (volume.restrict Kx) := hw₀ Kx hKx hKxD
  letI instCommutatorLemmaKtFinite : IsFiniteMeasure (volume.restrict Kt) :=
    ⟨by simpa using hKt.measure_lt_top⟩
  have hProduct : MemLp (fun z : ℝ × Phase d => w₀ z.2) (2 : ℝ≥0∞)
      ((volume.restrict Kt).prod (volume.restrict Kx)) :=
    hLp.comp_snd (volume.restrict Kt)
  have hKsubset : K ⊆ Kt ×ˢ Kx := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, ⟨z, hz, rfl⟩⟩
  have hrect : (volume.restrict Kt).prod (volume.restrict Kx) =
      (volume.prod volume).restrict (Kt ×ˢ Kx) := by
    rw [← Measure.prod_restrict]
  have hmeasure : (volume.prod volume).restrict K ≤
      (volume.restrict Kt).prod (volume.restrict Kx) := by
    calc
      (volume.prod volume).restrict K ≤
          (volume.prod volume).restrict (Kt ×ˢ Kx) :=
        Measure.restrict_mono_set (μ := volume.prod volume) hKsubset
      _ = (volume.restrict Kt).prod (volume.restrict Kx) := hrect.symm
  exact hProduct.mono_measure hmeasure

private theorem commutatorLemma_eLpNorm_spacetimeLift {d : ℕ}
    (J : Set ℝ) (K : Set (Phase d))
    (hJmass : (volume.restrict J) Set.univ = 1)
    (f : Phase d → ℝ) (hf : AEStronglyMeasurable f (volume.restrict K)) :
    eLpNorm (fun z : ℝ × Phase d => f z.2) (2 : ℝ≥0∞)
        ((volume.restrict J).prod (volume.restrict K)) =
      eLpNorm f (2 : ℝ≥0∞) (volume.restrict K) := by
  have hprod : AEStronglyMeasurable (fun z : ℝ × Phase d => f z.2)
      ((volume.restrict J).prod (volume.restrict K)) :=
    hf.comp_snd
  have hlin : (∫⁻ z : ℝ × Phase d, ‖f z.2‖ₑ ^ (2 : ℝ) ∂
      (volume.restrict J).prod (volume.restrict K)) =
      (volume.restrict J) Set.univ *
        ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume.restrict K) := by
    simpa using (lintegral_prod_mul (μ := volume.restrict J)
      (ν := volume.restrict K) (f := fun _ : ℝ => (1 : ℝ≥0∞))
      (g := fun x : Phase d => ‖f x‖ₑ ^ (2 : ℝ)) aemeasurable_const
      (hf.eNorm.pow_const (2 : ℝ)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hprod,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf]
  simp only [ENNReal.toReal_ofNat]
  rw [hlin, hJmass]
  norm_num

private theorem commutatorLemma_stationaryLocalL2 {d : ℕ}
    (U : Pos d → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (direction : GKEK.KineticOperatorDirection) (D : Set (Phase d))
    (hD : IsOpen D) (hUD : LocallyLipschitzOn (GKEK.projQ D) U)
    (w₀ : Phase d → ℝ) (hw₀ : LocallyMemLpOn volume D w₀)
    (K : Set (Phase d)) (hK : IsCompact K) (hKD : K ⊆ D)
    (δseq : ℕ → {δ : ℝ // 0 < δ})
    (hδseq : Tendsto (fun n => (δseq n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun x => commutator (fun z : ℝ × Phase d => w₀ z.2)
        direction γ φ (δseq n) 0 x) 2 (volume.restrict K)) atTop (𝓝 0) ∧
    Tendsto (fun n => eLpNorm
      (fun x => ‖forceCommutator U φ (δseq n)
        (fun z : ℝ × Phase d => w₀ z.2) 0 x‖) 2 (volume.restrict K)) atTop (𝓝 0) := by
  let J : Set ℝ := Set.Icc (0 : ℝ) 1
  let Kst : Set (ℝ × Phase d) := J ×ˢ K
  let Ω : Set (ℝ × Phase d) := Set.univ ×ˢ D
  let w : ℝ × Phase d → ℝ := fun z => w₀ z.2
  have hJcompact : IsCompact J := isCompact_Icc
  have hJmass : (volume.restrict J) Set.univ = 1 := by
    simp [J]
  have hJne : (volume.restrict J) ≠ 0 := by
    intro hzero
    have : (volume.restrict J) Set.univ = 0 := by rw [hzero]; simp
    rw [hJmass] at this
    norm_num at this
  have hKst : IsCompact Kst := hJcompact.prod hK
  have hKstΩ : Kst ⊆ Ω := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    exact ⟨Set.mem_univ t, hKD hx⟩
  have hwLoc : LocallyMemLpOn (volume.prod volume) Ω w := by
    simpa [Ω, w] using
      (commutatorLemma_constantSpacetimeLocallyMemLp Set.univ D w₀ hw₀)
  have hproj : GKEK.projQ (Prod.snd '' Ω) ⊆ GKEK.projQ D := by
    intro q hq
    rcases hq with ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hz, rfl⟩
    exact ⟨z.2, hz.2, rfl⟩
  have hUD' : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' Ω)) U :=
    hUD.mono hproj
  have hsmall := kineticForceCommutatorOn U φ hφ direction γ hγ Ω
    (isOpen_univ.prod hD) hUD' w hwLoc Kst hKst hKstΩ
  have hrestrict : (volume.restrict J).prod (volume.restrict K) =
      (volume : Measure (ℝ × Phase d)).restrict Kst := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
  apply And.intro
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro a ha
      let η : ℝ≥0∞ := min a 1
      have hη : 0 < η := lt_min ha (by norm_num)
      obtain ⟨δ₀, hδ₀, hδsmall⟩ := hsmall η hη
      have hδevent : ∀ᶠ n in atTop, (δseq n).1 < δ₀ :=
        hδseq.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hδevent] with n hn
      have hdata := hδsmall (δseq n) hn
      let f : Phase d → ℝ := fun x =>
        commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ (δseq n) 0 x
      let fst : ℝ × Phase d → ℝ := fun z =>
        commutator w direction γ φ (δseq n) z.1 z.2
      have hfBound : eLpNorm fst 2 ((volume.restrict J).prod (volume.restrict K)) < η := by
        have hbound := hdata.2.1
        rw [← hrestrict] at hbound
        simpa [fst, w, f, commutator] using hbound
      have hfstAEStrong : AEStronglyMeasurable fst
          ((volume.restrict J).prod (volume.restrict K)) :=
        aestronglyMeasurable_of_eLpNorm_ne_top (p := (2 : ℝ≥0∞))
          (ne_of_lt (lt_trans hfBound (by
            have hηtop : η < (∞ : ℝ≥0∞) :=
              lt_of_le_of_lt (min_le_right _ _) (by simp)
            exact hηtop)))
      have hfAEStrong : AEStronglyMeasurable f (volume.restrict K) := by
        apply (AEStronglyMeasurable.comp_snd_iff
          (μ := volume.restrict J) (ν := volume.restrict K) hJne).mp
        simpa [fst, w, f, commutator] using hfstAEStrong
      have hnorm := commutatorLemma_eLpNorm_spacetimeLift J K hJmass f hfAEStrong
      have hnorm' : eLpNorm f 2 (volume.restrict K) < η := by
        rw [← hnorm]
        exact hfBound
      simpa [f, η] using hnorm'.trans_le (min_le_left _ _)
  · apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro a ha
      let η : ℝ≥0∞ := min a 1
      have hη : 0 < η := lt_min ha (by norm_num)
      obtain ⟨δ₀, hδ₀, hδsmall⟩ := hsmall η hη
      have hδevent : ∀ᶠ n in atTop, (δseq n).1 < δ₀ :=
        hδseq.eventually (Iio_mem_nhds hδ₀)
      filter_upwards [hδevent] with n hn
      have hdata := hδsmall (δseq n) hn
      let f : Phase d → Pos d := fun x =>
        forceCommutator U φ (δseq n) (fun z : ℝ × Phase d => w₀ z.2) 0 x
      let fst : ℝ × Phase d → Pos d := fun z =>
        forceCommutator U φ (δseq n) w z.1 z.2
      have hfBound : eLpNorm fst 2 ((volume.restrict J).prod (volume.restrict K)) < η := by
        have hbound := hdata.2.2
        rw [← hrestrict] at hbound
        simpa [fst, w, f, forceCommutator, spacetimePhaseMollify, phaseMollify] using hbound
      have hfstAEStrong : AEStronglyMeasurable fst
          ((volume.restrict J).prod (volume.restrict K)) :=
        aestronglyMeasurable_of_eLpNorm_ne_top (p := (2 : ℝ≥0∞))
          (ne_of_lt (lt_trans hfBound (by
            have hηtop : η < (∞ : ℝ≥0∞) :=
              lt_of_le_of_lt (min_le_right _ _) (by simp)
            exact hηtop)))
      have hfAEStrong : AEStronglyMeasurable f (volume.restrict K) := by
        apply (AEStronglyMeasurable.comp_snd_iff
          (μ := volume.restrict J) (ν := volume.restrict K) hJne).mp
        simpa [fst, w, f, forceCommutator, spacetimePhaseMollify, phaseMollify] using
          hfstAEStrong
      have hnorm := commutatorLemma_eLpNorm_spacetimeLift J K hJmass
        (fun x => ‖f x‖) (continuous_norm.comp_aestronglyMeasurable hfAEStrong)
      have hnormProd := eLpNorm_norm (p := (2 : ℝ≥0∞)) fst hfstAEStrong
      have hnormBound : eLpNorm (fun z => ‖fst z‖) 2
          ((volume.restrict J).prod (volume.restrict K)) < η := by
        rw [hnormProd]
        exact hfBound
      have hnorm' : eLpNorm (fun x => ‖f x‖) 2 (volume.restrict K) < η := by
        rw [← hnorm]
        simpa [fst, f, w, forceCommutator, spacetimePhaseMollify, phaseMollify] using hnormBound
      simpa [f, η] using hnorm'.trans_le (min_le_left _ _)

set_option linter.style.longLine false

/-- Lemma (ca:lem:commutator), covering the phase mollification commutator estimates and identities.
-/
theorem commutatorLemma {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 < γ) (φ : Phase d →
  ℝ) (hφ : IsPhaseMollifier φ) : ∃ C₀ : ℝ, 0 ≤ C₀ ∧
  (∀ direction : GKEK.KineticOperatorDirection, (∀ δ : {δ : ℝ // 0 < δ}, (∫ y, commutatorKernel direction γ φ δ y ∂volume = 0) ∧
  tsupport (commutatorKernel direction γ φ δ) ⊆ Metric.closedBall 0 δ.1 ∧
  ∫ y, |commutatorKernel direction γ φ δ y| ∂volume ≤ C₀)) ∧
  (∀ (U : Pos d →
  ℝ) (ε : ℝ), 0 < ε →
  ∀ direction : GKEK.KineticOperatorDirection, ((∀ I : Set ℝ, IsOpen I →
  ∀ D : Set (Phase d), IsOpen D →
  LocallyLipschitzOn (GKEK.projQ D) U →
  ∀ w s : ℝ × Phase d →
  ℝ, LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w →
  LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume) →
  ∀ δ : {δ : ℝ // 0 < δ}, ∀ _hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
  tsupport ψ ⊆ I ×ˢ D →
  GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w ψ = ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume), ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
  tsupport ψ ⊆ I ×ˢ phaseδInterior D δ.1 →
  GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε (fun z => spacetimePhaseMollify φ δ w z.1 z.2) ψ = ∫ z in I ×ˢ D, (spacetimePhaseMollify φ δ s z.1 z.2 - commutator w direction γ φ δ z.1 z.2) * ψ z ∂(volume.prod volume) - (if direction = .forward then 1 else -1) * ∫ z in I ×ˢ D, inner ℝ (forceCommutator U φ δ w z.1 z.2) (gradP ψ z) ∂(volume.prod volume)) ∧
  (∀ θ : ℝ →
  ℝ, ContDiff ℝ ∞ θ →
  HasCompactSupport θ →
  ∀ I : Set ℝ, IsOpen I →
  ∀ D : Set (Phase d), IsOpen D →
  LocallyLipschitzOn (GKEK.projQ D) U →
  ∀ w s : ℝ × Phase d →
  ℝ, LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w →
  LocallyIntegrableOn s (I ×ˢ D) (volume.prod volume) →
  ∀ δ : {δ : ℝ // 0 < δ}, ∀ _hEq : ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
  tsupport ψ ⊆ I ×ˢ D →
  GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε w ψ = ∫ z in I ×ˢ D, s z * ψ z ∂(volume.prod volume), ∀ J : Set ℝ, IsCompact J →
  J ⊆ I →
  (∀ t ∈ J, ∀ a ∈ tsupport θ, t - a ∈ I) →
  ∀ ψ, GKEK.IsSmoothCompactTimePhaseTest ψ →
  tsupport ψ ⊆ J ×ˢ phaseδInterior D δ.1 →
  GKEK.OrdinaryParabolicTestPairing direction (I ×ˢ D) U γ ε (fun z => spacetimeTimeMollify θ (fun y => spacetimePhaseMollify φ δ w y.1 y.2) z.1 z.2) ψ = ∫ z in I ×ˢ D, spacetimeTimeMollify θ (fun y => spacetimePhaseMollify φ δ s y.1 y.2 - commutator w direction γ φ δ y.1 y.2) z.1 z.2 * ψ z ∂(volume.prod volume) - (if direction = .forward then 1 else -1) * ∫ z in I ×ˢ D, inner ℝ (∫ a, θ (z.1-a) • forceCommutator U φ δ w a z.2 ∂volume) (gradP ψ z) ∂(volume.prod volume)) ∧
  (∀ I : Set ℝ, IsOpen I →
  ∀ D : Set (Phase d), IsOpen D →
  LocallyLipschitzOn (GKEK.projQ D) U →
  ∀ w₀ : Phase d →
  ℝ, ∀ σ : GKEK.SignedRadonMeasureOn D, GKEK.GibbsWeightedDistributionEquationOn direction D U γ ε w₀ σ →
  LocallyMemLpOn volume D w₀ →
  ∀ δ : {δ : ℝ // 0 < δ}, ∀ a : Phase d →
  ℝ, GKEK.IsPhaseTest a →
  tsupport a ⊆ phaseδInterior D δ.1 →
  GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ.1) U γ ε (phaseMollify φ δ w₀) a = GKEK.signedRadonPairing σ (fun y => (GKEK.gibbsDensity U ε y)⁻¹ * ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) - ∫ x, a x * commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ δ 0 x ∂volume - (if direction = .forward then 1 else -1) * ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => w₀ z.2) 0 x) (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) ∧
  (∀ D : Set (Phase d), IsOpen D →
  LocallyLipschitzOn (GKEK.projQ D) U →
  ∀ w₀ : Phase d →
  ℝ, LocallyMemLpOn volume D w₀ →
  ∀ ν : GKEK.SignedRadonMeasureOn D, (∀ ψ, GKEK.IsPhaseTest ψ →
  tsupport ψ ⊆ D →
  GKEK.OrdinaryPhaseTestPairing direction D U γ ε w₀ ψ = GKEK.signedRadonPairing ν ψ) →
  ∀ δ : {δ : ℝ // 0 < δ}, ∀ a : Phase d →
  ℝ, GKEK.IsPhaseTest a →
  tsupport a ⊆ phaseδInterior D δ.1 →
  GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ.1) U γ ε (phaseMollify φ δ w₀) a = GKEK.signedRadonPairing ν (fun y => ∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) - ∫ x, a x * commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ δ 0 x ∂volume - (if direction = .forward then 1 else -1) * ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => w₀ z.2) 0 x) (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) ∧
  (∀ D : Set (Phase d), IsOpen D →
  LocallyLipschitzOn (GKEK.projQ D) U →
  ∀ w₀ r : Phase d →
  ℝ, LocallyMemLpOn volume D w₀ →
  LocallyIntegrableOn r D volume →
  GKEK.WeakNegativeGeneratorEquationOn direction D U γ ε w₀ r →
  ∀ δ : {δ : ℝ // 0 < δ}, ∀ a : Phase d →
  ℝ, GKEK.IsPhaseTest a →
  tsupport a ⊆ phaseδInterior D δ.1 →
  GKEK.OrdinaryPhaseTestPairing direction (phaseδInterior D δ.1) U γ ε (phaseMollify φ δ w₀) a = ∫ y in D, r y * (∫ x, a x * phaseMollifier φ δ (x-y) ∂volume) ∂volume - ∫ x, a x * commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ δ 0 x ∂volume - (if direction = .forward then 1 else -1) * ∫ x, inner ℝ (forceCommutator U φ δ (fun z : ℝ × Phase d => w₀ z.2) 0 x) (GKEK.gradP (fun z => a z.2) (0,x)) ∂volume) ∧
  (∀ D : Set (Phase d), IsOpen D →
  LocallyLipschitzOn (GKEK.projQ D) U →
  ∀ w₀ : Phase d →
  ℝ, LocallyMemLpOn volume D w₀ →
  ∀ K : Set (Phase d), IsCompact K →
  K ⊆ D →
  ∀ δseq : ℕ →
  {δ : ℝ // 0 < δ}, Tendsto (fun n => (δseq n).1) atTop (𝓝 0) →
  (∀ᶠ n in atTop, ∀ x ∈ K, Metric.closedBall x (δseq n).1 ⊆ D) →
  Tendsto (fun n => eLpNorm (fun x => commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ (δseq n) 0 x) 2 (volume.restrict K)) atTop (𝓝 0) ∧
  Tendsto (fun n => eLpNorm (fun x => ‖forceCommutator U φ (δseq n) (fun z : ℝ × Phase d => w₀ z.2) 0 x‖) 2 (volume.restrict K)) atTop (𝓝 0)) ∧
  (∀ K K' : Set (Phase d), IsCompact K →
  IsCompact K' →
  K ⊆ interior K' →
  ∀ w₀ : Phase d →
  ℝ, ContinuousOn w₀ K' →
  ∀ δ : {δ : ℝ // 0 < δ}, (∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K') →
  ∀ x ∈ K, |commutator (fun z : ℝ × Phase d => w₀ z.2) direction γ φ δ 0 x| ≤ C₀ * max 0 (⨆ y ∈ K', ⨆ z ∈ K', if dist y z ≤ δ.1 then |w₀ y-w₀ z| else 0)) ∧
  (∀ I : Set ℝ, IsOpen I →
  ∀ D : Set (Phase d), IsOpen D →
  LocallyLipschitzOn (GKEK.projQ D) U →
  ∀ w : ℝ × Phase d →
  ℝ, LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w →
  ∀ K : Set (ℝ × Phase d), IsCompact K →
  K ⊆ I ×ˢ D →
  ∀ η : ℝ≥0∞, 0 < η →
  ∃ δ₀ : ℝ, 0 < δ₀ ∧
  ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
  K ⊆ I ×ˢ phaseδInterior D δ.1 ∧
  eLpNorm (fun z => commutator w direction γ φ δ z.1 z.2) 2 (volume.restrict K) < η ∧
  eLpNorm (fun z => ‖forceCommutator U φ δ w z.1 z.2‖) 2 (volume.restrict K) < η) ∧
  (∀ χ : ℝ × Phase d →
  ℝ, GKEK.IsSmoothCompactTimePhaseTest χ →
  ∀ K' : Set (ℝ × Phase d), IsCompact K' →
  tsupport χ ⊆ K' →
  ∀ Mρ : ℝ, 0 ≤ Mρ →
  ∃ C : ℝ, 0 ≤ C ∧
  ∀ U₀ : Pos d →
  ℝ, ∀ D' : Set (ℝ × Phase d), IsOpen D' →
  K' ⊆ D' →
  LocallyLipschitzOn (GKEK.projQ (Prod.snd '' D')) U₀ →
  ∀ φ₀ : Phase d →
  ℝ, IsPhaseMollifier φ₀ →
  ∀ δ : {δ : ℝ // 0 < δ}, (∀ z ∈ K', Metric.closedBall z.2 δ.1 ⊆ {x | (z.1,x) ∈ D'}) →
  ∀ a : ℝ × Phase d →
  ℝ, ∀ G : ℝ × Phase d →
  Pos d, ∀ w : ℝ × Phase d →
  ℝ, LocallyMemLpOn (volume.prod volume) D' w →
  (∀ z ∈ K', GKEK.gibbsDensity U₀ ε z.2 ≤ Mρ) →
  EssentiallyBoundedOn (volume.prod volume) K' a →
  GKEK.HasWeakMomentumGradientSpacetimeOn D' a G →
  MemLp G 2 ((volume.prod volume).restrict K') →
  let Fδ : ℝ × Phase d →
  Pos d := fun z => forceCommutator U₀ φ₀ δ w z.1 z.2; MemLp Fδ 2 ((volume.prod volume).restrict K') ∧
  MemLp (momentumDivergence Fδ) 2 ((volume.prod volume).restrict K') ∧
  (∀ᵐ t ∂volume, ∀ x : Phase d, (t,x) ∈ K' →
  ∀ i, ContDiffAt ℝ ∞ (fun p : Pos d => Fδ (t,Phase.mk x.q p) i) x.p) ∧
  ∃ Q : ℝ × Phase d →
  Pos d, GKEK.HasWeakMomentumGradientSpacetimeOn D' (fun z => χ z * a z * GKEK.gibbsDensity U₀ ε z.2) Q ∧
  (∀ᵐ z ∂((volume.prod volume).restrict K'), Q z = (χ z * GKEK.gibbsDensity U₀ ε z.2) • G z + (a z * GKEK.gibbsDensity U₀ ε z.2) • GKEK.gradP χ z - (ε⁻¹ * χ z * a z * GKEK.gibbsDensity U₀ ε z.2) • z.2.p) ∧
  MemLp Q 2 ((volume.prod volume).restrict K') ∧
  ∫ z in K', χ z * a z * GKEK.gibbsDensity U₀ ε z.2 * momentumDivergence Fδ z ∂(volume.prod volume) = -∫ z in K', inner ℝ (Fδ z) (Q z) ∂(volume.prod volume) ∧
  |∫ z in K', inner ℝ (Fδ z) (Q z) ∂(volume.prod volume)| ≤ C * (eLpNorm Fδ 2 ((volume.prod volume).restrict K')).toReal * ((eLpNorm a ⊤ ((volume.prod volume).restrict K')).toReal + (eLpNorm G 2 ((volume.prod volume).restrict K')).toReal) ∧
  (∀ _hχnonneg : ∀ z, 0 ≤ χ z, |∫ z in K', inner ℝ (Fδ z) (Q z) ∂(volume.prod volume)| ≤ (γ * ε / 2) * ∫ z in K', χ z * GKEK.gibbsDensity U₀ ε z.2 * ‖G z‖ ^ 2 ∂(volume.prod volume) + C * ((eLpNorm Fδ 2 ((volume.prod volume).restrict K')).toReal ^ 2 + (eLpNorm a ⊤ ((volume.prod volume).restrict K')).toReal * (eLpNorm Fδ 2 ((volume.prod volume).restrict K')).toReal)))) ∧
  (∀ χ₀ : Phase d →
  ℝ, GKEK.IsPhaseTest χ₀ →
  ∀ K₀ : Set (Phase d), IsCompact K₀ →
  tsupport χ₀ ⊆ K₀ →
  ∀ Mρ₀ : ℝ, 0 ≤ Mρ₀ →
  ∃ C₀ : ℝ, 0 ≤ C₀ ∧
  ∀ U₀ : Pos d →
  ℝ, ∀ D₀ : Set (Phase d), IsOpen D₀ →
  K₀ ⊆ D₀ →
  LocallyLipschitzOn (GKEK.projQ D₀) U₀ →
  ∀ φ₀ : Phase d →
  ℝ, IsPhaseMollifier φ₀ →
  ∀ δ₀ : {δ : ℝ // 0 < δ}, (∀ x ∈ K₀, Metric.closedBall x δ₀.1 ⊆ D₀) →
  ∀ a₀ : Phase d →
  ℝ, ∀ G₀ : Phase d →
  Pos d, ∀ w₀ : Phase d →
  ℝ, LocallyMemLpOn volume D₀ w₀ →
  (∀ x ∈ K₀, GKEK.gibbsDensity U₀ ε x ≤ Mρ₀) →
  EssentiallyBoundedOn volume K₀ a₀ →
  HasWeakMomentumGradientOn D₀ a₀ G₀ →
  MemLp G₀ 2 (volume.restrict K₀) →
  let F₀ : Phase d →
  Pos d := fun x => forceCommutator U₀ φ₀ δ₀ (fun z => w₀ z.2) 0 x; MemLp F₀ 2 (volume.restrict K₀) ∧
  MemLp (fun x => momentumDivergence (fun z : ℝ × Phase d => F₀ z.2) (0,x)) 2 (volume.restrict K₀) ∧
  (∀ x ∈ K₀, ∀ i, ContDiffAt ℝ ∞ (fun p : Pos d => F₀ (Phase.mk x.q p) i) x.p) ∧
  ∃ Q₀ : Phase d →
  Pos d, HasWeakMomentumGradientOn D₀ (fun x => χ₀ x * a₀ x * GKEK.gibbsDensity U₀ ε x) Q₀ ∧
  (∀ᵐ x ∂(volume.restrict K₀), Q₀ x = (χ₀ x * GKEK.gibbsDensity U₀ ε x) • G₀ x + (a₀ x * GKEK.gibbsDensity U₀ ε x) • GKEK.gradP (fun z => χ₀ z.2) (0,x) - (ε⁻¹ * χ₀ x * a₀ x * GKEK.gibbsDensity U₀ ε x) • x.p) ∧
  MemLp Q₀ 2 (volume.restrict K₀) ∧
  ∫ x in K₀, χ₀ x * a₀ x * GKEK.gibbsDensity U₀ ε x * momentumDivergence (fun z : ℝ × Phase d => F₀ z.2) (0,x) ∂volume = -∫ x in K₀, inner ℝ (F₀ x) (Q₀ x) ∂volume ∧
  |∫ x in K₀, inner ℝ (F₀ x) (Q₀ x) ∂volume| ≤ C₀ * (eLpNorm F₀ 2 (volume.restrict K₀)).toReal * ((eLpNorm a₀ ⊤ (volume.restrict K₀)).toReal + (eLpNorm G₀ 2 (volume.restrict K₀)).toReal) ∧
  (∀ _hχ₀nonneg : (∀ x : Phase d, 0 ≤ χ₀ x), |∫ x in K₀, inner ℝ (F₀ x) (Q₀ x) ∂volume| ≤ (γ * ε / 2) * ∫ x in K₀, χ₀ x * GKEK.gibbsDensity U₀ ε x * ‖G₀ x‖ ^ 2 ∂volume + C₀ * ((eLpNorm F₀ 2 (volume.restrict K₀)).toReal ^ 2 + (eLpNorm a₀ ⊤ (volume.restrict K₀)).toReal * (eLpNorm F₀ 2 (volume.restrict K₀)).toReal)))) := by
  obtain ⟨cKernel, hcKernel, hKernel⟩ :=
    kineticCommutator hd γ hγ φ hφ
  obtain ⟨cForward, hcForward, hBoundForward⟩ :=
    kineticCommutatorBound hd γ hγ .forward φ hφ
  obtain ⟨cAdjoint, hcAdjoint, hBoundAdjoint⟩ :=
    kineticCommutatorBound hd γ hγ .adjoint φ hφ
  let C₀ : ℝ := max cKernel (max cForward cAdjoint)
  have hC₀ : 0 ≤ C₀ := by
    dsimp [C₀]
    exact le_max_of_le_left hcKernel
  have hKernelC₀ : cKernel ≤ C₀ := by
    dsimp [C₀]
    exact le_max_left _ _
  have hForwardC₀ : cForward ≤ C₀ := by
    dsimp [C₀]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hAdjointC₀ : cAdjoint ≤ C₀ := by
    dsimp [C₀]
    exact (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C₀, hC₀, ?_, ?_⟩
  · intro dir δ
    rcases hKernel dir δ with ⟨hmean, hsupport, hL1, _⟩
    exact ⟨hmean, hsupport, hL1.trans hKernelC₀⟩
  · intro U ε hε dir
    refine ⟨?_, ?_⟩
    · have hMollified (δ : {δ : ℝ // 0 < δ}) :=
        kineticMollifiedEquation U γ ε hγ hε dir φ hφ δ
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro I hI D hD hUD w s hw hs δ hEq ψ hψ hψD
        exact (hMollified δ).1 I hI D hD hUD w s hw hs hEq ψ hψ hψD
      · intro θ hθ hθcompact I hI D hD hUD w s hw hs δ hEq J hJ hJI hshift ψ hψ hψD
        exact (hMollified δ).2.1 I hI D hD hUD w s hw hs hEq θ hθ hθcompact
          J hJ hJI hshift ψ hψ hψD
      · intro I _hI D hD hUD w₀ σ hEq hw₀ δ a ha haD
        exact (hMollified δ).2.2.2.2 D hD hUD w₀ σ hEq hw₀ δ a ha haD
      · intro D hD hUD w₀ hw₀ ν hEq δ a ha haD
        exact (hMollified δ).2.2.1 D hD hUD w₀ hw₀ ν hEq δ a ha haD
      · intro D hD hUD w₀ r hw₀ hr hWeak δ a ha haD
        exact (hMollified δ).2.2.2.1 D hD hUD w₀ r hw₀ hr hWeak δ a ha haD
      · intro D hD hUD w₀ hw₀ K hK hKD δseq hδseq _hcollar
        exact commutatorLemma_stationaryLocalL2 U γ hγ φ hφ dir D hD hUD
          w₀ hw₀ K hK hKD δseq hδseq
      · intro K K' hK hK' hKK' w₀ hw₀ δ hball x hx
        cases dir with
        | forward =>
            have hp := (hBoundForward w₀ K K' hK hK' hKK' hw₀).1 δ hball x hx
            have hmod : 0 ≤ max 0 (⨆ y ∈ K', ⨆ z ∈ K',
                if dist y z ≤ δ.1 then |w₀ y - w₀ z| else 0) := le_max_left _ _
            calc
              |commutator (fun z : ℝ × Phase d => w₀ z.2) .forward γ φ δ 0 x|
                  ≤ cForward * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
                    if dist y z ≤ δ.1 then |w₀ y - w₀ z| else 0) := by
                      simpa only [dist_eq_norm] using hp
              _ ≤ C₀ * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
                    if dist y z ≤ δ.1 then |w₀ y - w₀ z| else 0) :=
                      mul_le_mul_of_nonneg_right hForwardC₀ hmod
        | adjoint =>
            have hp := (hBoundAdjoint w₀ K K' hK hK' hKK' hw₀).1 δ hball x hx
            have hmod : 0 ≤ max 0 (⨆ y ∈ K', ⨆ z ∈ K',
                if dist y z ≤ δ.1 then |w₀ y - w₀ z| else 0) := le_max_left _ _
            calc
              |commutator (fun z : ℝ × Phase d => w₀ z.2) .adjoint γ φ δ 0 x|
                  ≤ cAdjoint * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
                    if dist y z ≤ δ.1 then |w₀ y - w₀ z| else 0) := by
                      simpa only [dist_eq_norm] using hp
              _ ≤ C₀ * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
                    if dist y z ≤ δ.1 then |w₀ y - w₀ z| else 0) :=
                      mul_le_mul_of_nonneg_right hAdjointC₀ hmod
      · intro I hI D hD hUD w hw K hK hKID η hη
        let Ω : Set (ℝ × Phase d) := I ×ˢ D
        have hLipΩ : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' Ω)) U := by
          apply hUD.mono
          intro q hq
          rcases hq with ⟨x, hx, rfl⟩
          rcases hx with ⟨z, hz, rfl⟩
          exact ⟨z.2, hz.2, rfl⟩
        obtain ⟨δ₀, hδ₀, hsmall⟩ := kineticForceCommutatorOn U φ hφ dir γ hγ Ω
          (hI.prod hD) hLipΩ w hw K hK hKID η hη
        refine ⟨δ₀, hδ₀, ?_⟩
        intro δ hδ
        have hdata := hsmall δ hδ
        have hinterior : K ⊆ I ×ˢ phaseδInterior D δ.1 := by
          intro z hz
          have hzID := hKID hz
          refine ⟨hzID.1, ?_⟩
          change Metric.closedBall z.2 δ.1 ⊆ D
          intro x hx
          have hxΩ := hdata.1 z hz hx
          exact hxΩ.2
        have hforceAEStrong : AEStronglyMeasurable
            (fun z : ℝ × Phase d => forceCommutator U φ δ w z.1 z.2)
            (volume.restrict K) :=
          aestronglyMeasurable_of_eLpNorm_ne_top (p := (2 : ℝ≥0∞))
            (ne_of_lt (lt_of_lt_of_le hdata.2.2 le_top))
        have hforceNormEq := eLpNorm_norm (p := (2 : ℝ≥0∞))
          (fun z : ℝ × Phase d => forceCommutator U φ δ w z.1 z.2)
          hforceAEStrong
        exact ⟨hinterior, hdata.2.1, by rw [hforceNormEq]; exact hdata.2.2⟩
      · intro χ hχ K' hK' hχK' Mρ hMρ
        exact (kineticForceEnergyError γ ε hγ hε χ hχ K' hK' hχK' Mρ hMρ).1
    · intro χ₀ hχ₀ K₀ hK₀ hχ₀K₀ Mρ₀ hMρ₀
      let χdummy : ℝ × Phase d → ℝ := fun _ => 0
      have hχdummy : GKEK.IsSmoothCompactTimePhaseTest χdummy := by
        constructor
        · exact contDiff_const
        · apply HasCompactSupport.of_support_subset_isCompact isCompact_empty
          intro z hz
          simp [χdummy] at hz
      have hχdummyK : tsupport χdummy ⊆ (∅ : Set (ℝ × Phase d)) := by
        simp [χdummy]
      exact (kineticForceEnergyError γ ε hγ hε χdummy hχdummy
        (∅ : Set (ℝ × Phase d)) isCompact_empty hχdummyK 0 (by norm_num)).2
        χ₀ hχ₀ K₀ hK₀ hχ₀K₀ Mρ₀ hMρ₀

set_option linter.style.longLine true

end GKEK.Internal.Cauchy

end
