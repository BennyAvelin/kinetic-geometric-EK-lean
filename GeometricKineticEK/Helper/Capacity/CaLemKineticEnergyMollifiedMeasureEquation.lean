/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticMollifiedEquation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutatorBound
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator

/-!
# Mollification of the stationary signed-measure equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff Convolution

namespace GKEK.Internal.Capacity

private theorem kineticEnergyMollifiedMeasureEquation_gibbsDensityContinuous
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hUlip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  have hexp : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : GKEK.Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact hexp.comp hham

private theorem kineticEnergyMollifiedMeasureEquation_gibbsDensity_pos
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d) :
    0 < GKEK.gibbsDensity U ε x := by
  rw [GKEK.gibbsDensity]
  exact Real.exp_pos _

set_option linter.style.haveILetI false in
private noncomputable def kineticEnergyMollifiedMeasureEquation_reweight
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (σ : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d))) :
    GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)) := by
  let w : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} → ℝ :=
    fun x => (GKEK.gibbsDensity U ε x.1)⁻¹
  let f : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} → ℝ≥0 :=
    fun x => (w x).toNNReal
  have hρ := kineticEnergyMollifiedMeasureEquation_gibbsDensityContinuous U ε hUlip
  have hρpos : ∀ x, 0 < GKEK.gibbsDensity U ε x :=
    fun x => kineticEnergyMollifiedMeasureEquation_gibbsDensity_pos U ε x
  have hρinv : Continuous (fun x : GKEK.Phase d => (GKEK.gibbsDensity U ε x)⁻¹) :=
    hρ.inv₀ fun x => (hρpos x).ne'
  have hw : Continuous w := hρinv.comp continuous_subtype_val
  have hf : Continuous f := continuous_real_toNNReal.comp hw
  refine ⟨σ.positive.withDensity (fun x => f x),
    σ.negative.withDensity (fun x => f x), ?_, ?_, ?_⟩
  · letI instCapacityKEMMPosFiniteOnCompacts : IsFiniteMeasureOnCompacts σ.positive :=
      σ.positive_regular.toIsFiniteMeasureOnCompacts
    letI instCapacityKEMMSubtypeWLC :
        WeaklyLocallyCompactSpace {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} :=
      (isClosed_univ : IsClosed (Set.univ : Set (GKEK.Phase d))).weaklyLocallyCompactSpace
    letI instCapacityKEMMSubtypeSigmaCompact :
        SigmaCompactSpace {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} :=
      (isClosed_univ : IsClosed (Set.univ : Set (GKEK.Phase d))).sigmaCompactSpace
    letI instCapacityKEMMPosLocallyFinite : IsLocallyFiniteMeasure σ.positive := inferInstance
    letI instCapacityKEMMPosWeightedLocallyFinite :
        IsLocallyFiniteMeasure (σ.positive.withDensity fun x => f x) :=
      IsLocallyFiniteMeasure.withDensity_coe (μ := σ.positive) hf
    infer_instance
  · letI instCapacityKEMMNegFiniteOnCompacts : IsFiniteMeasureOnCompacts σ.negative :=
      σ.negative_regular.toIsFiniteMeasureOnCompacts
    letI instCapacityKEMMSubtypeWLC :
        WeaklyLocallyCompactSpace {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} :=
      (isClosed_univ : IsClosed (Set.univ : Set (GKEK.Phase d))).weaklyLocallyCompactSpace
    letI instCapacityKEMMSubtypeSigmaCompact :
        SigmaCompactSpace {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} :=
      (isClosed_univ : IsClosed (Set.univ : Set (GKEK.Phase d))).sigmaCompactSpace
    letI instCapacityKEMMNegLocallyFinite : IsLocallyFiniteMeasure σ.negative := inferInstance
    letI instCapacityKEMMNegWeightedLocallyFinite :
        IsLocallyFiniteMeasure (σ.negative.withDensity fun x => f x) :=
      IsLocallyFiniteMeasure.withDensity_coe (μ := σ.negative) hf
    infer_instance
  · exact σ.mutuallySingular.mono_ac
      (withDensity_absolutelyContinuous σ.positive (fun x => f x))
      (withDensity_absolutelyContinuous σ.negative (fun x => f x))

/-- The Gibbs-weighted source reweights to a finite compactly supported signed Radon measure (the
mollified measure equation step in the proof of Lemma (ca:lem:kinetic-energy)). -/
theorem kineticEnergyMollifiedMeasureEquationReweight
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) (hUlip : LocallyLipschitz U)
    (σ : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)))
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ) :
    ∃ ν : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)),
      GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν ∧
        ∀ ψ, GKEK.IsPhaseTest ψ →
          GKEK.signedRadonPairing σ (fun x => ψ x / GKEK.gibbsDensity U ε x) =
            GKEK.signedRadonPairing ν ψ := by
  let ν := kineticEnergyMollifiedMeasureEquation_reweight U ε hUlip σ
  have hρ := kineticEnergyMollifiedMeasureEquation_gibbsDensityContinuous U ε hUlip
  have hρpos : ∀ x, 0 < GKEK.gibbsDensity U ε x :=
    fun x => kineticEnergyMollifiedMeasureEquation_gibbsDensity_pos U ε x
  have hweight : Continuous fun x : GKEK.Phase d =>
      (GKEK.gibbsDensity U ε x)⁻¹ :=
    hρ.inv₀ fun x => (hρpos x).ne'
  let w : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} → ℝ :=
    fun x => (GKEK.gibbsDensity U ε x.1)⁻¹
  let f : {x : GKEK.Phase d // x ∈ (Set.univ : Set (GKEK.Phase d))} → ℝ≥0 :=
    fun x => (w x).toNNReal
  have hf : Measurable f :=
    (continuous_real_toNNReal.comp (hweight.comp continuous_subtype_val)).measurable
  obtain ⟨K, hK, hpos, hneg⟩ := hσ
  refine ⟨ν, ?_, ?_⟩
  · refine ⟨K, hK, ?_, ?_⟩
    · change (σ.positive.withDensity
        (fun x => f x)) Kᶜ = 0
      exact (withDensity_absolutelyContinuous σ.positive (fun x => f x)) hpos
    · change (σ.negative.withDensity
        (fun x => f x)) Kᶜ = 0
      exact (withDensity_absolutelyContinuous σ.negative (fun x => f x)) hneg
  · intro ψ _hψ
    unfold GKEK.signedRadonPairing
    have hpositive :
        ∫ x, ψ x.1 ∂(σ.positive.withDensity
          (fun x => f x)) =
          ∫ x, (ψ x.1 / GKEK.gibbsDensity U ε x.1) ∂σ.positive := by
      calc
        ∫ x, ψ x.1 ∂(σ.positive.withDensity
            (fun x => f x)) = ∫ x, (f x) • ψ x.1 ∂σ.positive :=
          integral_withDensity_eq_integral_smul hf (fun x => ψ x.1)
        _ = ∫ x, (ψ x.1 / GKEK.gibbsDensity U ε x.1) ∂σ.positive := by
          apply integral_congr_ae
          filter_upwards with x
          have hposx : 0 ≤ w x := (inv_pos.mpr (hρpos x.1)).le
          change ((w x).toNNReal : ℝ) * ψ x.1 =
            ψ x.1 * (GKEK.gibbsDensity U ε x.1)⁻¹
          rw [Real.coe_toNNReal (w x) hposx]
          simp [w, mul_comm]
    have hnegative :
        ∫ x, ψ x.1 ∂(σ.negative.withDensity
          (fun x => f x)) =
          ∫ x, (ψ x.1 / GKEK.gibbsDensity U ε x.1) ∂σ.negative := by
      calc
        ∫ x, ψ x.1 ∂(σ.negative.withDensity
            (fun x => f x)) = ∫ x, (f x) • ψ x.1 ∂σ.negative :=
          integral_withDensity_eq_integral_smul hf (fun x => ψ x.1)
        _ = ∫ x, (ψ x.1 / GKEK.gibbsDensity U ε x.1) ∂σ.negative := by
          apply integral_congr_ae
          filter_upwards with x
          have hposx : 0 ≤ w x := (inv_pos.mpr (hρpos x.1)).le
          change ((w x).toNNReal : ℝ) * ψ x.1 =
            ψ x.1 * (GKEK.gibbsDensity U ε x.1)⁻¹
          rw [Real.coe_toNNReal (w x) hposx]
          simp [w, mul_comm]
    dsimp [ν, kineticEnergyMollifiedMeasureEquation_reweight]
    rw [← hpositive, ← hnegative]

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_uLocallyMemLp
    {d : ℕ} (u : GKEK.Phase d → ℝ) (hu : Continuous u) :
    GKEK.LocallyMemLpOn volume Set.univ u := by
  intro K hK hKuniv
  let f : GKEK.Phase d → ℝ := fun x => ‖u x‖
  have hfCompact : IsCompact (f '' K) := hK.image (continuous_norm.comp hu)
  obtain ⟨M, hM⟩ := hfCompact.bddAbove
  have hfBound : ∀ᵐ x ∂(volume.restrict K), ‖u x‖ ≤ max 0 M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hxM : f x ≤ M := hM ⟨x, hx, rfl⟩
    dsimp [f] at hxM
    exact hxM.trans (le_max_right _ _)
  letI instCapacityKEMMUFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound hu.aestronglyMeasurable.restrict (max 0 M) hfBound

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_uLocallyIntegrable
    {d : ℕ} (u : GKEK.Phase d → ℝ) (hu : Continuous u) :
    LocallyIntegrableOn u (Set.univ : Set (GKEK.Phase d)) volume := by
  rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
  intro K hKuniv hK
  letI instCapacityKEMMUFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (kineticEnergyMollifiedMeasureEquation_uLocallyMemLp u hu K hK hKuniv).integrable
    (by norm_num)

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_stationaryLocallyMemLp
    {d : ℕ} (u : GKEK.Phase d → ℝ) (hu : Continuous u) :
    GKEK.LocallyMemLpOn (volume.prod volume) (Set.univ ×ˢ Set.univ)
      (fun z : ℝ × GKEK.Phase d => u z.2) := by
  intro K hK hKuniv
  let f : ℝ × GKEK.Phase d → ℝ := fun z => ‖u z.2‖
  have hfcont : Continuous f :=
    continuous_norm.comp (hu.comp continuous_snd)
  have hfCompact : IsCompact (f '' K) := hK.image hfcont
  obtain ⟨M, hM⟩ := hfCompact.bddAbove
  have hfBound : ∀ᵐ z ∂((volume.prod volume).restrict K),
      ‖u z.2‖ ≤ max 0 M := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    have hzM : f z ≤ M := hM ⟨z, hz, rfl⟩
    exact hzM.trans (le_max_right _ _)
  letI instCapacityKEMMStationaryFinite :
      IsFiniteMeasure ((volume.prod volume).restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact MemLp.of_bound (hu.comp continuous_snd).aestronglyMeasurable.restrict
    (max 0 M) hfBound

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_jordanConvolutionSmooth
    {d : ℕ} (ν : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)))
    (hν : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν)
    (k : GKEK.Phase d → ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) -
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative)) := by
  have hνoriginal := hν
  obtain ⟨K, hK, hpositive, hnegative⟩ := hν
  let μpos : Measure (GKEK.Phase d) := ν.positive.map Subtype.val
  let μneg : Measure (GKEK.Phase d) := ν.negative.map Subtype.val
  let Kval : Set (GKEK.Phase d) := Subtype.val '' K
  have hKval : IsCompact Kval := hK.image continuous_subtype_val
  have hKvalMeas : MeasurableSet Kval := hKval.isClosed.measurableSet
  have hμposK : μpos Kvalᶜ = 0 := by
    change (ν.positive.map Subtype.val) Kvalᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hKvalMeas.compl]
    rw [Set.preimage_compl, Set.preimage_image_eq K Subtype.val_injective]
    exact hpositive
  have hμnegK : μneg Kvalᶜ = 0 := by
    change (ν.negative.map Subtype.val) Kvalᶜ = 0
    rw [Measure.map_apply continuous_subtype_val.measurable hKvalMeas.compl]
    rw [Set.preimage_compl, Set.preimage_image_eq K Subtype.val_injective]
    exact hnegative
  have hkernel : ContDiff ℝ ∞
      (Function.uncurry fun x : GKEK.Phase d =>
        fun y : GKEK.Phase d => k (x-y)) := by
    have harg : ContDiff ℝ ∞
        (Function.uncurry fun x : GKEK.Phase d =>
          fun y : GKEK.Phase d => x-y) := by
      fun_prop
    exact hk.comp harg
  have hposfin := GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top
    ν hνoriginal |>.1
  have hnegfin := GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top
    ν hνoriginal |>.2
  letI instCapacityKEMMPosFinite : IsFiniteMeasure ν.positive := ⟨hposfin⟩
  letI instCapacityKEMMNegFinite : IsFiniteMeasure ν.negative := ⟨hnegfin⟩
  letI instCapacityKEMMPosMapFinite : IsFiniteMeasure μpos :=
    Measure.isFiniteMeasure_map ν.positive Subtype.val
  letI instCapacityKEMMNegMapFinite : IsFiniteMeasure μneg :=
    Measure.isFiniteMeasure_map ν.negative Subtype.val
  have hposae : ∀ᵐ y ∂μpos, y ∈ Kval := by
    rw [ae_iff]
    exact hμposK
  have hnegae : ∀ᵐ y ∂μneg, y ∈ Kval := by
    rw [ae_iff]
    exact hμnegK
  have hposSmooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      ∫ y in Kval, k (x-y) ∂μpos) :=
    ContDiff.parametric_integral hKval subset_rfl (measure_lt_top μpos Kval).ne hkernel
  have hnegSmooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      ∫ y in Kval, k (x-y) ∂μneg) :=
    ContDiff.parametric_integral hKval subset_rfl (measure_lt_top μneg Kval).ne hkernel
  have hfx (x : GKEK.Phase d) : Continuous (fun y : GKEK.Phase d => k (x-y)) :=
    hk.continuous.comp (by fun_prop)
  have hposEq (x : GKEK.Phase d) :
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) =
        ∫ y in Kval, k (x-y) ∂μpos := by
    calc
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) =
          ∫ y : GKEK.Phase d, k (x-y) ∂μpos := by
        symm
        exact integral_map continuous_subtype_val.measurable.aemeasurable
          (hfx x).aestronglyMeasurable
      _ = ∫ y in Kval, k (x-y) ∂μpos := integral_eq_setIntegral hposae _
  have hnegEq (x : GKEK.Phase d) :
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative) =
        ∫ y in Kval, k (x-y) ∂μneg := by
    calc
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative) =
          ∫ y : GKEK.Phase d, k (x-y) ∂μneg := by
        symm
        exact integral_map continuous_subtype_val.measurable.aemeasurable
          (hfx x).aestronglyMeasurable
      _ = ∫ y in Kval, k (x-y) ∂μneg := integral_eq_setIntegral hnegae _
  simpa only [hposEq, hnegEq] using hposSmooth.sub hnegSmooth

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_singleConvolutionPairing
    {d : ℕ} (μ : Measure {y : GKEK.Phase d // y ∈ (Set.univ : Set (GKEK.Phase d))})
    (hμ : IsFiniteMeasure μ) (k ψ : GKEK.Phase d → ℝ) (hk : Continuous k)
    (hψ : GKEK.IsPhaseTest ψ) (B : ℝ) (hB : ∀ y, |k y| ≤ B) :
    Integrable (fun x : GKEK.Phase d => ψ x *
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ)) volume ∧
    (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
      (∫ x, ψ x * k (x-y.1) ∂volume) ∂μ) =
      ∫ x, ψ x * (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        k (x-y.1) ∂μ) ∂volume := by
  let K : Set (GKEK.Phase d) := tsupport ψ
  let f : GKEK.Phase d × {y : GKEK.Phase d // y ∈ Set.univ} → ℝ :=
    fun z => ψ z.1 * k (z.1-z.2.1)
  have hK : IsCompact K := hψ.2
  have hψCont : Continuous ψ := hψ.1.continuous
  have hfCont : Continuous f := by
    have harg : Continuous
        (fun z : GKEK.Phase d × {y : GKEK.Phase d // y ∈ Set.univ} =>
          z.1-z.2.1) := by
      fun_prop
    change Continuous (fun z : GKEK.Phase d ×
      {y : GKEK.Phase d // y ∈ Set.univ} => ψ z.1 * k (z.1-z.2.1))
    exact (hψCont.comp continuous_fst).mul (hk.comp harg)
  have hψBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖ψ x‖ ≤ M := by
    have hcompact : IsCompact ((fun x : GKEK.Phase d => ‖ψ x‖) '' K) :=
      hK.image (continuous_norm.comp hψCont)
    obtain ⟨M, hM⟩ := hcompact.bddAbove
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro x
    by_cases hx : x ∈ K
    · exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · have hxzero : ψ x = 0 := by
        by_contra hne
        apply hx
        change x ∈ closure (Function.support ψ)
        exact subset_closure (by simpa [Function.mem_support] using hne)
      simp [hxzero]
  obtain ⟨M, hM0, hM⟩ := hψBound
  have hfsupport : Function.support f ⊆ K ×ˢ Set.univ := by
    rintro ⟨x, y⟩ hx
    change ψ x * k (x-y.1) ≠ 0 at hx
    have hψx : ψ x ≠ 0 := by
      intro hzero
      apply hx
      simp [hzero]
    have hxK : x ∈ K := by
      change x ∈ closure (Function.support ψ)
      exact subset_closure (by simpa [Function.mem_support] using hψx)
    exact ⟨hxK, Set.mem_univ _⟩
  have hfBound : ∀ᵐ z ∂((volume.prod μ).restrict (K ×ˢ Set.univ)),
      ‖f z‖ ≤ M * max 0 B := by
    filter_upwards [ae_restrict_mem (hK.measurableSet.prod MeasurableSet.univ)]
      with z hz
    have hψz := hM z.1
    have hkz : ‖k (z.1-z.2.1)‖ ≤ max 0 B := by
      rw [Real.norm_eq_abs]
      exact (hB _).trans (le_max_right _ _)
    dsimp [f]
    rw [abs_mul]
    exact mul_le_mul hψz hkz (abs_nonneg _) hM0
  letI instCapacityKEMMSliceFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  letI instCapacityKEMMMeasureFinite : IsFiniteMeasure μ := hμ
  letI instCapacityKEMMProductFinite :
      IsFiniteMeasure ((volume.restrict K).prod μ) := inferInstance
  have hproductFinite : IsFiniteMeasure ((volume.prod μ).restrict (K ×ˢ Set.univ)) := by
    rw [← Measure.prod_restrict]
    infer_instance
  have hproductMemLp : MemLp f (2 : ℝ≥0∞)
      ((volume.prod μ).restrict (K ×ˢ Set.univ)) := by
    exact MemLp.of_bound hfCont.aestronglyMeasurable.restrict (M * max 0 B) hfBound
  have hproductIntOn : IntegrableOn f (K ×ˢ Set.univ) (volume.prod μ) := by
    letI instCapacityKEMMProductFinite' :
        IsFiniteMeasure ((volume.prod μ).restrict (K ×ˢ Set.univ)) := hproductFinite
    change Integrable f ((volume.prod μ).restrict (K ×ˢ Set.univ))
    exact hproductMemLp.integrable (by norm_num)
  have hproductInt : Integrable f (volume.prod μ) :=
    (integrableOn_iff_integrable_of_support_subset hfsupport).mp hproductIntOn
  have hswap :
      (∫ y, ∫ x, f (x,y) ∂volume ∂μ) =
        ∫ x, ∫ y, f (x,y) ∂μ ∂volume :=
    (integral_prod_symm f hproductInt).symm.trans (integral_prod f hproductInt)
  have hfactor (x : GKEK.Phase d) :
      (∫ y, f (x,y) ∂μ) = ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ) := by
    dsimp [f]
    rw [integral_const_mul]
  have htargetIntegrable :
      Integrable (fun x : GKEK.Phase d => ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ)) volume := by
    have hinner := hproductInt.swap.integral_prod_right
    exact hinner.congr (Filter.Eventually.of_forall (fun x => by
      simpa [Function.comp_def] using hfactor x))
  refine ⟨htargetIntegrable, ?_⟩
  calc
    (∫ y, (∫ x, ψ x * k (x-y.1) ∂volume) ∂μ) =
        ∫ y, ∫ x, f (x,y) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rfl
    _ = ∫ x, ∫ y, f (x,y) ∂μ ∂volume := hswap
    _ = ∫ x, ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      exact hfactor x

private theorem kineticEnergyMollifiedMeasureEquation_continuousCompactSupportBound
    {d : ℕ} (k : GKEK.Phase d → ℝ) (hk : Continuous k)
    (hK : IsCompact (tsupport k)) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |k x| ≤ B := by
  have hcompact : IsCompact ((fun x : GKEK.Phase d => |k x|) '' tsupport k) :=
    hK.image (continuous_abs.comp hk)
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport k
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · have hxzero : k x = 0 := by
      by_contra hne
      apply hx
      change x ∈ closure (Function.support k)
      exact subset_closure (by simpa [Function.mem_support] using hne)
    simp [hxzero]

private theorem kineticEnergyMollifiedMeasureEquation_gradientBoundOn
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (K : Set (GKEK.Pos d)) (hK : IsCompact K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ L := by
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open isOpen_univ (subset_univ K)
  let K₀ : Set (GKEK.Pos d) := Metric.cthickening r K
  have hK₀ : IsCompact K₀ := hK.cthickening
  have hULoc : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U :=
    hUlip.locallyLipschitzOn
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK₀
    (hULoc.mono hrK)
  refine ⟨(L : ℝ), L.2, ?_⟩
  intro q hq
  have hqInterior : q ∈ interior K₀ := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨q, hq, by simpa using hr⟩
  have hLInterior : LipschitzOnWith L U (interior K₀) := hL.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hLInterior
  calc
    ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ L := hderiv

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_phaseVolumeNegInvariant
    {d : ℕ} : (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
  letI instCapacityKEMMPhasePseudoMetrizable :
      TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
  letI instCapacityKEMMPhaseInnerRegular :
      (volume : Measure (GKEK.Phase d)).InnerRegular :=
    Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
      volume
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_forceLocallyMemLp
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (δ : {δ : ℝ // 0 < δ}) (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    MemLp (fun x => GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
      (fun z : ℝ × GKEK.Phase d => u z.2) 0 x) (2 : ℝ≥0∞) (volume.restrict K) := by
  obtain ⟨B, hB⟩ := hbounded
  let B₀ : ℝ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  have hB₀u (x : GKEK.Phase d) : |u x| ≤ B₀ := (hB x).trans (le_max_right _ _)
  let K' : Set (GKEK.Phase d) := Metric.cthickening (δ.1 + 1) K
  have hK' : IsCompact K' := hK.cthickening
  have hKsub : K ⊆ K' := by
    intro x hx
    exact Metric.self_subset_cthickening K hx
  have hball (x : GKEK.Phase d) (hx : x ∈ K) :
      Metric.closedBall x δ.1 ⊆ K' := by
    intro y hy
    exact Metric.cthickening_mono (by linarith [δ.2]) K
      (Metric.closedBall_subset_cthickening hx δ.1 hy)
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K'
  have hqCont : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hQ : IsCompact Q := hK'.image hqCont
  obtain ⟨L, hL, hgradBound⟩ :=
    kineticEnergyMollifiedMeasureEquation_gradientBoundOn U hUlip Q hQ
  have hkSmooth : ContDiff ℝ ∞ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      (δ.1⁻¹) ^ (2*d) * φ₀ ((δ.1⁻¹) • x))
    exact contDiff_const.mul (hφ₀.1.1.comp (by fun_prop))
  let k : GKEK.Phase d → ℝ := GKEK.Internal.Cauchy.phaseMollifier φ₀ δ
  have hkCont : Continuous k := by simpa [k] using hkSmooth.continuous
  have hkSupportFun : Function.support k ⊆ Metric.closedBall 0 δ.1 := by
    intro x hx
    have hφx : φ₀ ((δ.1⁻¹) • x) ≠ 0 := by
      intro hz
      apply hx
      simp [k, GKEK.Internal.Cauchy.phaseMollifier, hz]
    have hscaled : (δ.1⁻¹) • x ∈ tsupport φ₀ :=
      subset_closure (by simpa [Function.mem_support] using hφx)
    have hbase := hφ₀.2.2.2.1 hscaled
    have hnorm : ‖x‖ ≤ δ.1 := by
      have hscaledNorm : ‖δ.1⁻¹‖ * ‖x‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_zero_right, norm_smul] using hbase
      have hinvnorm : ‖δ.1⁻¹‖ = δ.1⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr δ.2)]
      rw [hinvnorm] at hscaledNorm
      have hcancel : δ.1 * δ.1⁻¹ = 1 := mul_inv_cancel₀ δ.2.ne'
      calc
        ‖x‖ = (δ.1 * δ.1⁻¹) * ‖x‖ := by rw [hcancel, one_mul]
        _ = δ.1 * (δ.1⁻¹ * ‖x‖) := by ring
        _ ≤ δ.1 := by nlinarith [mul_le_mul_of_nonneg_left hscaledNorm (le_of_lt δ.2)]
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hnorm)
  have hkSupport : tsupport k ⊆ Metric.closedBall 0 δ.1 :=
    closure_minimal hkSupportFun Metric.isClosed_closedBall
  have hkHasCompactSupport : HasCompactSupport k := by
    change IsCompact (tsupport k)
    exact (isCompact_closedBall 0 δ.1).of_isClosed_subset (isClosed_tsupport k) hkSupport
  have hkInt : Integrable k volume := hkCont.integrable_of_hasCompactSupport hkHasCompactSupport
  let A : ℝ := ∫ y, |k y| ∂volume
  have hA : 0 ≤ A := by
    dsimp [A]
    exact integral_nonneg_of_ae (ae_of_all _ fun _ => abs_nonneg _)
  have hgradMeas : Measurable (gradient U) := by
    change Measurable (fun q => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      (fderiv ℝ U q))
    exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ U)
  have hqContinuous : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (GKEK.Pos d) (GKEK.Pos d))
  have hgradX : Measurable (fun x : GKEK.Phase d => gradient U x.q) :=
    hgradMeas.comp hqContinuous.measurable
  have hgradK (x : GKEK.Phase d) (hx : x ∈ K) : ‖gradient U x.q‖ ≤ L := by
    apply hgradBound x.q
    exact ⟨x, hKsub hx, rfl⟩
  let fconv : GKEK.Phase d × GKEK.Phase d → ℝ := fun z => u z.2 * k (z.1-z.2)
  have hfconvMeas : Measurable fconv := by
    dsimp [fconv, k]
    exact (hu.measurable.comp measurable_snd).mul
      (hkCont.measurable.comp (continuous_fst.sub continuous_snd).measurable)
  have hfconv : StronglyMeasurable fconv := hfconvMeas.stronglyMeasurable
  have hconvSM : StronglyMeasurable
      (fun x : GKEK.Phase d => ∫ y, fconv (x,y) ∂volume) := hfconv.integral_prod_right'
  let fvec : GKEK.Phase d × GKEK.Phase d → GKEK.Pos d := fun z =>
    (u z.2 * k (z.1-z.2)) • gradient U z.2.q
  have hfvecMeas : Measurable fvec := by
    dsimp [fvec, k]
    exact ((hu.measurable.comp measurable_snd).mul
      (hkCont.measurable.comp (continuous_fst.sub continuous_snd).measurable)).smul
        (hgradMeas.comp (hqContinuous.comp continuous_snd).measurable)
  have hfvecSM : StronglyMeasurable fvec := hfvecMeas.stronglyMeasurable
  have hforceEq : (fun x : GKEK.Phase d =>
      GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
        (fun z : ℝ × GKEK.Phase d => u z.2) 0 x) =
      fun x => (∫ y, fconv (x,y) ∂volume) • gradient U x.q -
        ∫ y, fvec (x,y) ∂volume := by
    funext x
    simp [GKEK.Internal.Cauchy.forceCommutator,
      GKEK.Internal.Cauchy.spacetimePhaseMollify, GKEK.Internal.Cauchy.phaseMollify,
      fconv, fvec, k]
  have hFsm : AEStronglyMeasurable
      (fun x : GKEK.Phase d => GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
        (fun z : ℝ × GKEK.Phase d => u z.2) 0 x) (volume.restrict K) := by
    rw [hforceEq]
    have hfirst : AEStronglyMeasurable
        (fun x : GKEK.Phase d => (∫ y, fconv (x,y) ∂volume) • gradient U x.q)
        volume := hconvSM.aestronglyMeasurable.smul hgradX.aestronglyMeasurable
    have hsecond : AEStronglyMeasurable
        (fun x : GKEK.Phase d => ∫ y, fvec (x,y) ∂volume) volume :=
      hfvecSM.integral_prod_right'.aestronglyMeasurable
    exact (hfirst.sub hsecond).mono_measure Measure.restrict_le_self
  have hshiftCont (x : GKEK.Phase d) :
      Continuous (fun y => k (x-y)) := hkCont.comp (continuous_const.sub continuous_id)
  have hshiftSupport (x : GKEK.Phase d) :
      Function.support (fun y => k (x-y)) ⊆ Metric.closedBall x δ.1 := by
    intro y hy
    have hne : k (x-y) ≠ 0 := by simpa [Function.support] using hy
    have hts : x-y ∈ tsupport k := subset_closure
      (by simpa [Function.mem_support] using hne)
    have hb := hkSupport hts
    have hnorm : ‖x-y‖ ≤ δ.1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hb
    exact Metric.mem_closedBall.mpr (by simpa [dist_eq_norm, norm_sub_rev] using hnorm)
  have hshiftInt (x : GKEK.Phase d) : Integrable (fun y => k (x-y)) volume := by
    apply (hshiftCont x).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ.1)
    exact hshiftSupport x
  have hshiftAbsInt (x : GKEK.Phase d) : Integrable (fun y => |k (x-y)|) volume :=
    (hshiftInt x).abs
  letI instCapacityKEMMPhaseNegInvariant :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant :=
    kineticEnergyMollifiedMeasureEquation_phaseVolumeNegInvariant
  have hshiftA (x : GKEK.Phase d) : ∫ y, |k (x-y)| ∂volume = A := by
    simpa [A] using integral_sub_left_eq_self (fun z => |k z|) volume x
  have hconvInt (x : GKEK.Phase d) : Integrable (fun y => fconv (x,y)) volume := by
    have huAEM : AEStronglyMeasurable u volume := hu.aestronglyMeasurable
    have huBound : ∀ᵐ y ∂volume, ‖u y‖ ≤ B₀ := ae_of_all _ fun y => by
      simpa [Real.norm_eq_abs] using hB₀u y
    have hmul := (hshiftInt x).mul_bdd huAEM huBound
    exact hmul.congr (ae_of_all _ fun y => by simp [fconv, k, mul_comm])
  have hconvBound (x : GKEK.Phase d) :
      |GKEK.Internal.Cauchy.phaseMollify φ₀ δ u x| ≤ B₀ * A := by
    have hmajor : Integrable (fun y => B₀ * |k (x-y)|) volume :=
      (hshiftAbsInt x).const_mul B₀
    have hpoint (y : GKEK.Phase d) :
        |u y * k (x-y)| ≤ B₀ * |k (x-y)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB₀u y) (abs_nonneg _)
    calc
      |GKEK.Internal.Cauchy.phaseMollify φ₀ δ u x| ≤
          ∫ y, |u y * k (x-y)| ∂volume := abs_integral_le_integral_abs
      _ ≤ ∫ y, B₀ * |k (x-y)| ∂volume :=
        integral_mono ((hconvInt x).abs) hmajor hpoint
      _ = B₀ * A := by rw [integral_const_mul, hshiftA]
  have hvecInt (x : GKEK.Phase d) (hx : x ∈ K) :
      Integrable (fun y => fvec (x,y)) volume := by
    have hmajor : Integrable (fun y => (B₀ * L) * |k (x-y)|) volume :=
      (hshiftAbsInt x).const_mul (B₀ * L)
    have hsliceMeas : AEStronglyMeasurable (fun y => fvec (x,y)) volume := by
      exact (hfvecMeas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hpoint (y : GKEK.Phase d) : ‖fvec (x,y)‖ ≤ (B₀ * L) * |k (x-y)| := by
      by_cases hky : k (x-y) = 0
      · simp [fvec, hky]
      · have hyK' : y ∈ K' := by
          have hyBall : y ∈ Metric.closedBall x δ.1 := hshiftSupport x
            (by simpa [Function.support] using hky)
          exact hball x hx hyBall
        have hyQ : y.q ∈ Q := ⟨y, hyK', rfl⟩
        have hgradY : ‖gradient U y.q‖ ≤ L := hgradBound y.q hyQ
        dsimp [fvec]
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc
          |u y| * |k (x-y)| * ‖gradient U y.q‖ ≤
              B₀ * |k (x-y)| * L := by
                calc
                  |u y| * |k (x-y)| * ‖gradient U y.q‖ ≤
                      B₀ * |k (x-y)| * ‖gradient U y.q‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (hB₀u y) (abs_nonneg _))
                      (norm_nonneg _)
                  _ ≤ B₀ * |k (x-y)| * L :=
                    mul_le_mul_of_nonneg_left hgradY (mul_nonneg hB₀ (abs_nonneg _))
          _ = (B₀ * L) * |k (x-y)| := by ring
    exact Integrable.mono' hmajor hsliceMeas (ae_of_all _ hpoint)
  have hvecBound (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖∫ y, fvec (x,y) ∂volume‖ ≤ (B₀ * L) * A := by
    have hmajor : Integrable (fun y => (B₀ * L) * |k (x-y)|) volume :=
      (hshiftAbsInt x).const_mul (B₀ * L)
    have hpoint (y : GKEK.Phase d) : ‖fvec (x,y)‖ ≤ (B₀ * L) * |k (x-y)| := by
      by_cases hky : k (x-y) = 0
      · simp [fvec, hky]
      · have hyBall : y ∈ Metric.closedBall x δ.1 := hshiftSupport x
          (by simpa [Function.support] using hky)
        have hyK' : y ∈ K' := hball x hx hyBall
        have hyQ : y.q ∈ Q := ⟨y, hyK', rfl⟩
        have hgradY : ‖gradient U y.q‖ ≤ L := hgradBound y.q hyQ
        dsimp [fvec]
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        calc
          |u y| * |k (x-y)| * ‖gradient U y.q‖ ≤
              B₀ * |k (x-y)| * L := by
                calc
                  |u y| * |k (x-y)| * ‖gradient U y.q‖ ≤
                      B₀ * |k (x-y)| * ‖gradient U y.q‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right (hB₀u y) (abs_nonneg _))
                      (norm_nonneg _)
                  _ ≤ B₀ * |k (x-y)| * L :=
                    mul_le_mul_of_nonneg_left hgradY (mul_nonneg hB₀ (abs_nonneg _))
          _ = (B₀ * L) * |k (x-y)| := by ring
    calc
      ‖∫ y, fvec (x,y) ∂volume‖ ≤ ∫ y, ‖fvec (x,y)‖ ∂volume :=
        norm_integral_le_integral_norm (fun y => fvec (x,y))
      _ ≤ ∫ y, (B₀ * L) * |k (x-y)| ∂volume :=
        integral_mono (hvecInt x hx).norm hmajor hpoint
      _ = (B₀ * L) * A := by rw [integral_const_mul, hshiftA]
  have hboundK (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
        (fun z : ℝ × GKEK.Phase d => u z.2) 0 x‖ ≤ 2 * B₀ * L * A := by
    have hforcex := congrFun hforceEq x
    rw [hforcex]
    calc
      ‖(∫ y, fconv (x,y) ∂volume) • gradient U x.q - ∫ y, fvec (x,y) ∂volume‖ ≤
          ‖(∫ y, fconv (x,y) ∂volume) • gradient U x.q‖ +
            ‖∫ y, fvec (x,y) ∂volume‖ := norm_sub_le _ _
      _ ≤ (B₀ * A) * L + (B₀ * L) * A := by
        apply add_le_add
        · rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_mul (hconvBound x) (hgradK x hx)
            (norm_nonneg _) (by positivity)
        · exact hvecBound x hx
      _ = 2 * B₀ * L * A := by ring
  letI instCapacityKEMMFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  apply MemLp.of_bound hFsm (2 * B₀ * L * A)
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  simpa [Real.norm_eq_abs] using hboundK x hx

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_forceNormSmall
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        eLpNorm (fun x => GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
          (fun z : ℝ × GKEK.Phase d => u z.2) 0 x) 2 (volume.restrict K) < η := by
  intro η hη
  let Kst : Set (ℝ × GKEK.Phase d) := Set.Icc (0 : ℝ) 1 ×ˢ K
  have hKst : IsCompact Kst := (isCompact_Icc.prod hK)
  have hKstSub : Kst ⊆ (Set.univ : Set ℝ) ×ˢ (Set.univ : Set (GKEK.Phase d)) :=
    fun _ _ => ⟨Set.mem_univ _, Set.mem_univ _⟩
  have hw := kineticEnergyMollifiedMeasureEquation_stationaryLocallyMemLp u hu
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    GKEK.Internal.Cauchy.kineticForceCommutator hd U hUlip φ₀ hφ₀ .forward γ hγ
      Set.univ Set.univ isOpen_univ isOpen_univ
      (fun z : ℝ × GKEK.Phase d => u z.2) hw Kst hKst hKstSub η hη
  refine ⟨δ₀, hδ₀, ?_⟩
  intro δ hδ
  letI instCapacityKEMMTimeProbability :
      IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  have hforceTime (t : ℝ) (x : GKEK.Phase d) :
      GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
        (fun z : ℝ × GKEK.Phase d => u z.2) t x =
      GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
        (fun z : ℝ × GKEK.Phase d => u z.2) 0 x := by
    simp [GKEK.Internal.Cauchy.forceCommutator,
      GKEK.Internal.Cauchy.spacetimePhaseMollify, GKEK.Internal.Cauchy.phaseMollify]
  have hphaseMem := kineticEnergyMollifiedMeasureEquation_forceLocallyMemLp
    U hUlip φ₀ hφ₀ u hu hbounded δ K hK
  have hphaseAE : AEStronglyMeasurable
      (fun x : GKEK.Phase d => ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
        (fun z : ℝ × GKEK.Phase d => u z.2) 0 x‖) (volume.restrict K) :=
    hphaseMem.aestronglyMeasurable.norm
  have hprodEq :
      (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict K) =
        (volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ K) :=
    Measure.prod_restrict (μ := volume) (ν := volume)
      (s := Set.Icc (0 : ℝ) 1) (t := K)
  have htimeNormEq :
      eLpNorm (fun z : ℝ × GKEK.Phase d =>
        ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
          (fun z' : ℝ × GKEK.Phase d => u z'.2) z.1 z.2‖) 2
          ((volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ K)) =
      eLpNorm (fun x : GKEK.Phase d =>
        ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
          (fun z' : ℝ × GKEK.Phase d => u z'.2) 0 x‖) 2 (volume.restrict K) := by
    rw [← hprodEq]
    have hfun : (fun z : ℝ × GKEK.Phase d =>
        ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
          (fun z' : ℝ × GKEK.Phase d => u z'.2) z.1 z.2‖) =
        (fun x : GKEK.Phase d =>
          ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
            (fun z' : ℝ × GKEK.Phase d => u z'.2) 0 x‖) ∘ Prod.snd := by
      funext z
      exact congrArg norm (hforceTime z.1 z.2)
    rw [hfun]
    exact eLpNorm_comp_measurePreserving hphaseAE measurePreserving_snd
  have hsmall' := (hsmall δ hδ).2.2
  have hsmallRect :
      eLpNorm (fun z : ℝ × GKEK.Phase d =>
        ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
          (fun z' : ℝ × GKEK.Phase d => u z'.2) z.1 z.2‖) 2
          ((volume.prod volume).restrict (Set.Icc (0 : ℝ) 1 ×ˢ K)) < η := by
    simpa [Kst, ← Measure.volume_eq_prod ℝ (GKEK.Phase d)] using hsmall'
  have hsmallPhase :
      eLpNorm (fun x : GKEK.Phase d =>
        ‖GKEK.Internal.Cauchy.forceCommutator U φ₀ δ
          (fun z' : ℝ × GKEK.Phase d => u z'.2) 0 x‖) 2 (volume.restrict K) < η := by
    rw [← htimeNormEq]
    exact hsmallRect
  rw [eLpNorm_norm _ hphaseMem.aestronglyMeasurable] at hsmallPhase
  exact hsmallPhase

private noncomputable def kineticEnergyMollifiedMeasureEquationCommutatorFamily
    {d : ℕ} (γ : ℝ) (φ₀ : GKEK.Phase d → ℝ) (u : GKEK.Phase d → ℝ) :
    ℝ → GKEK.Phase d → ℝ := fun δ x =>
      if hδ : 0 < δ then
        GKEK.Internal.Cauchy.commutator (fun z : ℝ × GKEK.Phase d => u z.2)
          .forward γ φ₀ ⟨δ, hδ⟩ 0 x
      else 0

private noncomputable def kineticEnergyMollifiedMeasureEquationForceFamily
    {d : ℕ} (U : GKEK.Pos d → ℝ) (φ₀ : GKEK.Phase d → ℝ)
    (u : GKEK.Phase d → ℝ) : ℝ → GKEK.Phase d → GKEK.Pos d := fun δ x =>
      if hδ : 0 < δ then
        GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδ⟩
          (fun z : ℝ × GKEK.Phase d => u z.2) 0 x
      else 0

private theorem kineticEnergyMollifiedMeasureEquation_forceNormTendsto
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    Tendsto (fun δ => eLpNorm
      (kineticEnergyMollifiedMeasureEquationForceFamily U φ₀ u δ)
      (2 : ℝ≥0∞) (volume.restrict K)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    kineticEnergyMollifiedMeasureEquation_forceNormSmall
      hd U hUlip γ hγ φ₀ hφ₀ u hu hbounded K hK η hη
  apply (eventually_nhdsWithin_iff).2
  filter_upwards [Iio_mem_nhds hδ₀] with δ hδbound
  intro hδpos
  have hδpos' : 0 < δ := hδpos
  have hsmall' := hsmall ⟨δ, hδpos'⟩ hδbound
  have hfamily (x : GKEK.Phase d) :
      kineticEnergyMollifiedMeasureEquationForceFamily U φ₀ u δ x =
        GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδpos'⟩
          (fun z : ℝ × GKEK.Phase d => u z.2) 0 x := by
    unfold kineticEnergyMollifiedMeasureEquationForceFamily
    rw [dite_eq_left hδpos']
  have hfun : kineticEnergyMollifiedMeasureEquationForceFamily U φ₀ u δ =
      fun x => GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδpos'⟩
        (fun z : ℝ × GKEK.Phase d => u z.2) 0 x := by
    funext x
    exact hfamily x
  rw [hfun]
  exact le_of_lt hsmall'

private theorem kineticEnergyMollifiedMeasureEquation_kernelData
    {d : ℕ} (φ₀ : GKEK.Phase d → ℝ)
    (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) ∧
      HasCompactSupport (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) := by
  have hk : ContDiff ℝ ∞ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      (δ.1⁻¹) ^ (2 * d) * φ₀ ((δ.1⁻¹) • x))
    exact contDiff_const.mul (hφ₀.1.1.comp (by fun_prop))
  have hsupport : Function.support (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) ⊆
      Metric.closedBall 0 δ.1 := by
    intro x hx
    have hφx : φ₀ ((δ.1⁻¹) • x) ≠ 0 := by
      intro hz
      apply hx
      simp [GKEK.Internal.Cauchy.phaseMollifier, hz]
    have hscaled : (δ.1⁻¹) • x ∈ tsupport φ₀ :=
      subset_closure (by simpa [Function.mem_support] using hφx)
    have hball := hφ₀.2.2.2.1 hscaled
    have hball' : ‖δ.1⁻¹‖ * ‖x‖ ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, norm_smul] using hball
    have hnormx : ‖x‖ ≤ δ.1 := by
      have hinvnorm : ‖δ.1⁻¹‖ = δ.1⁻¹ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr δ.2)]
      rw [hinvnorm] at hball'
      have hcancel : δ.1 * δ.1⁻¹ = 1 := mul_inv_cancel₀ δ.2.ne'
      calc
        ‖x‖ = (δ.1 * δ.1⁻¹) * ‖x‖ := by rw [hcancel, one_mul]
        _ = δ.1 * (δ.1⁻¹ * ‖x‖) := by ring
        _ ≤ δ.1 * 1 := mul_le_mul_of_nonneg_left hball' (le_of_lt δ.2)
        _ = δ.1 := by ring
    exact Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hnormx)
  have htsupport : tsupport (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) ⊆
      Metric.closedBall 0 δ.1 :=
    closure_minimal hsupport Metric.isClosed_closedBall
  refine ⟨hk, ?_⟩
  change IsCompact (tsupport (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ))
  exact (isCompact_closedBall 0 δ.1).of_isClosed_subset
    (isClosed_tsupport _) htsupport

set_option linter.style.haveILetI false in
set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_commutatorLocallyIntegrable
    {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (δ : {δ : ℝ // 0 < δ}) (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    IntegrableOn
      (GKEK.Internal.Cauchy.commutator (fun z : ℝ × GKEK.Phase d => u z.2)
        .forward γ φ₀ δ 0) K volume := by
  obtain ⟨B, hB⟩ := hbounded
  let B₀ : ℝ := max 0 B
  have hB₀ : 0 ≤ B₀ := le_max_left _ _
  have hB₀u (x : GKEK.Phase d) : |u x| ≤ B₀ := (hB x).trans (le_max_right _ _)
  obtain ⟨C₀, hC₀, hbound⟩ :=
    GKEK.Internal.Cauchy.kineticCommutatorBound hd γ hγ .forward φ₀ hφ₀
  let K' : Set (GKEK.Phase d) := Metric.cthickening (δ.1 + 1) K
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ interior K' := by
    intro x hx
    exact Metric.thickening_subset_interior_cthickening (δ.1 + 1) K
      (Metric.self_subset_thickening (by linarith [δ.2]) K hx)
  have hball : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K' := by
    intro x hx y hy
    exact Metric.cthickening_mono (by linarith [δ.2]) K
      (Metric.closedBall_subset_cthickening hx δ.1 hy)
  have hmod : ∀ y ∈ K', ∀ z ∈ K',
      (if ‖y-z‖ ≤ δ.1 then |u y-u z| else 0) ≤ 2 * B₀ := by
    intro y hy z hz
    split_ifs with hdist
    · calc
        |u y-u z| ≤ |u y| + |u z| := abs_sub _ _
        _ ≤ B₀ + B₀ := add_le_add (hB₀u y) (hB₀u z)
        _ = 2 * B₀ := by ring
    · positivity
  have hmodSup : max 0 (⨆ y ∈ K', ⨆ z ∈ K',
      if ‖y-z‖ ≤ δ.1 then |u y-u z| else 0) ≤ 2 * B₀ := by
    apply max_le (by positivity)
    apply ciSup_le
    intro y
    by_cases hy : y ∈ K'
    · apply @ciSup_le ℝ (y ∈ K') inferInstance ⟨hy⟩
      intro hy'
      apply ciSup_le
      intro z
      by_cases hz : z ∈ K'
      · apply @ciSup_le ℝ (z ∈ K') inferInstance ⟨hz⟩
        intro hz'
        exact hmod y hy' z hz'
      · simp [hz, hB₀]
    · simp [hy, hB₀]
  have hpoint (x : GKEK.Phase d) (hx : x ∈ K) :
      |GKEK.Internal.Cauchy.commutator
        (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ δ 0 x| ≤ C₀ * (2 * B₀) := by
    calc
      _ ≤ C₀ * max 0 (⨆ y ∈ K', ⨆ z ∈ K',
          if ‖y-z‖ ≤ δ.1 then |u y-u z| else 0) :=
        (hbound u K K' hK hK' hKK' hu.continuousOn).1 δ hball x hx
      _ ≤ C₀ * (2 * B₀) := mul_le_mul_of_nonneg_left hmodSup hC₀
  obtain ⟨hkernelSmooth, _⟩ :=
    kineticEnergyMollifiedMeasureEquation_kernelData φ₀ hφ₀ δ
  have hgrad : Continuous (gradient
      (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ)) := by
    change Continuous ((InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm ∘
      fderiv ℝ (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ))
    exact (InnerProductSpace.toDual ℝ (GKEK.Phase d)).symm.continuous.comp
      (hkernelSmooth.continuous_fderiv (by simp))
  have hlin : Continuous
      (GKEK.Internal.Cauchy.linearDrift .forward γ : GKEK.Phase d → GKEK.Phase d) := by
    have hmk : Continuous (fun z : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk z.1 z.2) := by
      change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm)
      exact (WithLp.prodContinuousLinearEquiv 2 ℝ
        (GKEK.Pos d) (GKEK.Pos d)).symm.continuous
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (WithLp.snd (p := (2 : ℝ≥0∞))
        (α := GKEK.Pos d) (β := GKEK.Pos d))
      exact WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d)
    change Continuous (fun x : GKEK.Phase d => GKEK.Phase.mk x.p (-γ • x.p))
    exact hmk.comp (hp.prodMk (hp.const_smul (-γ)))
  have hkernel : Continuous (GKEK.Internal.Cauchy.commutatorKernel .forward γ φ₀ δ) := by
    unfold GKEK.Internal.Cauchy.commutatorKernel GKEK.Internal.Cauchy.linearDriftDerivative
    change Continuous (fun x => inner ℝ
      (GKEK.Internal.Cauchy.linearDrift .forward γ x)
      (gradient (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) x) -
      γ * (d : ℝ) * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ x)
    exact (hlin.inner hgrad).sub (continuous_const.mul hkernelSmooth.continuous)
  let f : GKEK.Phase d × GKEK.Phase d → ℝ := fun z =>
    (u z.2 - u z.1) * GKEK.Internal.Cauchy.commutatorKernel .forward γ φ₀ δ (z.1-z.2)
  have hf : StronglyMeasurable f := by
    dsimp [f]
    fun_prop (disch := assumption)
  have hsm : StronglyMeasurable (fun x : GKEK.Phase d => ∫ y, f (x,y) ∂volume) :=
    hf.integral_prod_right'
  have hcommEq : (fun x : GKEK.Phase d =>
      GKEK.Internal.Cauchy.commutator
        (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ δ 0 x) =
      fun x => ∫ y, f (x,y) ∂volume := by
    funext x
    simp [GKEK.Internal.Cauchy.commutator, f]
  change Integrable (fun x : GKEK.Phase d =>
    GKEK.Internal.Cauchy.commutator
      (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ δ 0 x)
    (volume.restrict K)
  rw [hcommEq]
  have hmeas : AEStronglyMeasurable (fun x : GKEK.Phase d => ∫ y, f (x,y) ∂volume)
      (volume.restrict K) := hsm.aestronglyMeasurable.restrict
  letI instCapacityKEMMFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hboundK : ∀ᵐ x ∂(volume.restrict K),
      |∫ y, f (x,y) ∂volume| ≤ C₀ * (2 * B₀) := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hxBound := hpoint x hx
    have hcommx := congrFun hcommEq x
    rw [hcommx] at hxBound
    exact hxBound
  have hmem : MemLp (fun x : GKEK.Phase d => ∫ y, f (x,y) ∂volume)
      (1 : ℝ≥0∞) (volume.restrict K) := by
    apply MemLp.of_bound hmeas (C₀ * (2 * B₀))
    filter_upwards [hboundK] with x hx
    simpa [Real.norm_eq_abs] using hx
  exact memLp_one_iff_integrable.mp hmem

private theorem kineticEnergyMollifiedMeasureEquation_commutatorUniformlySmallOn
    {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∀ η : ℝ, 0 < η → ∀ᶠ δ in nhdsWithin 0 (Ioi 0), ∀ hδ : 0 < δ,
      ∀ x ∈ K, |GKEK.Internal.Cauchy.commutator
        (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ ⟨δ, hδ⟩ 0 x| < η := by
  intro η hη
  obtain ⟨C₀, hC₀, hbound⟩ :=
    GKEK.Internal.Cauchy.kineticCommutatorBound hd γ hγ .forward φ₀ hφ₀
  let K' : Set (GKEK.Phase d) := Metric.cthickening 1 K
  have hK' : IsCompact K' := hK.cthickening
  have hKK' : K ⊆ interior K' := by
    intro x hx
    exact Metric.thickening_subset_interior_cthickening 1 K
      (Metric.self_subset_thickening zero_lt_one K hx)
  obtain ⟨r, hr, hsmall⟩ :=
    (hbound u K K' hK hK' hKK' hu.continuousOn).2 η hη
  apply (eventually_nhdsWithin_iff).2
  filter_upwards [Iio_mem_nhds hr] with δ hδ
  intro _ hδpos x hx
  exact hsmall ⟨δ, hδpos⟩ hδ x hx

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_commutatorNormTendsto
    {d : ℕ} (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    Tendsto (fun δ => eLpNorm
      (kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ)
      (1 : ℝ≥0∞) (volume.restrict K)) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  by_cases hηtop : η = (∞ : ℝ≥0∞)
  · filter_upwards [] with δ
    rw [hηtop]
    exact le_top
  · let μK : Measure (GKEK.Phase d) := volume.restrict K
    let M : ℝ := (μK Set.univ).toReal
    let r : ℝ := η.toReal / (M + 1)
    have hM : 0 ≤ M := by dsimp [M]; exact ENNReal.toReal_nonneg
    have hηreal : 0 < η.toReal := ENNReal.toReal_pos (ne_of_gt hη) hηtop
    have hr : 0 < r := by dsimp [r]; positivity
    have hfrac : M / (M + 1) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrbound : M * r ≤ η.toReal := by
      calc
        M * r = η.toReal * (M / (M + 1)) := by dsimp [r]; ring
        _ ≤ η.toReal * 1 := mul_le_mul_of_nonneg_left hfrac hηreal.le
        _ = η.toReal := by ring
    have huniform := kineticEnergyMollifiedMeasureEquation_commutatorUniformlySmallOn
      hd γ hγ φ₀ hφ₀ u hu K hK r hr
    have hfinite : μK Set.univ < (∞ : ℝ≥0∞) := by
      dsimp [μK]
      exact (isFiniteMeasure_restrict.mpr hK.measure_ne_top).measure_univ_lt_top
    have hMmeasure : ENNReal.ofReal M = μK Set.univ :=
      ENNReal.ofReal_toReal hfinite.ne
    filter_upwards [huniform] with δ hδ
    by_cases hδpos : 0 < δ
    · have hcommFamily (x : GKEK.Phase d) :
          kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ x =
            GKEK.Internal.Cauchy.commutator
              (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ ⟨δ, hδpos⟩ 0 x := by
        unfold kineticEnergyMollifiedMeasureEquationCommutatorFamily
        rw [dite_eq_left hδpos]
      have hCint : Integrable
          (kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ) μK := by
        have hfun : kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ =
            fun x => GKEK.Internal.Cauchy.commutator
              (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ ⟨δ, hδpos⟩ 0 x := by
          funext x
          exact hcommFamily x
        rw [hfun]
        exact kineticEnergyMollifiedMeasureEquation_commutatorLocallyIntegrable
          hd γ hγ φ₀ hφ₀ u hu hbounded ⟨δ, hδpos⟩ K hK
      have hmem : MemLp
          (kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ)
          (1 : ℝ≥0∞) μK := memLp_one_iff_integrable.mpr hCint
      have hpoint : ∀ᵐ x ∂μK,
          ‖kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ x‖ ≤ r := by
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hxsmall := hδ hδpos x hx
        have hx' : |kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ x| < r := by
          rw [hcommFamily x]
          exact hxsmall
        simpa [Real.norm_eq_abs] using le_of_lt hx'
      have hLpBound := eLpNorm_le_of_ae_bound
        (p := (1 : ℝ≥0∞)) hmem.aestronglyMeasurable hpoint
      have hLpBound' : eLpNorm
          (kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ)
          (1 : ℝ≥0∞) μK ≤ μK Set.univ * ENNReal.ofReal r := by
        simpa using hLpBound
      calc
        eLpNorm (kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ)
            (1 : ℝ≥0∞) μK ≤ μK Set.univ * ENNReal.ofReal r := hLpBound'
        _ = ENNReal.ofReal (M * r) := by
          rw [← hMmeasure, ← ENNReal.ofReal_mul hM]
        _ ≤ ENNReal.ofReal η.toReal := ENNReal.ofReal_le_ofReal hrbound
        _ = η := ENNReal.ofReal_toReal hηtop
    · have hzero (x : GKEK.Phase d) :
          kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ x = 0 := by
        unfold kineticEnergyMollifiedMeasureEquationCommutatorFamily
        rw [dite_eq_right hδpos]
      have hfun : kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u δ =
          fun _ => (0 : ℝ) := by funext x; exact hzero x
      rw [hfun]
      simp

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_convolutionPairing
    {d : ℕ} (ν : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)))
    (hν : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν)
    (k ψ : GKEK.Phase d → ℝ) (hk : Continuous k)
    (hψ : GKEK.IsPhaseTest ψ) (B : ℝ) (hB : ∀ y, |k y| ≤ B) :
    GKEK.signedRadonPairing ν (fun y =>
      ∫ x, ψ x * k (x-y) ∂volume) =
      ∫ x, ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative)) * ψ x ∂volume := by
  have hposfin := GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top
    ν hν |>.1
  have hnegfin := GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top
    ν hν |>.2
  letI instCapacityKEMMPosFinite : IsFiniteMeasure ν.positive := ⟨hposfin⟩
  letI instCapacityKEMMNegFinite : IsFiniteMeasure ν.negative := ⟨hnegfin⟩
  obtain ⟨hposInt, hposPair⟩ :=
    kineticEnergyMollifiedMeasureEquation_singleConvolutionPairing
      ν.positive instCapacityKEMMPosFinite k ψ hk hψ B hB
  obtain ⟨hnegInt, hnegPair⟩ :=
    kineticEnergyMollifiedMeasureEquation_singleConvolutionPairing
      ν.negative instCapacityKEMMNegFinite k ψ hk hψ B hB
  unfold GKEK.signedRadonPairing
  rw [hposPair, hnegPair]
  calc
    (∫ x, ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) ∂volume) -
      (∫ x, ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative) ∂volume) =
      ∫ x, ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) -
        ψ x * (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative)
        ∂volume := (integral_sub hposInt hnegInt).symm
    _ = ∫ x,
        ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.positive) -
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂ν.negative)) * ψ x
        ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      ring

set_option linter.style.haveILetI false in
private theorem kineticEnergyMollifiedMeasureEquation_stationaryIdentity
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (σ : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)))
    (heq : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε u σ)
    (ν : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)))
    (hν : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν)
    (hνreweight : ∀ ψ, GKEK.IsPhaseTest ψ →
      GKEK.signedRadonPairing σ
        (fun x => ψ x / GKEK.gibbsDensity U ε x) = GKEK.signedRadonPairing ν ψ)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (δ : {δ : ℝ // 0 < δ}) (ψ : GKEK.Phase d → ℝ) (hψ : GKEK.IsPhaseTest ψ)
    (C : GKEK.Phase d → ℝ) (F : GKEK.Phase d → GKEK.Pos d)
    (hC : ∀ x, C x = GKEK.Internal.Cauchy.commutator
      (fun z => u z.2) .forward γ φ₀ δ 0 x)
    (hF : ∀ x, F x = GKEK.Internal.Cauchy.forceCommutator
      U φ₀ δ (fun z => u z.2) 0 x)
    (hCψ : Integrable (fun x => ψ x * C x) volume) :
    ∫ x, (∫ y, u (x-y) * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ y ∂volume) *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
      ∫ x, (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative)) - C x) * ψ x
        ∂volume - ∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
  have hULoc : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn
  have huLoc := kineticEnergyMollifiedMeasureEquation_uLocallyIntegrable u hu
  have hOrdinary := GKEK.Internal.Cauchy.kineticMollifiedEquation_weightedToOrdinary
    U γ ε hγ hε .forward Set.univ isOpen_univ hULoc u σ heq
  have hOrdinaryν : ∀ a, GKEK.IsPhaseTest a → tsupport a ⊆ Set.univ →
      GKEK.OrdinaryPhaseTestPairing .forward Set.univ U γ ε u a =
        GKEK.signedRadonPairing ν a := by
    intro a ha haD
    have h := hOrdinary.2.2 a ha haD
    calc
      GKEK.OrdinaryPhaseTestPairing .forward Set.univ U γ ε u a =
          GKEK.signedRadonPairing σ (fun x => a x / GKEK.gibbsDensity U ε x) := by
            simpa [GKEK.OrdinaryPhaseSourcePairing] using h
      _ = GKEK.signedRadonPairing ν a := hνreweight a ha
  have hsource := GKEK.Internal.Cauchy.kineticMollifiedEquation_ordinaryRadonSourceTest
    U γ ε .forward Set.univ φ₀ hφ₀ δ ψ hψ (by intro x hx y hy; exact Set.mem_univ _)
    u ν hOrdinaryν
  have hpair := GKEK.Internal.Cauchy.phaseMollify_ordinaryPhasePairing
    U γ ε hγ hε .forward Set.univ isOpen_univ hULoc φ₀ hφ₀ δ u huLoc ψ hψ
    (by intro x hx y hy; exact Set.mem_univ _)
  have hbase : GKEK.OrdinaryPhaseTestPairing .forward
      (GKEK.Internal.Cauchy.phaseδInterior Set.univ δ.1) U γ ε
      (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) ψ =
      GKEK.signedRadonPairing ν (fun y =>
        ∫ x, ψ x * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y) ∂volume) -
        (∫ x, ψ x * C x ∂volume) -
        ∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
    calc
      GKEK.OrdinaryPhaseTestPairing .forward
          (GKEK.Internal.Cauchy.phaseδInterior Set.univ δ.1) U γ ε
          (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) ψ =
        GKEK.OrdinaryPhaseTestPairing .forward Set.univ U γ ε u
          (GKEK.Internal.Cauchy.phaseMollify φ₀ δ ψ) -
          (∫ x, ψ x * GKEK.Internal.Cauchy.commutator
            (fun z => u z.2) .forward γ φ₀ δ 0 x ∂volume) -
          ∫ x, inner ℝ
            (GKEK.Internal.Cauchy.forceCommutator U φ₀ δ (fun z => u z.2) 0 x)
            (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
              simpa using hpair
      _ = GKEK.signedRadonPairing ν (fun y =>
            ∫ x, ψ x * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y) ∂volume) -
          (∫ x, ψ x * C x ∂volume) -
          ∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
              rw [hsource]
              have hcommPair :
                  (∫ x, ψ x * GKEK.Internal.Cauchy.commutator
                    (fun z => u z.2) .forward γ φ₀ δ 0 x ∂volume) =
                  (∫ x, ψ x * C x ∂volume) := by
                apply integral_congr_ae
                filter_upwards with x
                rw [hC x]
              have hforcePair :
                  (∫ x, inner ℝ (GKEK.Internal.Cauchy.forceCommutator
                    U φ₀ δ (fun z => u z.2) 0 x) (GKEK.gradP (fun z => ψ z.2) (0,x))
                    ∂volume) =
                  (∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume) := by
                apply integral_congr_ae
                filter_upwards with x
                rw [hF x]
              rw [hcommPair, hforcePair]
  have hkernelData := kineticEnergyMollifiedMeasureEquation_kernelData φ₀ hφ₀ δ
  obtain ⟨hkernelSmooth, hkernelCompact⟩ := hkernelData
  have hkernelCont := hkernelSmooth.continuous
  obtain ⟨Bkernel, hBkernel0, hBkernel⟩ :=
    kineticEnergyMollifiedMeasureEquation_continuousCompactSupportBound
      (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) hkernelCont hkernelCompact
  have hmeasure := kineticEnergyMollifiedMeasureEquation_convolutionPairing
    ν hν (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) ψ
    hkernelCont hψ Bkernel hBkernel
  have hconvSmooth := kineticEnergyMollifiedMeasureEquation_jordanConvolutionSmooth
    ν hν (GKEK.Internal.Cauchy.phaseMollifier φ₀ δ) hkernelSmooth
  have hsourceInt : Integrable (fun x =>
      ψ x * ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative))) volume := by
    let g : GKEK.Phase d → ℝ := fun x =>
      ψ x * ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative))
    have hgcont : Continuous g := by
      dsimp [g]
      exact hψ.1.continuous.mul hconvSmooth.continuous
    have hgsupport : Function.support g ⊆ tsupport ψ := by
      intro x hx
      have hxψ : ψ x ≠ 0 := by
        intro hz
        apply hx
        simp [g, hz]
      exact subset_closure (by simpa [Function.mem_support] using hxψ)
    have hgOn : IntegrableOn g (tsupport ψ) volume :=
      hgcont.continuousOn.integrableOn_compact hψ.2
    exact (integrableOn_iff_integrable_of_support_subset hgsupport).mp hgOn
  have hsourceInt' : Integrable (fun x =>
      ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative)) * ψ x) volume := by
    simpa [mul_comm] using hsourceInt
  have hCint' : Integrable (fun x => C x * ψ x) volume := by
    simpa [mul_comm] using hCψ
  letI instCapacityKEMMPhaseNegInvariant :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant :=
    kineticEnergyMollifiedMeasureEquation_phaseVolumeNegInvariant
  have hconvU (x : GKEK.Phase d) :
      GKEK.Internal.Cauchy.phaseMollify φ₀ δ u x =
        ∫ y, u (x-y) * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ y ∂volume := by
    unfold GKEK.Internal.Cauchy.phaseMollify
    calc
      (∫ y, u y * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y) ∂volume) =
          ∫ y, (fun z => u (x-z) * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ z)
            (x-y) ∂volume := by
              apply integral_congr_ae
              filter_upwards with y
              rw [show x - (x-y) = y by abel]
      _ = ∫ y, u (x-y) * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ y ∂volume :=
        integral_sub_left_eq_self
          (fun z : GKEK.Phase d => u (x-z) * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ z)
          volume x
  have hleft :
      ∫ x, (∫ y, u (x-y) * GKEK.Internal.Cauchy.phaseMollifier φ₀ δ y ∂volume) *
        (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
      GKEK.OrdinaryPhaseTestPairing .forward
        (GKEK.Internal.Cauchy.phaseδInterior Set.univ δ.1) U γ ε
        (GKEK.Internal.Cauchy.phaseMollify φ₀ δ u) ψ := by
    unfold GKEK.OrdinaryPhaseTestPairing
    have hInterior : GKEK.Internal.Cauchy.phaseδInterior
        (Set.univ : Set (GKEK.Phase d)) δ.1 = Set.univ := by
      ext x
      simp [GKEK.Internal.Cauchy.phaseδInterior]
    rw [hInterior, setIntegral_univ]
    apply integral_congr_ae
    filter_upwards with x
    rw [← hconvU x]
  rw [hleft, hbase, hmeasure]
  have hsplit :
      (∫ x, ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative)) * ψ x ∂volume) -
        ∫ x, C x * ψ x ∂volume =
      ∫ x, (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative)) - C x) * ψ x
        ∂volume := by
          calc
            (∫ x, ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
              (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative)) * ψ x
              ∂volume) - ∫ x, C x * ψ x ∂volume =
                ∫ x, (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                  GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
                  (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                  GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative)) * ψ x -
                    C x * ψ x) ∂volume := (integral_sub hsourceInt' hCint').symm
            _ = ∫ x, (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.positive) -
                (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                GKEK.Internal.Cauchy.phaseMollifier φ₀ δ (x-y.1) ∂ν.negative)) - C x) * ψ x
                ∂volume := by
              apply integral_congr_ae
              filter_upwards with x
              ring
  have hCpair :
      (∫ x, ψ x * C x ∂volume) = ∫ x, C x * ψ x ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [hCpair, hsplit]

set_option linter.unusedVariables false in
/-- Mollification preserves the reweighted stationary measure equation and yields the local
commutator limits (the mollified measure equation step in the proof of Lemma
(ca:lem:kinetic-energy)). -/
theorem kineticEnergyMollifiedMeasureEquation
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (heq : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε u σ)
    (φ₀ : GKEK.Phase d → ℝ)
    (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (φ : ℝ → GKEK.Phase d → ℝ)
    (hφfixed : ∀ δ (hδ : 0 < δ) x,
      φ δ x = GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ x)
    (hφ : ∀ δ, 0 < δ → GKEK.IsPhaseTest (φ δ))
    (hφeven : ∀ δ, 0 < δ → ∀ x, φ δ (-x) = φ δ x)
    (hφunit : ∀ δ, 0 < δ → ∫ x, φ δ x ∂volume = 1)
    (hφsupp : ∀ δ, 0 < δ → tsupport (φ δ) ⊆ Metric.closedBall 0 δ) :
    ∃ ν : GKEK.SignedRadonMeasureOn Set.univ,
      GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν ∧
      (∀ ψ, GKEK.IsPhaseTest ψ →
        GKEK.signedRadonPairing σ
          (fun x => ψ x / GKEK.gibbsDensity U ε x) =
          GKEK.signedRadonPairing ν ψ) ∧
      ∃ C : ℝ → GKEK.Phase d → ℝ,
      ∃ F : ℝ → GKEK.Phase d → GKEK.Pos d,
      ∃ δ₀ : ℝ, 0 < δ₀ ∧
        (∀ δ, 0 < δ → δ < δ₀ → ∀ ψ, GKEK.IsPhaseTest ψ →
          ∫ x, (∫ y, u (x-y) * φ δ y ∂volume) *
              (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
            ∫ x, (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.positive) -
              (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.negative)) - C δ x) * ψ x ∂volume -
            ∫ x, inner ℝ (F δ x) (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume) ∧
        (∀ δ, 0 < δ → δ < δ₀ → ∀ K, IsCompact K →
          IntegrableOn (C δ) K volume ∧
          MemLp (F δ) (2 : ℝ≥0∞) (volume.restrict K)) ∧
        (∀ K, IsCompact K →
          Tendsto (fun δ => eLpNorm (C δ) 1 (volume.restrict K))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
          Tendsto (fun δ => eLpNorm (F δ) 2 (volume.restrict K))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
          ∀ η : ℝ, 0 < η → ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
            ∀ x ∈ K, |C δ x| < η) ∧
        (∀ δ, 0 < δ → ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
            φ δ (x-y.1) ∂ν.positive) -
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
            φ δ (x-y.1) ∂ν.negative))) ∧
        (∀ δ (hδ : 0 < δ) x,
          C δ x = GKEK.Internal.Cauchy.commutator
            (fun z => u z.2) .forward γ φ₀ ⟨δ, hδ⟩ 0 x) ∧
        (∀ δ (hδ : 0 < δ) x,
          F δ x = GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδ⟩
            (fun z => u z.2) 0 x) := by
  classical
  obtain ⟨ν, hν, hνpair⟩ :=
    kineticEnergyMollifiedMeasureEquationReweight U ε hUlip σ hσ
  let C : ℝ → GKEK.Phase d → ℝ :=
    kineticEnergyMollifiedMeasureEquationCommutatorFamily γ φ₀ u
  let F : ℝ → GKEK.Phase d → GKEK.Pos d :=
    kineticEnergyMollifiedMeasureEquationForceFamily U φ₀ u
  have hCidentity (δ : ℝ) (hδ : 0 < δ) (x : GKEK.Phase d) :
      C δ x = GKEK.Internal.Cauchy.commutator
        (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ ⟨δ, hδ⟩ 0 x := by
    dsimp [C, kineticEnergyMollifiedMeasureEquationCommutatorFamily]
    rw [dite_eq_left hδ]
  have hFidentity (δ : ℝ) (hδ : 0 < δ) (x : GKEK.Phase d) :
      F δ x = GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδ⟩
        (fun z : ℝ × GKEK.Phase d => u z.2) 0 x := by
    dsimp [F, kineticEnergyMollifiedMeasureEquationForceFamily]
    rw [dite_eq_left hδ]
  refine ⟨ν, hν, hνpair, C, F, 1, by norm_num, ?_, ?_, ?_, ?_, hCidentity, hFidentity⟩
  · intro δ hδ hδlt ψ hψ
    let S : Set (GKEK.Phase d) := tsupport ψ
    have hScompact : IsCompact S := hψ.2
    have hCfun : C δ = fun x => GKEK.Internal.Cauchy.commutator
        (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ ⟨δ, hδ⟩ 0 x := by
      funext x
      exact hCidentity δ hδ x
    have hCloc : IntegrableOn (C δ) S volume := by
      rw [hCfun]
      exact kineticEnergyMollifiedMeasureEquation_commutatorLocallyIntegrable
        hd γ hγ φ₀ hφ₀ u hu hbounded ⟨δ, hδ⟩ S hScompact
    obtain ⟨Bψ, hBψ0, hBψ⟩ :=
      kineticEnergyMollifiedMeasureEquation_continuousCompactSupportBound
        ψ hψ.1.continuous hScompact
    have hψAE : AEStronglyMeasurable ψ (volume.restrict S) :=
      hψ.1.continuous.aestronglyMeasurable.restrict
    have hψBound : ∀ᵐ x ∂(volume.restrict S), ‖ψ x‖ ≤ Bψ := by
      filter_upwards [ae_restrict_mem hScompact.measurableSet] with x hx
      simpa [Real.norm_eq_abs] using hBψ x
    have hprodOn : IntegrableOn (fun x => ψ x * C δ x) S volume :=
      hCloc.bdd_mul hψAE hψBound
    have hprodSupport : Function.support (fun x => ψ x * C δ x) ⊆ S := by
      intro x hx
      have hψne : ψ x ≠ 0 := by
        intro hz
        apply hx
        simp [hz]
      exact subset_closure (by simpa [Function.mem_support] using hψne)
    have hCψ : Integrable (fun x => ψ x * C δ x) volume :=
      (integrableOn_iff_integrable_of_support_subset hprodSupport).mp hprodOn
    have hid := kineticEnergyMollifiedMeasureEquation_stationaryIdentity
      U hUlip γ ε hγ hε u hu σ heq ν hν hνpair φ₀ hφ₀ ⟨δ, hδ⟩ ψ hψ
      (C δ) (F δ) (hCidentity δ hδ) (hFidentity δ hδ) hCψ
    simpa only [hφfixed δ hδ] using hid
  · intro δ hδ hδlt K hK
    constructor
    · have hCfun : C δ = fun x => GKEK.Internal.Cauchy.commutator
          (fun z : ℝ × GKEK.Phase d => u z.2) .forward γ φ₀ ⟨δ, hδ⟩ 0 x := by
        funext x
        exact hCidentity δ hδ x
      rw [hCfun]
      exact kineticEnergyMollifiedMeasureEquation_commutatorLocallyIntegrable
        hd γ hγ φ₀ hφ₀ u hu hbounded ⟨δ, hδ⟩ K hK
    · have hFfun : F δ = fun x => GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδ⟩
          (fun z : ℝ × GKEK.Phase d => u z.2) 0 x := by
        funext x
        exact hFidentity δ hδ x
      rw [hFfun]
      exact kineticEnergyMollifiedMeasureEquation_forceLocallyMemLp
        U hUlip φ₀ hφ₀ u hu hbounded ⟨δ, hδ⟩ K hK
  · intro K hK
    refine ⟨?_, ?_, ?_⟩
    · simpa [C] using kineticEnergyMollifiedMeasureEquation_commutatorNormTendsto
        hd γ hγ φ₀ hφ₀ u hu hbounded K hK
    · simpa [F] using kineticEnergyMollifiedMeasureEquation_forceNormTendsto
        hd U hUlip γ hγ φ₀ hφ₀ u hu hbounded K hK
    · intro η hη
      have huniform := kineticEnergyMollifiedMeasureEquation_commutatorUniformlySmallOn
        hd γ hγ φ₀ hφ₀ u hu K hK η hη
      filter_upwards [huniform, self_mem_nhdsWithin] with δ hsmall hδpos
      have hδpos' : 0 < δ := hδpos
      intro x hx
      rw [hCidentity δ hδpos' x]
      exact hsmall hδpos' x hx
  · intro δ hδ
    have hkernel := kineticEnergyMollifiedMeasureEquation_kernelData φ₀ hφ₀ ⟨δ, hδ⟩
    have hsmooth := kineticEnergyMollifiedMeasureEquation_jordanConvolutionSmooth
      ν hν (GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩) hkernel.1
    simpa only [hφfixed δ hδ] using hsmooth

end GKEK.Internal.Capacity
