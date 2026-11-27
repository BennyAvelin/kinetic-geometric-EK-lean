/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Tensor tests for stationary phase pairings
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Laplacian ENNReal

namespace GKEK.Internal.Cauchy

private noncomputable def localChainStationaryTensorTimeBump : ℝ → ℝ :=
  (⟨(1 / 2 : ℝ), 1, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)).normed volume

private theorem localChainStationaryTensorTimeBumpData :
    ContDiff ℝ ∞ localChainStationaryTensorTimeBump ∧
      HasCompactSupport localChainStationaryTensorTimeBump ∧
      (∫ t, localChainStationaryTensorTimeBump t ∂volume) = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (b.normed volume)
    exact b.contDiff_normed
  · change HasCompactSupport (b.normed volume)
    exact b.hasCompactSupport_normed
  · change (∫ t, b.normed volume t ∂volume) = 1
    exact b.integral_normed

private theorem localChainStationaryTensor_timeDerivative {d : ℕ}
    (τ : ℝ → ℝ) (χ : Phase d → ℝ) (t : ℝ) (x : Phase d) :
    GKEK.dT (fun z : ℝ × Phase d => τ z.1 * χ z.2) (t, x) =
      deriv τ t * χ x := by
  simp [GKEK.dT]

private theorem localChainStationaryTensor_spatialOperators {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (direction : KineticOperatorDirection)
    (τ : ℝ → ℝ) (χ : Phase d → ℝ) (hχ : IsPhaseTest χ)
    (t : ℝ) (x : Phase d) :
    (gibbsAdjointTestOperator direction U γ ε
        (fun z : ℝ × Phase d => τ z.1 * χ z.2) (t, x) =
      τ t * gibbsAdjointTestOperator direction U γ ε
        (fun z : ℝ × Phase d => χ z.2) (0, x)) ∧
    (spacetimeLebesgueAdjointFor direction U γ ε
        (fun z : ℝ × Phase d => τ z.1 * χ z.2) (t, x) =
      τ t * phaseLebesgueAdjointFor direction U γ ε
        χ x) := by
  have hqmap : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hpmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  let Fq : Pos d → ℝ := fun q => χ (Phase.mk q x.p)
  let Fp : Pos d → ℝ := fun p => χ (Phase.mk x.q p)
  have hFq : ContDiff ℝ ∞ Fq := hχ.1.comp hqmap
  have hFp : ContDiff ℝ ∞ Fp := hχ.1.comp hpmap
  have hgradQ : GKEK.gradQ (fun z : ℝ × Phase d => τ z.1 * χ z.2) (t, x) =
      τ t • GKEK.gradQ (fun z : ℝ × Phase d => χ z.2) (0, x) := by
    change gradient (fun q : Pos d => τ t * Fq q) x.q = _
    unfold gradient
    rw [fderiv_const_mul (hFq.differentiable (by simp) x.q) (τ t)]
    rw [map_smul]
    change τ t • gradient Fq x.q = τ t • gradient Fq x.q
    rfl
  have hgradP : GKEK.gradP (fun z : ℝ × Phase d => τ z.1 * χ z.2) (t, x) =
      τ t • GKEK.gradP (fun z : ℝ × Phase d => χ z.2) (0, x) := by
    change gradient (fun p : Pos d => τ t * Fp p) x.p = _
    unfold gradient
    rw [fderiv_const_mul (hFp.differentiable (by simp) x.p) (τ t)]
    rw [map_smul]
    change τ t • gradient Fp x.p = τ t • gradient Fp x.p
    rfl
  have hlap : GKEK.lapP (fun z : ℝ × Phase d => τ z.1 * χ z.2) (t, x) =
      τ t * GKEK.lapP (fun z : ℝ × Phase d => χ z.2) (0, x) := by
    change Δ (fun p : Pos d => τ t * Fp p) x.p = _
    have hfun : (fun p : Pos d => τ t * Fp p) = τ t • Fp := by
      funext p
      simp [smul_eq_mul]
    rw [hfun]
    have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ) (f := Fp)
      (x := x.p) (τ t) (hFp.contDiffAt.of_le (by norm_num))
    simpa [GKEK.lapP, Fp] using h
  constructor
  · cases direction <;>
      simp only [gibbsAdjointTestOperator, generator, adjOp, hgradQ, hgradP, hlap,
        inner_smul_right] <;> ring
  · cases direction <;>
      simp only [spacetimeLebesgueAdjointFor, phaseLebesgueAdjointFor,
        spatialLebesgueAdjointFor, spatialLebesgueAdjoint,
        spatialLebesgueAdjointOfAdjOp, hgradQ, hgradP, hlap,
        inner_smul_right] <;> ring

private theorem localChainStationaryTensor_gibbsIntegrableOnCompact {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (K : Set (Phase d))
    (hK : IsCompact K) (hU : ContinuousOn U (Phase.q '' K))
    (f g : Phase d → ℝ) (hf : Integrable f (volume.restrict K))
    (hg : AEStronglyMeasurable g (volume.restrict K))
    (hgbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ x ∂(volume.restrict K), ‖g x‖ ≤ C) :
    Integrable (fun x => f x * g x) ((gibbs U ε).restrict K) := by
  classical
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
  let ρext : Phase d → ℝ≥0∞ := K.piecewise ρ 0
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hUcomp : ContinuousOn (fun x : Phase d => U x.q) K := by
    apply hU.comp hq.continuousOn
    intro x hx
    exact ⟨x, hx, rfl⟩
  have hp : Continuous (Phase.p : Phase d → Pos d) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hkinetic : ContinuousOn (fun x : Phase d => ‖x.p‖ ^ 2 / 2) K :=
    ((((continuous_norm.comp hp).pow 2).div_const 2).continuousOn)
  have hham : ContinuousOn (fun x : Phase d => ham U x) K := by
    convert hUcomp.add hkinetic using 1
    ext x
    rfl
  have hρreal : ContinuousOn (fun x : Phase d => gibbsDensity U ε x) K := by
    change ContinuousOn (fun x : Phase d => Real.exp (-ham U x / ε)) K
    exact Real.continuous_exp.comp_continuousOn (hham.neg.div_const ε)
  have hρcont : ContinuousOn ρ K := by
    change ContinuousOn (fun x : Phase d => ENNReal.ofReal (gibbsDensity U ε x)) K
    exact ENNReal.continuous_ofReal.comp_continuousOn hρreal
  have hρextMeas : Measurable ρext := by
    exact hρcont.measurable_piecewise continuousOn_const hK.measurableSet
  have hρextAE : ρ =ᵐ[volume.restrict K] ρext := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simp [ρext, hx]
  have hρdens := weightedTestsEquivalencePhaseDensityOnCompact U ε hε K hU K hK
    (by intro x hx; exact hx)
  have hρmeasure : (gibbs U ε).restrict K =
      (volume.restrict K).withDensity ρ := by
    simpa [ρ] using hρdens.2
  have hρextmeasure : (volume.restrict K).withDensity ρ =
      (volume.restrict K).withDensity ρext :=
    withDensity_congr_ae hρextAE
  obtain ⟨Cρ₀, hCρ₀⟩ := hK.exists_bound_of_continuousOn hρreal
  let Cρ : ℝ := max Cρ₀ 0
  have hCρ : 0 ≤ Cρ := le_max_right _ _
  have hρbound : ∀ᵐ x ∂volume.restrict K, ‖(ρext x).toReal‖ ≤ Cρ := by
    apply ae_restrict_of_forall_mem hK.measurableSet
    intro x hx
    have hpos : 0 < gibbsDensity U ε x := by
      simp [gibbsDensity, Real.exp_pos]
    have hb : gibbsDensity U ε x ≤ Cρ := by
      calc
        gibbsDensity U ε x = ‖gibbsDensity U ε x‖ := by
          rw [Real.norm_eq_abs, abs_of_pos hpos]
        _ ≤ Cρ₀ := hCρ₀ x hx
        _ ≤ Cρ := le_max_left _ _
    simpa [ρext, hx, ρ, Real.norm_eq_abs, abs_of_pos hpos,
      ENNReal.toReal_ofReal hpos.le] using hb
  have hfg : Integrable (fun x => f x * g x) (volume.restrict K) := by
    obtain ⟨C, hC, hb⟩ := hgbound
    exact hf.mul_bdd hg hb
  have hρstrong : AEStronglyMeasurable (fun x => (ρext x).toReal)
      (volume.restrict K) := hρextMeas.ennreal_toReal.aestronglyMeasurable
  have hρmul : Integrable
      (fun x => (ρext x).toReal * (f x * g x)) (volume.restrict K) := by
    simpa only [mul_comm] using hfg.mul_bdd hρstrong hρbound
  have hρtop : ∀ᵐ x ∂volume.restrict K, ρext x < ⊤ := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp [ρext, hx, ρ]
    · simp [ρext, hx]
  have hwithDensity : Integrable (fun x => f x * g x)
      ((volume.restrict K).withDensity ρext) := by
    rw [integrable_withDensity_iff_integrable_smul' hρextMeas hρtop]
    simpa only [smul_eq_mul] using hρmul
  rw [hρmeasure, hρextmeasure]
  exact hwithDensity

private theorem localChainStationaryTensor_timeIntegrals :
    Integrable localChainStationaryTensorTimeBump volume ∧
      Integrable (deriv localChainStationaryTensorTimeBump) volume ∧
      (∫ t, deriv localChainStationaryTensorTimeBump t ∂volume) = 0 := by
  let τ := localChainStationaryTensorTimeBump
  have hτ := localChainStationaryTensorTimeBumpData
  have hτint : Integrable τ volume :=
    hτ.1.continuous.integrable_of_hasCompactSupport hτ.2.1
  have hτderivCont : Continuous (deriv τ) := hτ.1.continuous_deriv (by norm_num)
  have hτderivCompact : HasCompactSupport (deriv τ) := hτ.2.1.deriv
  have hτderivInt : Integrable (deriv τ) volume :=
    hτderivCont.integrable_of_hasCompactSupport hτderivCompact
  have hzero := TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (E := ℝ) (μ := volume) (hτ.1.of_le (by norm_num)) hτ.2.1 (1 : ℝ)
  have hderivEq : (fun t : ℝ => deriv τ t) = fun t => fderiv ℝ τ t (1 : ℝ) := by
    funext t
    exact (fderiv_apply_one_eq_deriv (f := τ) (x := t)).symm
  refine ⟨hτint, hτderivInt, ?_⟩
  rw [hderivEq]
  exact hzero

private theorem localChainStationaryTensor_integrableOn_of_compact
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (D K : Set X)
    (hD : MeasurableSet D) (hK : MeasurableSet K) (hKD : K ⊆ D)
    (g : X → ℝ) (hzero : ∀ x ∉ K, g x = 0)
    (hgK : Integrable g (μ.restrict K)) : Integrable g (μ.restrict D) := by
  have hEq : D.indicator g = K.indicator g := by
    funext x
    by_cases hxK : x ∈ K
    · simp [hxK, hKD hxK]
    · have hgx : g x = 0 := hzero x hxK
      by_cases hxD : x ∈ D <;> simp [hxK, hxD, hgx]
  have hKind : Integrable (K.indicator g) μ :=
    (integrable_indicator_iff hK).2 hgK
  have hDind : Integrable (D.indicator g) μ := by
    rw [hEq]
    exact hKind
  exact (integrable_indicator_iff hD).1 hDind

private theorem localChainStationaryTensor_productMeasure {d : ℕ}
    (μ : Measure (Phase d)) [SFinite μ] (D : Set (Phase d)) :
    (volume.prod μ).restrict ((Set.univ : Set ℝ) ×ˢ D) =
      volume.prod (μ.restrict D) := by
  rw [← Measure.prod_restrict (μ := (volume : Measure ℝ)) (ν := μ)
    (s := Set.univ) (t := D)]
  simp

private theorem localChainStationaryTensor_testSupport {d : ℕ}
    (τ : ℝ → ℝ) (χ : Phase d → ℝ) (hτ : HasCompactSupport τ)
    (hχ : HasCompactSupport χ) :
    HasCompactSupport (fun z : ℝ × Phase d => τ z.1 * χ z.2) ∧
      tsupport (fun z : ℝ × Phase d => τ z.1 * χ z.2) ⊆
        tsupport τ ×ˢ tsupport χ := by
  let ψ : ℝ × Phase d → ℝ := fun z => τ z.1 * χ z.2
  have htime : tsupport ψ ⊆ Prod.fst ⁻¹' tsupport τ := by
    change tsupport ((τ ∘ Prod.fst) * (χ ∘ Prod.snd)) ⊆ _
    exact tsupport_mul_subset_left.trans (tsupport_comp_subset_preimage τ continuous_fst)
  have hphase : tsupport ψ ⊆ Prod.snd ⁻¹' tsupport χ := by
    change tsupport ((τ ∘ Prod.fst) * (χ ∘ Prod.snd)) ⊆ _
    exact tsupport_mul_subset_right.trans (tsupport_comp_subset_preimage χ continuous_snd)
  have hprod : tsupport ψ ⊆ tsupport τ ×ˢ tsupport χ := by
    intro z hz
    exact ⟨htime hz, hphase hz⟩
  refine ⟨?_, hprod⟩
  change IsCompact (tsupport ψ)
  exact (hτ.isCompact.prod hχ.isCompact).of_isClosed_subset
    (isClosed_tsupport _) hprod

set_option linter.style.haveILetI false in
/-- A step in the proof of Lemma (ca:lem:local-chain-rule): lift a compactly supported phase test to
a normalized tensor test in time and preserve the ordinary and Gibbs-weighted operator pairings and
source integrals. -/
theorem local_chain_stationary_tensor_pairings {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (direction : KineticOperatorDirection) (D : Set (Phase d)) (hD : IsOpen D)
    (hUloc : LocallyLipschitzOn (projQ D) U)
    (f r : Phase d → ℝ) (hf : LocallyIntegrableOn f D volume)
    (hr : LocallyIntegrableOn r D volume)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ) (hχD : tsupport χ ⊆ D) :
    let V := (Set.univ : Set ℝ) ×ˢ D
    ∃ ψ : ℝ × Phase d → ℝ,
      IsSmoothCompactTimePhaseTest ψ ∧ tsupport ψ ⊆ V ∧
      OrdinaryParabolicTestPairing direction V U γ ε (fun z => f z.2) ψ =
        OrdinaryPhaseTestPairing direction D U γ ε f χ ∧
      GibbsWeightedParabolicTestPairing direction V U γ ε (fun z => f z.2) ψ =
        GibbsWeightedPhaseTestPairing direction D U γ ε f χ ∧
      (∫ z in V, r z.2 * ψ z ∂(volume.prod volume)) =
        (∫ x in D, r x * χ x ∂volume) ∧
      (∫ z in V, r z.2 * ψ z ∂(volume.prod (gibbs U ε))) =
        ∫ x in D, r x * χ x ∂gibbs U ε := by
  classical
  letI instCauchyStationaryTensorGibbsSFinite : SFinite (gibbs U ε) := by
    change SFinite (volume.withDensity fun x =>
      ENNReal.ofReal (Real.exp (-ham U x / ε)))
    infer_instance
  let τ : ℝ → ℝ := localChainStationaryTensorTimeBump
  let K : Set (Phase d) := tsupport χ
  let V : Set (ℝ × Phase d) := (Set.univ : Set ℝ) ×ˢ D
  let ψ : ℝ × Phase d → ℝ := fun z => τ z.1 * χ z.2
  let GW : Phase d → ℝ := fun x =>
    -gibbsAdjointTestOperator direction U γ ε (fun z => χ z.2) (0, x)
  let GO : Phase d → ℝ := fun x => -phaseLebesgueAdjointFor direction U γ ε χ x
  have hτdata : ContDiff ℝ ∞ τ ∧ HasCompactSupport τ ∧
      (∫ t, τ t ∂volume) = 1 := by
    simpa [τ] using localChainStationaryTensorTimeBumpData
  have hτIntegrals := localChainStationaryTensor_timeIntegrals
  have hτint : Integrable τ volume := by simpa [τ] using hτIntegrals.1
  have hτderivInt : Integrable (deriv τ) volume := by
    simpa [τ] using hτIntegrals.2.1
  have hτderivZero : (∫ t, deriv τ t ∂volume) = 0 := by
    simpa [τ] using hτIntegrals.2.2
  have hτderivNegZero : (∫ t, -deriv τ t ∂volume) = 0 := by
    calc
      (∫ t, -deriv τ t ∂volume) = -(∫ t, deriv τ t ∂volume) := integral_neg _
      _ = 0 := by rw [hτderivZero]; simp
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := hχD
  have hfK : Integrable f (volume.restrict K) :=
    hf.integrableOn_compact_subset hKD hK
  have hrK : Integrable r (volume.restrict K) :=
    hr.integrableOn_compact_subset hKD hK
  have hχMeas : Measurable χ := hχ.1.continuous.measurable
  obtain ⟨Cχ₀, hCχ₀⟩ := hK.exists_bound_of_continuousOn hχ.1.continuous.continuousOn
  let Cχ : ℝ := max Cχ₀ 0
  have hCχ : 0 ≤ Cχ := le_max_right _ _
  have hχbound : ∀ᵐ x ∂volume.restrict K, ‖χ x‖ ≤ Cχ := by
    apply ae_restrict_of_forall_mem hKmeas
    intro x hx
    exact (hCχ₀ x hx).trans (le_max_left _ _)
  have hχstrong : AEStronglyMeasurable χ (volume.restrict K) :=
    hχMeas.aestronglyMeasurable.restrict
  have hfχVol : Integrable (fun x => f x * χ x) (volume.restrict K) :=
    hfK.mul_bdd hχstrong hχbound
  have hrχVol : Integrable (fun x => r x * χ x) (volume.restrict K) :=
    hrK.mul_bdd hχstrong hχbound
  have hOpData := weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε D hD
    hUloc direction χ hχ hχD
  rcases hOpData with ⟨hGWmeas, hGOmeas, hGWsupport, hGOsupport,
    COp, hCOp, hOpBound⟩
  have hGWbound : ∀ᵐ x ∂volume.restrict K, ‖GW x‖ ≤ (COp : ℝ) :=
    hOpBound.mono fun x hx => hx.1
  have hGObound : ∀ᵐ x ∂volume.restrict K, ‖GO x‖ ≤ (COp : ℝ) :=
    hOpBound.mono fun x hx => hx.2
  have hGWzero : ∀ x ∉ K, GW x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hGWsupport (subset_tsupport GW (Function.mem_support.mpr hne)))
  have hGOzero : ∀ x ∉ K, GO x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hGOsupport (subset_tsupport GO (Function.mem_support.mpr hne)))
  have hGWstrong : AEStronglyMeasurable GW (volume.restrict K) :=
    hGWmeas.aestronglyMeasurable.restrict
  have hGOstrong : AEStronglyMeasurable GO (volume.restrict K) :=
    hGOmeas.aestronglyMeasurable.restrict
  have hfGWVol : Integrable (fun x => f x * GW x) (volume.restrict K) :=
    hfK.mul_bdd hGWstrong hGWbound
  have hfGOVol : Integrable (fun x => f x * GO x) (volume.restrict K) :=
    hfK.mul_bdd hGOstrong hGObound
  have hq : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hKq : Phase.q '' K ⊆ projQ D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  have hUonK : ContinuousOn U (Phase.q '' K) := hUloc.continuousOn.mono hKq
  have hχGibbs : Integrable (fun x => f x * χ x) ((gibbs U ε).restrict K) :=
    localChainStationaryTensor_gibbsIntegrableOnCompact U ε hε K hK hUonK f χ hfK
      hχstrong ⟨Cχ, hCχ, hχbound⟩
  have hχGibbsOn : Integrable (fun x => f x * χ x) ((gibbs U ε).restrict D) :=
    localChainStationaryTensor_integrableOn_of_compact (gibbs U ε) D K hD.measurableSet
      hKmeas hKD (fun x => f x * χ x) (by
        intro x hx
        have hχzero : χ x = 0 := by
          by_contra hne
          exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
        simp [hχzero]) hχGibbs
  have hrχGibbs : Integrable (fun x => r x * χ x) ((gibbs U ε).restrict K) :=
    localChainStationaryTensor_gibbsIntegrableOnCompact U ε hε K hK hUonK r χ hrK
      hχstrong ⟨Cχ, hCχ, hχbound⟩
  have hfGWGibbs : Integrable (fun x => f x * GW x) ((gibbs U ε).restrict K) :=
    localChainStationaryTensor_gibbsIntegrableOnCompact U ε hε K hK hUonK f GW hfK
      hGWstrong ⟨(COp : ℝ), by exact_mod_cast hCOp, hGWbound⟩
  have hfGWOn : Integrable (fun x => f x * GW x) ((gibbs U ε).restrict D) :=
    localChainStationaryTensor_integrableOn_of_compact (gibbs U ε) D K hD.measurableSet
      hKmeas hKD (fun x => f x * GW x) (by
        intro x hx
        rw [hGWzero x hx]
        simp) hfGWGibbs
  have hfGOOn : Integrable (fun x => f x * GO x) (volume.restrict D) :=
    localChainStationaryTensor_integrableOn_of_compact volume D K hD.measurableSet
      hKmeas hKD (fun x => f x * GO x) (by
        intro x hx
        rw [hGOzero x hx]
        simp) hfGOVol
  have hfχVolOn : Integrable (fun x => f x * χ x) (volume.restrict D) :=
    localChainStationaryTensor_integrableOn_of_compact volume D K hD.measurableSet
      hKmeas hKD (fun x => f x * χ x) (by
        intro x hx
        have hχzero : χ x = 0 := by
          by_contra hne
          exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
        simp [hχzero]) hfχVol
  have hrχVolOn : Integrable (fun x => r x * χ x) (volume.restrict D) :=
    localChainStationaryTensor_integrableOn_of_compact volume D K hD.measurableSet
      hKmeas hKD (fun x => r x * χ x) (by
        intro x hx
        have hχzero : χ x = 0 := by
          by_contra hne
          exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
        simp [hχzero]) hrχVol
  have hrχGibbsOn : Integrable (fun x => r x * χ x) ((gibbs U ε).restrict D) :=
    localChainStationaryTensor_integrableOn_of_compact (gibbs U ε) D K hD.measurableSet
      hKmeas hKD (fun x => r x * χ x) (by
        intro x hx
        have hχzero : χ x = 0 := by
          by_contra hne
          exact hx (subset_tsupport χ (Function.mem_support.mpr hne))
        simp [hχzero]) hrχGibbs
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞ ((τ ∘ Prod.fst) * (χ ∘ Prod.snd))
    exact (hτdata.1.comp contDiff_fst).mul (hχ.1.comp contDiff_snd)
  have hψsupport := localChainStationaryTensor_testSupport τ χ hτdata.2.1 hχ.2
  have hψtest : IsSmoothCompactTimePhaseTest ψ := by
    exact ⟨hψsmooth, hψsupport.1⟩
  have hψV : tsupport ψ ⊆ V := by
    intro z hz
    refine ⟨Set.mem_univ z.1, ?_⟩
    exact hχD (hψsupport.2 hz).2
  have htimeProduct : Integrable
      (fun z : ℝ × Phase d => -deriv τ z.1 * (f z.2 * χ z.2))
      (volume.prod (volume.restrict D)) :=
    hτderivInt.neg.mul_prod hfχVolOn
  have htimeWeightedProduct : Integrable
      (fun z : ℝ × Phase d => -deriv τ z.1 * (f z.2 * χ z.2))
      (volume.prod ((gibbs U ε).restrict D)) :=
    hτderivInt.neg.mul_prod hχGibbsOn
  have hspaceOrdinaryProduct : Integrable
      (fun z : ℝ × Phase d => τ z.1 * (f z.2 * GO z.2))
      (volume.prod (volume.restrict D)) := hτint.mul_prod hfGOOn
  have hspaceWeightedProduct : Integrable
      (fun z : ℝ × Phase d => τ z.1 * (f z.2 * GW z.2))
      (volume.prod ((gibbs U ε).restrict D)) := hτint.mul_prod hfGWOn
  have hsourceVolProduct : Integrable
      (fun z : ℝ × Phase d => τ z.1 * (r z.2 * χ z.2))
      (volume.prod (volume.restrict D)) := hτint.mul_prod hrχVolOn
  have hsourceGibbsProduct : Integrable
      (fun z : ℝ × Phase d => τ z.1 * (r z.2 * χ z.2))
      (volume.prod ((gibbs U ε).restrict D)) := hτint.mul_prod hrχGibbsOn
  have hsourceVol :
      (∫ z in V, r z.2 * ψ z ∂(volume.prod volume)) =
        (∫ x in D, r x * χ x ∂volume) := by
    rw [localChainStationaryTensor_productMeasure]
    have hfactor : (fun z : ℝ × Phase d => r z.2 * ψ z) =
        fun z => τ z.1 * (r z.2 * χ z.2) := by
      funext z
      simp [ψ, τ]
      ring
    rw [hfactor]
    have htensor := integral_prod_mul τ (fun x : Phase d => r x * χ x)
      (μ := volume) (ν := volume.restrict D)
    calc
      (∫ z, τ z.1 * (r z.2 * χ z.2) ∂(volume.prod (volume.restrict D))) =
          (∫ t, τ t ∂volume) * ∫ x in D, r x * χ x ∂volume := by
        simpa using htensor
      _ = ∫ x in D, r x * χ x ∂volume := by rw [hτdata.2.2]; simp
  have hsourceGibbs :
      (∫ z in V, r z.2 * ψ z ∂(volume.prod (gibbs U ε))) =
        ∫ x in D, r x * χ x ∂gibbs U ε := by
    rw [localChainStationaryTensor_productMeasure]
    have hfactor : (fun z : ℝ × Phase d => r z.2 * ψ z) =
        fun z => τ z.1 * (r z.2 * χ z.2) := by
      funext z
      simp [ψ, τ]
      ring
    rw [hfactor]
    have htensor := integral_prod_mul τ (fun x : Phase d => r x * χ x)
      (μ := volume) (ν := (gibbs U ε).restrict D)
    calc
      (∫ z, τ z.1 * (r z.2 * χ z.2) ∂(volume.prod ((gibbs U ε).restrict D))) =
          (∫ t, τ t ∂volume) * ∫ x in D, r x * χ x ∂gibbs U ε := by
        simpa using htensor
      _ = ∫ x in D, r x * χ x ∂gibbs U ε := by rw [hτdata.2.2]; simp
  have hpairOrdinary : OrdinaryParabolicTestPairing direction V U γ ε
      (fun z => f z.2) ψ = OrdinaryPhaseTestPairing direction D U γ ε f χ := by
    unfold OrdinaryParabolicTestPairing
    rw [localChainStationaryTensor_productMeasure]
    have hsplit : (fun z : ℝ × Phase d =>
        f z.2 * (-dT ψ z - spacetimeLebesgueAdjointFor direction U γ ε ψ z)) =
      fun z => -deriv τ z.1 * (f z.2 * χ z.2) + τ z.1 * (f z.2 * GO z.2) := by
      funext z
      have hsp := localChainStationaryTensor_spatialOperators U γ ε direction τ χ hχ
        z.1 z.2
      rw [localChainStationaryTensor_timeDerivative, hsp.2]
      simp [GO]
      ring
    rw [hsplit, integral_add htimeProduct hspaceOrdinaryProduct]
    have htensorTime := integral_prod_mul (fun t : ℝ => -deriv τ t)
      (fun x : Phase d => f x * χ x) (μ := volume) (ν := volume.restrict D)
    have htensorSpace := integral_prod_mul τ (fun x : Phase d => f x * GO x)
      (μ := volume) (ν := volume.restrict D)
    rw [htensorTime, htensorSpace, hτderivNegZero, hτdata.2.2]
    simp only [zero_mul, one_mul, zero_add]
    unfold OrdinaryPhaseTestPairing
    rfl
  have hpairWeighted : GibbsWeightedParabolicTestPairing direction V U γ ε
      (fun z => f z.2) ψ = GibbsWeightedPhaseTestPairing direction D U γ ε f χ := by
    unfold GibbsWeightedParabolicTestPairing
    rw [localChainStationaryTensor_productMeasure]
    have hsplit : (fun z : ℝ × Phase d =>
        f z.2 * (-dT ψ z - gibbsAdjointTestOperator direction U γ ε ψ z)) =
      fun z => -deriv τ z.1 * (f z.2 * χ z.2) + τ z.1 * (f z.2 * GW z.2) := by
      funext z
      have hsp := localChainStationaryTensor_spatialOperators U γ ε direction τ χ hχ
        z.1 z.2
      rw [localChainStationaryTensor_timeDerivative, hsp.1]
      simp [GW]
      ring
    rw [hsplit, integral_add htimeWeightedProduct hspaceWeightedProduct]
    have htensorTime := integral_prod_mul (fun t : ℝ => -deriv τ t)
      (fun x : Phase d => f x * χ x) (μ := volume)
        (ν := (gibbs U ε).restrict D)
    have htensorSpace := integral_prod_mul τ (fun x : Phase d => f x * GW x)
      (μ := volume) (ν := (gibbs U ε).restrict D)
    rw [htensorTime, htensorSpace, hτderivNegZero, hτdata.2.2]
    simp only [zero_mul, one_mul, zero_add]
    unfold GibbsWeightedPhaseTestPairing
    rfl
  refine ⟨ψ, hψtest, hψV, hpairOrdinary, hpairWeighted, hsourceVol, hsourceGibbs⟩

end GKEK.Internal.Cauchy

end
