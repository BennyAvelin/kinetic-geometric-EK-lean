/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient
public import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Global stationary kinetic energy -/

@[expose] public noncomputable section

set_option linter.style.haveILetI false

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private def stationaryEnergyCutoffProfile : ℝ → ℝ :=
  fun s => 1 - Real.smoothTransition (s - 1)

private theorem stationaryEnergyCutoffProfile_spec :
    ContDiff ℝ ∞ stationaryEnergyCutoffProfile ∧
      Antitone stationaryEnergyCutoffProfile ∧
      (∀ s, 0 ≤ s → 0 ≤ stationaryEnergyCutoffProfile s ∧
        stationaryEnergyCutoffProfile s ≤ 1) ∧
      (∀ s, s ∈ Icc (0 : ℝ) 1 → stationaryEnergyCutoffProfile s = 1) ∧
      (∀ s, 2 ≤ s → stationaryEnergyCutoffProfile s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  · intro a b hab
    dsimp [stationaryEnergyCutoffProfile]
    have h := Real.smoothTransition.monotone (sub_le_sub_right hab 1)
    linarith
  · intro s hs
    dsimp [stationaryEnergyCutoffProfile]
    constructor <;> linarith [Real.smoothTransition.le_one (s - 1),
      Real.smoothTransition.nonneg (s - 1)]
  · intro s hs
    dsimp [stationaryEnergyCutoffProfile]
    rw [Real.smoothTransition.zero_of_nonpos]
    · ring
    · linarith [hs.2]
  · intro s hs
    dsimp [stationaryEnergyCutoffProfile]
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    · linarith

private theorem stationaryEnergyConfigurationMollifier {d : ℕ} :
    ∃ ϑ : GKEK.Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1 := by
  let b : ContDiffBump (0 : GKEK.Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : GKEK.Pos d → ℝ := b.normed volume
  have hts : tsupport ϑ = Metric.closedBall (0 : GKEK.Pos d) 1 := by
    rw [show ϑ = b.normed volume by rfl]
    rw [ContDiffBump.tsupport_normed_eq]
  refine ⟨ϑ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffBump.contDiff_normed b
  · exact ContDiffBump.hasCompactSupport_normed b
  · intro q
    exact ContDiffBump.nonneg_normed b q
  · intro q
    exact ContDiffBump.normed_neg b q
  · rw [hts]
  · exact ContDiffBump.integral_normed b

private theorem stationaryEnergyAdjointZeroOutsideSupport {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (χ : GKEK.Phase d → ℝ)
    {x : GKEK.Phase d}
    (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hnhds : (tsupport χ)ᶜ ∈ 𝓝 x :=
    (isClosed_tsupport χ).isOpen_compl.mem_nhds hx
  have hqcont : Continuous (fun q : GKEK.Pos d => GKEK.Phase.mk q x.p) := by
    change Continuous (fun q : GKEK.Pos d => WithLp.toLp 2 (q, x.p))
    exact (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).symm.continuous_toFun.comp
      (continuous_id.prodMk continuous_const)
  have hpcont : Continuous (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change Continuous (fun p : GKEK.Pos d => WithLp.toLp 2 (x.q, p))
    exact (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).symm.continuous_toFun.comp
      (continuous_const.prodMk continuous_id)
  have hqeq : (fun q : GKEK.Pos d => χ (GKEK.Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      (fun _ => 0) := by
    filter_upwards [hqcont.continuousAt.preimage_mem_nhds hnhds] with q hq
    have hnot : GKEK.Phase.mk q x.p ∉ Function.support χ := by
      intro hmem
      exact hq (subset_tsupport χ hmem)
    simpa [Function.support] using hnot
  have hpeq : (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun _ => 0) := by
    filter_upwards [hpcont.continuousAt.preimage_mem_nhds hnhds] with p hp
    have hnot : GKEK.Phase.mk x.q p ∉ Function.support χ := by
      intro hmem
      exact hp (subset_tsupport χ hmem)
    simpa [Function.support] using hnot
  have hqgrad : GKEK.gradQ (fun z => χ z.2) (0, x) = 0 := by
    change gradient (fun q : GKEK.Pos d => χ (GKEK.Phase.mk q x.p)) x.q = 0
    have hderiv : HasFDerivAt (fun q : GKEK.Pos d => χ (GKEK.Phase.mk q x.p))
        (0 : GKEK.Pos d →L[ℝ] ℝ) x.q :=
      (hasFDerivAt_const (0 : ℝ) x.q).congr_of_eventuallyEq hqeq
    have hgrad : HasGradientAt
        (fun q : GKEK.Pos d => χ (GKEK.Phase.mk q x.p)) 0 x.q := by
      simpa using hderiv.hasGradientAt
    exact hgrad.gradient
  have hpgrad : GKEK.gradP (fun z => χ z.2) (0, x) = 0 := by
    change gradient (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) x.p = 0
    have hderiv : HasFDerivAt (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p))
        (0 : GKEK.Pos d →L[ℝ] ℝ) x.p :=
      (hasFDerivAt_const (0 : ℝ) x.p).congr_of_eventuallyEq hpeq
    have hgrad : HasGradientAt
        (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) 0 x.p := by
      simpa using hderiv.hasGradientAt
    exact hgrad.gradient
  have hlap : GKEK.lapP (fun z => χ z.2) (0, x) = 0 := by
    change Δ (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) x.p = 0
    have hlap' := (InnerProductSpace.laplacian_congr_nhds hpeq).self_of_nhds
    simpa using hlap'
  simp [GKEK.adjOp, hqgrad, hpgrad, hlap]

private theorem stationaryEnergyIntegralRestrict {d : ℕ} {μ : Measure (GKEK.Phase d)}
    (K : Set (GKEK.Phase d)) (hK : MeasurableSet K) (f : GKEK.Phase d → ℝ)
    (hzero : ∀ x, x ∉ K → f x = 0) :
    (∫ x, f x ∂μ) = ∫ x in K, f x ∂μ := by
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [hx, hzero x hx]

private theorem stationaryEnergyGibbsLeVolume {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity 1 := by
      apply withDensity_mono
      filter_upwards with x
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      calc
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)) ≤ ENNReal.ofReal 1 :=
          ENNReal.ofReal_le_ofReal hexp
        _ = 1 := by norm_num
    _ = volume := withDensity_one

private theorem stationaryEnergySublevelCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) {R : ℝ} (hR : 0 < R) :
    IsCompact {x : GKEK.Phase d | GKEK.ham U x ≤ 2 * R} := by
  obtain ⟨c, C, hc, hC, hconf⟩ := hConf
  let M : ℝ := Real.sqrt ((2 * R + C) / c + 4 * R)
  have hhamCont : Continuous (GKEK.ham U) := by
    have hUcont : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    unfold GKEK.ham
    fun_prop
  have hclosed : IsClosed {x : GKEK.Phase d | GKEK.ham U x ≤ 2 * R} :=
    isClosed_le hhamCont continuous_const
  apply (isCompact_closedBall (0 : GKEK.Phase d) M).of_isClosed_subset hclosed
  intro x hx
  have hq : ‖x.q‖ ^ 2 ≤ (2 * R + C) / c := by
    have hlow := hconf x.q
    have hUle : U x.q ≤ 2 * R := by
      have hp0 : 0 ≤ ‖x.p‖ ^ 2 / 2 := by positivity
      change U x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hx
      linarith
    have hsq : c * ‖x.q‖ ^ 2 ≤ 2 * R + C := by linarith
    apply (le_div_iff₀ hc).2
    calc
      ‖x.q‖ ^ 2 * c = c * ‖x.q‖ ^ 2 := by ring
      _ ≤ 2 * R + C := hsq
  have hp : ‖x.p‖ ^ 2 ≤ 4 * R := by
    have hham := hx
    change U x.q + ‖x.p‖ ^ 2 / 2 ≤ 2 * R at hham
    have hpos := hU0 x.q
    nlinarith [sq_nonneg ‖x.p‖]
  have hnormsq : ‖x‖ ^ 2 ≤ (2 * R + C) / c + 4 * R := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simpa [GKEK.Phase.q, GKEK.Phase.p] using
      (show ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 ≤ (2 * R + C) / c + 4 * R by nlinarith)
  have hrad0 : 0 ≤ (2 * R + C) / c + 4 * R := by positivity
  have hrad : ‖x‖ ≤ M := by
    apply (sq_le_sq₀ (norm_nonneg x) (Real.sqrt_nonneg _)).1
    simpa [M, Real.sq_sqrt hrad0] using hnormsq
  simpa [Metric.mem_closedBall, dist_eq_norm] using hrad

private theorem stationaryEnergyCutoffIdentity {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (w r : GKEK.Phase d → ℝ)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r)
    (hbounded : EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r)
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ w G)
    (R : ℝ) (hR : 1 ≤ R) :
    Integrable (fun x =>
      GKEK.hamiltonianCutoff stationaryEnergyCutoffProfile U R x * ‖G x‖ ^ 2)
        (GKEK.gibbs U ε) ∧
    Integrable (GKEK.hamiltonianCutoffLimitOperatorValue
      stationaryEnergyCutoffProfile U γ ε R) (GKEK.gibbs U ε) ∧
    γ * ε * ∫ x, GKEK.hamiltonianCutoff stationaryEnergyCutoffProfile U R x *
        ‖G x‖ ^ 2 ∂GKEK.gibbs U ε =
      ∫ x, GKEK.hamiltonianCutoff stationaryEnergyCutoffProfile U R x *
        (w x * r x) ∂GKEK.gibbs U ε +
      (1 / 2) * ∫ x,
        w x ^ 2 * GKEK.hamiltonianCutoffLimitOperatorValue
          stationaryEnergyCutoffProfile U γ ε R x ∂GKEK.gibbs U ε := by
  classical
  rcases stationaryEnergyCutoffProfile_spec with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  obtain ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, _hϑsupport, hϑmass⟩ :=
    stationaryEnergyConfigurationMollifier (d := d)
  let β : ℝ → ℝ := fun y => (1 / 2) * y ^ 2
  have hβ : ContDiff ℝ 2 β := by
    simpa [β] using (contDiff_const.mul (contDiff_id.pow 2))
  have hderivβ : deriv β = id := by
    funext y
    simp [β]
  have hderiv2β : deriv (deriv β) = fun _ : ℝ => 1 := by
    rw [hderivβ]
    funext y
    simp
  have hwVol : MemLp w ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.1
  have hrVol : MemLp r ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2
  have hwLocBounded : GKEK.LocallyEssentiallyBoundedOn volume Set.univ w := by
    intro K hK _hKsub
    change MemLp w ⊤ (volume.restrict K)
    exact hwVol.mono_measure Measure.restrict_le_self
  have hLipOn : LocallyLipschitzOn (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U := by
    have hLipAll : LocallyLipschitzOn (Set.univ : Set (GKEK.Pos d)) U := by
      simpa [LocallyLipschitzOn, LocallyLipschitz] using hLip
    exact hLipAll.mono (Set.subset_univ _)
  have hlocalL2 :=
    pdeKineticEvolutionStationaryLocalGradient_localL2 w r hbounded
  have hrLoc : LocallyMemLpOn volume Set.univ r := hlocalL2.2
  have hweakPairing : ∀ χ, GKEK.IsPhaseTest χ → tsupport χ ⊆ Set.univ →
      GKEK.OrdinaryPhaseTestPairing .forward Set.univ U γ ε w χ =
        ∫ x in Set.univ, r x * χ x ∂volume := by
    intro χ hχ hχsupport
    simpa [GKEK.OrdinaryPhaseTestPairing] using hw.2.2.2 χ hχ hχsupport
  have hrenorm := (localChainRule U γ ε hγ hε .forward β hβ).2
    Set.univ isOpen_univ hLipOn w r G hwLocBounded hrLoc hG hweakPairing
  have hrenormWeighted : ∀ χ, GKEK.IsPhaseTest χ → tsupport χ ⊆ Set.univ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
          (fun x => β (w x)) χ =
        ∫ x in Set.univ,
          (w x * r x - γ * ε * ‖G x‖ ^ 2) * χ x ∂GKEK.gibbs U ε := by
    intro χ hχ hχsupport
    have h := hrenorm.2 χ hχ hχsupport
    rw [hderiv2β, hderivβ] at h
    simpa [β, pow_two, mul_comm, mul_left_comm, mul_assoc] using h
  let χR : GKEK.Phase d → ℝ :=
    fun x => GKEK.hamiltonianCutoff stationaryEnergyCutoffProfile U R x
  let Uj : ℕ → GKEK.Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → GKEK.Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff stationaryEnergyCutoffProfile (Uj j) R x
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf
    stationaryEnergyCutoffProfile hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass R
    (lt_of_lt_of_le zero_lt_one hR)
  dsimp only [χR, χRj, Uj] at happ
  rcases happ with ⟨Kcut, hKcut, hKU, hKj, _hvalue, huniform, _hmomentum,
    _htransportZero, _htransportFormula, _htransportL2, _htransportPairing,
    _hmonotone, _hcutoffLimit⟩
  let S : Set (GKEK.Phase d) := {x | GKEK.ham U x ≤ 2 * R}
  let K : Set (GKEK.Phase d) := Kcut ∪ S
  have hK : IsCompact K := by
    exact hKcut.union (stationaryEnergySublevelCompact U hLip hU0 hConf
      (lt_of_lt_of_le zero_lt_one hR))
  have hKU' : tsupport χR ⊆ K := hKU.trans (subset_union_left)
  have hχzeroOutsideK (x : GKEK.Phase d) (hx : x ∉ K) : χR x = 0 := by
    have hxχ : x ∉ tsupport χR := fun h => hx (hKU' h)
    have hnot : x ∉ Function.support χR := fun h => hxχ (subset_tsupport _ h)
    simpa [Function.support] using hnot
  have hKj' : ∀ j, tsupport (χRj j) ⊆ K ∧ GKEK.IsPhaseTest (χRj j) := by
    intro j
    exact ⟨(hKj j).1.trans subset_union_left, (hKj j).2⟩
  have hKmeas : MeasurableSet K := hK.measurableSet
  obtain ⟨Ccut, _hCcutNonneg, hCcut⟩ := kineticCutoffBounds hd γ ε hγ hε
    stationaryEnergyCutoffProfile hχsmooth hχmono hχrange hχone hχzero
  obtain ⟨_hcutGrad, hcutPointwise, _hcutIntegral, hcutTendsto⟩ :=
    hCcut U hLip hU0 hConf R hR
  let hLimitOp : GKEK.Phase d → ℝ := fun x =>
    GKEK.hamiltonianCutoffLimitOperatorValue stationaryEnergyCutoffProfile U γ ε R x
  have hLimitOpZeroOutside (x : GKEK.Phase d) (hx : x ∉ K) : hLimitOp x = 0 := by
    have hxS : x ∉ S := fun hxS => hx (Or.inr hxS)
    have hnotShell : ¬ (R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R) := by
      intro hs
      exact hxS hs.2
    have hzero : Set.indicator
        {x : GKEK.Phase d | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}
        (fun _ => (1 : ℝ)) x = 0 := by
      simp [Set.indicator, hnotShell]
    have hbound := hcutPointwise x
    have hzero' : |hLimitOp x| ≤ 0 := by
      calc
        |hLimitOp x| ≤ Ccut * Set.indicator
            {x : GKEK.Phase d | R ≤ GKEK.ham U x ∧ GKEK.ham U x ≤ 2 * R}
            (fun _ => (1 : ℝ)) x := by
          change |GKEK.hamiltonianCutoffLimitOperatorValue
            stationaryEnergyCutoffProfile U γ ε R x| ≤ _
          exact hbound
        _ = 0 := by simp [hzero]
    exact abs_eq_zero.mp (le_antisymm hzero' (abs_nonneg _))
  have hGibbsLe : μ ≤ volume := by
    simpa [μ] using stationaryEnergyGibbsLeVolume U ε hε hU0
  have hGlocal : MemLp G 2 (volume.restrict K) :=
    hG.2.2.2.1 K hK (subset_univ K)
  have hGlocalμ : MemLp G 2 (μ.restrict K) :=
    hGlocal.mono_measure (Measure.restrict_mono_measure hGibbsLe K)
  have hwrGlobal : MemLp (fun x => w x * r x) ⊤ μ := by
    have hwμ : MemLp w ⊤ μ := hwVol.mono_measure hGibbsLe
    have hrμ : MemLp r ⊤ μ := hrVol.mono_measure hGibbsLe
    exact MemLp.mul hwμ hrμ
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hmass
  letI cStationaryEnergyGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  letI cStationaryEnergyGibbsKFinite : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_of_le μ Measure.restrict_le_self
  have hGsqLocal : Integrable (fun x => ‖G x‖ ^ 2) (μ.restrict K) := by
    exact (memLp_two_iff_integrable_sq_norm hGlocalμ.aestronglyMeasurable).mp hGlocalμ
  have hwrGlobalInt : Integrable (fun x => w x * r x) μ := by
    exact memLp_one_iff_integrable.mp (hwrGlobal.mono_exponent (by norm_num))
  have hwrLocalInt : Integrable (fun x => w x * r x) (μ.restrict K) :=
    hwrGlobalInt.mono_measure Measure.restrict_le_self
  have hsource : Integrable
      (fun x => w x * r x - γ * ε * ‖G x‖ ^ 2) (μ.restrict K) := by
    exact hwrLocalInt.sub (hGsqLocal.const_mul (γ * ε))
  letI cStationaryEnergyVolumeKFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hwLocal : MemLp w ⊤ (volume.restrict K) :=
    hwVol.mono_measure Measure.restrict_le_self
  have hβwLocalLp : MemLp (fun x => β (w x)) ⊤ (volume.restrict K) := by
    have hwsq : MemLp (fun x => w x * w x) ⊤ (volume.restrict K) :=
      MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hwLocal hwLocal
    have hscaled := hwsq.const_mul (1 / 2 : ℝ)
    simpa [β, pow_two, mul_comm, mul_left_comm, mul_assoc] using hscaled
  have hβwLocalInt : Integrable (fun x => β (w x)) (volume.restrict K) := by
    exact memLp_one_iff_integrable.mp (hβwLocalLp.mono_exponent (by norm_num))
  have hβwLocallyIntegrable : LocallyIntegrableOn (fun x => β (w x)) K volume := by
    have hβwOn : IntegrableOn (fun x => β (w x)) K volume := by
      simpa [IntegrableOn] using hβwLocalInt
    exact hβwOn.locallyIntegrableOn
  have hAdmissible := kineticCutoffBoundsAdmissibleTest hd U γ ε hγ hε hLip
    hU0 hConf stationaryEnergyCutoffProfile hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass R
    (lt_of_lt_of_le zero_lt_one hR) K hK
    (fun j => (hKj' j).1) hKU'
  let σ0 : GKEK.SignedRadonMeasureOn K :=
    ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
      Measure.MutuallySingular.zero_left⟩
  have hAdmissibleAfterSigma := hAdmissible.2 σ0
  have hAdmissibleAfterSecondSigma := hAdmissibleAfterSigma.2 σ0
  have hAdmissibleAfterCoordinate := hAdmissibleAfterSecondSigma ⟨0, by omega⟩
  have hOpLimit :=
    (hAdmissibleAfterCoordinate.2.2 (fun x => β (w x)) hβwLocallyIntegrable).2.2
  have hcutoffMeas (j : ℕ) : Measurable (χRj j) := by
    have htest := (hKj' j).2
    exact htest.1.continuous.measurable
  have hcutoffLimitMeas : Measurable χR := by
    have hUcont : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      fun_prop
    dsimp [χR, GKEK.hamiltonianCutoff]
    exact (hχsmooth.continuous.comp (hham.div_const R)).measurable
  have hLimitOpCont : Continuous hLimitOp := by
    have hUcont : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      fun_prop
    have hχ' : ContDiff ℝ ∞ (deriv stationaryEnergyCutoffProfile) :=
      (contDiff_infty_iff_deriv.mp hχsmooth).2
    have hχ'' : ContDiff ℝ ∞ (deriv (deriv stationaryEnergyCutoffProfile)) :=
      (contDiff_infty_iff_deriv.mp hχ').2
    have hχ'cont : Continuous (deriv stationaryEnergyCutoffProfile) :=
      hχsmooth.continuous_deriv (n := ∞) (by norm_num)
    have hχ''cont : Continuous (deriv (deriv stationaryEnergyCutoffProfile)) :=
      hχ'.continuous_deriv (n := ∞) (by norm_num)
    have hs : Continuous (fun x : GKEK.Phase d => GKEK.ham U x / R) :=
      hham.div_const R
    have hChiPrimeShell : Continuous
        (fun x : GKEK.Phase d => deriv stationaryEnergyCutoffProfile (GKEK.ham U x / R)) :=
      hχ'cont.comp hs
    have hChiSecondShell : Continuous
        (fun x : GKEK.Phase d => deriv (deriv stationaryEnergyCutoffProfile)
          (GKEK.ham U x / R)) := hχ''cont.comp hs
    have hpNorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := by
      fun_prop
    dsimp [hLimitOp, GKEK.hamiltonianCutoffLimitOperatorValue]
    have hterm1 : Continuous (fun x : GKEK.Phase d =>
        γ * deriv stationaryEnergyCutoffProfile (GKEK.ham U x / R) *
          ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R) := by
      exact ((continuous_const.mul hChiPrimeShell).mul
        (continuous_const.sub hpNorm)).div_const R
    have hterm2 : Continuous (fun x : GKEK.Phase d =>
        γ * ε * deriv (deriv stationaryEnergyCutoffProfile) (GKEK.ham U x / R) *
          ‖x.p‖ ^ 2 / R ^ 2) := by
      exact (((continuous_const.mul continuous_const).mul hChiSecondShell).mul
        hpNorm).div_const (R ^ 2)
    exact hterm1.add hterm2
  obtain ⟨Mop, hMop⟩ := hK.exists_bound_of_continuousOn hLimitOpCont.continuousOn
  have hLimitOpMem : MemLp hLimitOp ⊤ (μ.restrict K) := by
    apply MemLp.of_bound hLimitOpCont.measurable.aestronglyMeasurable (max Mop 0)
    filter_upwards [ae_restrict_mem hKmeas] with x hx
    exact (hMop x hx).trans (le_max_left _ _)
  have hLimitOpInt : Integrable hLimitOp (μ.restrict K) := by
    exact memLp_one_iff_integrable.mp (hLimitOpMem.mono_exponent (by norm_num))
  have hβwμLp : MemLp (fun x => β (w x)) ⊤ (μ.restrict K) :=
    hβwLocalLp.mono_measure (Measure.restrict_mono_measure hGibbsLe K)
  have hβwLimitOpInt : Integrable
      (fun x => β (w x) * hLimitOp x) (μ.restrict K) := by
    have h := hLimitOpInt.mul_of_top_right hβwμLp
    convert h using 1
  have hUjNonneg (j : ℕ) (q : GKEK.Pos d) : 0 ≤ Uj j q := by
    simp only [Uj, smoothedPotential]
    apply integral_nonneg
    intro y
    exact mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)
  have hcutoffRange (j : ℕ) (x : GKEK.Phase d) : 0 ≤ χRj j x ∧ χRj j x ≤ 1 := by
    have hham : 0 ≤ GKEK.ham (Uj j) x := by
      rw [GKEK.ham]
      exact add_nonneg (hUjNonneg j x.q) (by positivity)
    have h := hχrange (GKEK.ham (Uj j) x / R)
      (div_nonneg hham (le_trans zero_le_one hR))
    simpa [χRj, GKEK.hamiltonianCutoff] using h
  have hcutoffRangeLimit (x : GKEK.Phase d) : 0 ≤ χR x ∧ χR x ≤ 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have h := hχrange (GKEK.ham U x / R)
      (div_nonneg hham (le_trans zero_le_one hR))
    simpa [χR, GKEK.hamiltonianCutoff] using h
  have hχpoint (x : GKEK.Phase d) : Tendsto (fun j => χRj j x) atTop (𝓝 (χR x)) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [huniform δ hδ] with j hj
    simpa [Real.dist_eq] using hj x
  have hsourceConvergence : Tendsto
      (fun j => ∫ x in K,
        (w x * r x - γ * ε * ‖G x‖ ^ 2) * χRj j x ∂μ) atTop
      (𝓝 (∫ x in K,
        (w x * r x - γ * ε * ‖G x‖ ^ 2) * χR x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => ‖w x * r x - γ * ε * ‖G x‖ ^ 2‖)
    · intro j
      exact (hsource.aestronglyMeasurable.mul (hcutoffMeas j).aestronglyMeasurable)
    · exact hsource.norm
    · intro j
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [(hcutoffRange j x).1, (hcutoffRange j x).2]
    · filter_upwards [] with x
      exact (hχpoint x).const_mul (w x * r x - γ * ε * ‖G x‖ ^ 2)
  have hoperatorZero (j : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) :
      GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) = 0 := by
    apply stationaryEnergyAdjointZeroOutsideSupport U γ ε (χRj j)
    intro hxχ
    exact hx ((hKj' j).1 hxχ)
  have hoperatorRestrict (j : ℕ) :
      (∫ x, β (w x) * GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ) =
        ∫ x in K, β (w x) *
          GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ := by
    apply stationaryEnergyIntegralRestrict K hKmeas
    intro x hx
    rw [hoperatorZero j x hx]
    ring
  have hsourceRestrict (j : ℕ) :
      (∫ x, (w x * r x - γ * ε * ‖G x‖ ^ 2) * χRj j x ∂μ) =
        ∫ x in K, (w x * r x - γ * ε * ‖G x‖ ^ 2) * χRj j x ∂μ := by
    apply stationaryEnergyIntegralRestrict K hKmeas
    intro x hx
    have hxχ : x ∉ tsupport (χRj j) := fun h => hx ((hKj' j).1 h)
    have hzero : χRj j x = 0 := by
      have hnot : x ∉ Function.support (χRj j) := fun h => hxχ (subset_tsupport _ h)
      simpa [Function.support] using hnot
    rw [hzero]
    ring
  have hcutoffEquation (j : ℕ) :
      -(∫ x in K, β (w x) *
          GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ) =
        ∫ x in K,
          (w x * r x - γ * ε * ‖G x‖ ^ 2) * χRj j x ∂μ := by
    have h := hrenormWeighted (χRj j) (hKj j).2 (subset_univ _)
    have hglobal :
        -(∫ x, β (w x) *
          GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ) =
          ∫ x, (w x * r x - γ * ε * ‖G x‖ ^ 2) * χRj j x ∂μ := by
      have hp : (∫ x, β (w x) *
          (-GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)) ∂μ) =
          ∫ x, (w x * r x - γ * ε * ‖G x‖ ^ 2) * χRj j x ∂μ := by
        simpa [GKEK.GibbsWeightedPhaseTestPairing,
          GKEK.gibbsAdjointTestOperator] using h
      calc
        -(∫ x, β (w x) *
            GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ) =
            ∫ x, β (w x) *
              (-GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)) ∂μ := by
          rw [← integral_neg]
          congr 1
          ext x
          ring
        _ = _ := hp
    rw [hoperatorRestrict j, hsourceRestrict j] at hglobal
    exact hglobal
  have hoperatorLimit : Tendsto
      (fun j => ∫ x in K, β (w x) *
        GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ) atTop
      (𝓝 (∫ x in K, β (w x) *
        GKEK.hamiltonianCutoffLimitOperatorValue stationaryEnergyCutoffProfile
          U γ ε R x ∂μ)) := by
    exact hOpLimit
  have hidentityLimit :
      -(∫ x in K, β (w x) *
        GKEK.hamiltonianCutoffLimitOperatorValue stationaryEnergyCutoffProfile
          U γ ε R x ∂μ) =
      ∫ x in K, (w x * r x - γ * ε * ‖G x‖ ^ 2) * χR x ∂μ := by
    have hleft := hoperatorLimit.neg
    have hleft' : Tendsto
        (fun j => -(∫ x in K, β (w x) *
          GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ)) atTop
        (𝓝 (-(∫ x in K, β (w x) *
          GKEK.hamiltonianCutoffLimitOperatorValue stationaryEnergyCutoffProfile
            U γ ε R x ∂μ))) := by
      simpa using hleft
    have hright := hsourceConvergence
    have hleftEqRight : (fun j => -(∫ x in K, β (w x) *
          GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x) ∂μ)) =ᶠ[atTop]
        (fun j => ∫ x in K,
          (w x * r x - γ * ε * ‖G x‖ ^ 2) * χRj j x ∂μ) := by
      filter_upwards [] with j
      exact hcutoffEquation j
    have hleft' := hleft'.congr' hleftEqRight
    exact tendsto_nhds_unique hleft' hright
  have hidentityLimit' :
      γ * ε * ∫ x in K, χR x * ‖G x‖ ^ 2 ∂μ =
        ∫ x in K, χR x * (w x * r x) ∂μ +
          (1 / 2) * ∫ x in K,
            w x ^ 2 * GKEK.hamiltonianCutoffLimitOperatorValue
              stationaryEnergyCutoffProfile U γ ε R x ∂μ := by
    have hχbound : ∀ᵐ x ∂(μ.restrict K), ‖χR x‖ ≤ 1 := by
      filter_upwards [] with x
      rw [Real.norm_eq_abs]
      apply abs_le.mpr
      constructor <;> linarith [(hcutoffRangeLimit x).1, (hcutoffRangeLimit x).2]
    have hwrχInt : Integrable (fun x => w x * r x * χR x) (μ.restrict K) :=
      hwrLocalInt.mul_bdd hcutoffLimitMeas.aestronglyMeasurable hχbound (c := 1)
    have hGχInt : Integrable (fun x => ‖G x‖ ^ 2 * χR x) (μ.restrict K) :=
      hGsqLocal.mul_bdd hcutoffLimitMeas.aestronglyMeasurable hχbound (c := 1)
    have hsourceRewrite :
        (∫ x in K, (w x * r x - γ * ε * ‖G x‖ ^ 2) * χR x ∂μ) =
          (∫ x in K, χR x * (w x * r x) ∂μ) -
            γ * ε * ∫ x in K, χR x * ‖G x‖ ^ 2 ∂μ := by
      calc
        _ = ∫ x in K, (w x * r x * χR x - γ * ε * (‖G x‖ ^ 2 * χR x)) ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          ring
        _ = (∫ x in K, w x * r x * χR x ∂μ) -
            ∫ x in K, γ * ε * (‖G x‖ ^ 2 * χR x) ∂μ :=
          integral_sub hwrχInt (hGχInt.const_mul (γ * ε))
        _ = (∫ x in K, χR x * (w x * r x) ∂μ) -
            γ * ε * ∫ x in K, χR x * ‖G x‖ ^ 2 ∂μ := by
          have hfirst : (∫ x in K, w x * r x * χR x ∂μ) =
              (∫ x in K, χR x * (w x * r x) ∂μ) := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          have hsecond : (∫ x in K, ‖G x‖ ^ 2 * χR x ∂μ) =
              (∫ x in K, χR x * ‖G x‖ ^ 2 ∂μ) := by
            apply integral_congr_ae
            filter_upwards [] with x
            ring
          rw [hfirst, integral_const_mul, hsecond]
    have hleftRewrite :
        (∫ x in K, β (w x) * hLimitOp x ∂μ) =
          (1 / 2) * ∫ x in K, w x ^ 2 * hLimitOp x ∂μ := by
      calc
        _ = ∫ x in K, ((1 / 2) * w x ^ 2) * hLimitOp x ∂μ := by
          apply integral_congr_ae
          filter_upwards [] with x
          simp [β]
        _ = (1 / 2) * ∫ x in K, w x ^ 2 * hLimitOp x ∂μ := by
          calc
            _ = ∫ x in K, (1 / 2) * (w x ^ 2 * hLimitOp x) ∂μ := by
              apply integral_congr_ae
              filter_upwards [] with x
              ring
            _ = (1 / 2) * ∫ x in K, w x ^ 2 * hLimitOp x ∂μ := by
              rw [integral_const_mul]
    rw [hsourceRewrite, hleftRewrite] at hidentityLimit
    nlinarith [hidentityLimit]
  have hfinal :
      γ * ε * ∫ x, χR x * ‖G x‖ ^ 2 ∂μ =
        ∫ x, χR x * (w x * r x) ∂μ +
          (1 / 2) * ∫ x, w x ^ 2 *
            GKEK.hamiltonianCutoffLimitOperatorValue stationaryEnergyCutoffProfile
              U γ ε R x ∂μ := by
    have hχzeroOutside (x : GKEK.Phase d) (hx : x ∉ K) : χR x = 0 := by
      have hxχ : x ∉ tsupport χR := fun h => hx (hKU' h)
      have hnot : x ∉ Function.support χR := fun h => hxχ (subset_tsupport _ h)
      simpa [Function.support] using hnot
    have henergyRestrict :
        (∫ x, χR x * ‖G x‖ ^ 2 ∂μ) =
          ∫ x in K, χR x * ‖G x‖ ^ 2 ∂μ := by
      apply stationaryEnergyIntegralRestrict K hKmeas
      intro x hx
      rw [hχzeroOutside x hx]
      ring
    have hsourceRestrict' :
        (∫ x, χR x * (w x * r x) ∂μ) =
          ∫ x in K, χR x * (w x * r x) ∂μ := by
      apply stationaryEnergyIntegralRestrict K hKmeas
      intro x hx
      rw [hχzeroOutside x hx]
      ring
    have hoperatorRestrict' :
        (∫ x, w x ^ 2 * hLimitOp x ∂μ) =
          ∫ x in K, w x ^ 2 * hLimitOp x ∂μ := by
      apply stationaryEnergyIntegralRestrict K hKmeas
      intro x hx
      rw [hLimitOpZeroOutside x hx]
      ring
    rw [henergyRestrict, hsourceRestrict', hoperatorRestrict']
    exact hidentityLimit'
  have henergyLocalInt : Integrable (fun x => χR x * ‖G x‖ ^ 2) (μ.restrict K) := by
    have hχboundGlobal : ∀ᵐ x ∂(μ.restrict K), ‖χR x‖ ≤ 1 := by
      filter_upwards [] with x
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hχrangeR := hχrange (GKEK.ham U x / R)
        (div_nonneg hham (le_trans zero_le_one hR))
      change ‖stationaryEnergyCutoffProfile (GKEK.ham U x / R)‖ ≤ 1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hχrangeR.1, hχrangeR.2]
    have h := hGsqLocal.mul_bdd hcutoffLimitMeas.aestronglyMeasurable
      hχboundGlobal (c := 1)
    convert h using 1
    ext x
    ring
  have henergyGlobalInt : Integrable (fun x => χR x * ‖G x‖ ^ 2) μ := by
    have hindicator : Integrable (K.indicator (fun x => χR x * ‖G x‖ ^ 2)) μ :=
      IntegrableOn.integrable_indicator
        (show IntegrableOn (fun x => χR x * ‖G x‖ ^ 2) K μ from henergyLocalInt) hKmeas
    apply hindicator.congr
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp [hx]
    · have hzero := hχzeroOutsideK x hx
      simp [hx, hzero]
  have hoperatorGlobalInt : Integrable hLimitOp μ := by
    have hindicator : Integrable (K.indicator hLimitOp) μ :=
      IntegrableOn.integrable_indicator
        (show IntegrableOn hLimitOp K μ from hLimitOpInt) hKmeas
    apply hindicator.congr
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · simp [hx]
    · simp [hx, hLimitOpZeroOutside x hx]
  refine ⟨?_, ?_, ?_⟩
  · simpa [χR] using henergyGlobalInt
  · simpa [hLimitOp, μ] using hoperatorGlobalInt
  · simpa [χR, μ, mul_assoc, mul_comm, mul_left_comm] using hfinal

private theorem stationaryEnergyPhaseMollifier {d : ℕ} :
    ∃ φ : GKEK.Phase d → ℝ, IsPhaseMollifier φ := by
  let b : ContDiffBump (0 : GKEK.Phase d) :=
    ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let φ : GKEK.Phase d → ℝ := b.normed volume
  have hts : tsupport φ = Metric.closedBall (0 : GKEK.Phase d) 1 := by
    rw [show φ = b.normed volume by rfl]
    rw [ContDiffBump.tsupport_normed_eq]
  refine ⟨φ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨ContDiffBump.contDiff_normed b, ContDiffBump.hasCompactSupport_normed b⟩
  · intro x
    exact ContDiffBump.nonneg_normed b x
  · intro x
    exact ContDiffBump.normed_neg b x
  · rw [hts]
  · exact ContDiffBump.integral_normed b

/-- The stationary energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution); compact cutoff
identities, the vanishing shell error, and monotone convergence give the global Gibbs energy
estimate. -/
theorem pdeKineticEvolutionStationaryEnergy {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (w r : GKEK.Phase d → ℝ)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r)
    (hbounded : EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r) :
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ w G ∧
      MemLp G 2 (GKEK.gibbs U ε) ∧
      γ * ε * ∫ x, ‖G x‖ ^ 2 ∂GKEK.gibbs U ε =
        ∫ x, r x * w x ∂GKEK.gibbs U ε := by
  classical
  obtain ⟨φ, hφ⟩ := stationaryEnergyPhaseMollifier (d := d)
  obtain ⟨hSob, _hcutBounds⟩ :=
    pdeKineticEvolutionStationaryLocalGradient U γ ε hγ hε hLip w r hw hbounded φ hφ
  obtain ⟨G, hG⟩ := hSob
  rcases stationaryEnergyCutoffProfile_spec with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  let χseq : ℕ → GKEK.Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoff stationaryEnergyCutoffProfile U (Rseq n) x
  let Lseq : ℕ → GKEK.Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoffLimitOperatorValue stationaryEnergyCutoffProfile U γ ε
      (Rseq n) x
  let Fseq : ℕ → GKEK.Phase d → ℝ := fun n x => χseq n x * ‖G x‖ ^ 2
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hmass
  letI cStationaryEnergyMainGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hGibbsLe : μ ≤ volume := by
    simpa [μ] using stationaryEnergyGibbsLeVolume U ε hε hU0
  have hwVol : MemLp w ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.1
  have hrVol : MemLp r ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2
  have hwμ : MemLp w ⊤ μ := hwVol.mono_measure hGibbsLe
  have hrμ : MemLp r ⊤ μ := hrVol.mono_measure hGibbsLe
  have hwrLp : MemLp (fun x => w x * r x) ⊤ μ :=
    MemLp.mul (p := ⊤) (q := ⊤) (r := ⊤) hwμ hrμ
  have hwrInt : Integrable (fun x => w x * r x) μ :=
    memLp_one_iff_integrable.mp (hwrLp.mono_exponent (by norm_num))
  have hRnTop : Tendsto Rseq atTop atTop := by
    simpa [Rseq] using
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  obtain ⟨Ccut, _hCcutNonneg, hCcut⟩ := kineticCutoffBounds hd γ ε hγ hε
    stationaryEnergyCutoffProfile hχsmooth hχmono hχrange hχone hχzero
  obtain ⟨_hcutGrad, _hcutPoint, _hcutIntegral, hcutTendsto⟩ :=
    hCcut U hLip hU0 hConf 1 (by norm_num)
  have htailSeq : Tendsto (fun n => ∫ x, |Lseq n x| ∂μ) atTop (𝓝 0) := by
    change Tendsto (fun n => (fun R : ℝ =>
      ∫ x, |GKEK.hamiltonianCutoffLimitOperatorValue
        stationaryEnergyCutoffProfile U γ ε R x| ∂GKEK.gibbs U ε) (Rseq n))
      atTop (𝓝 0)
    exact hcutTendsto.comp hRnTop
  have hcutRange (n : ℕ) (x : GKEK.Phase d) : 0 ≤ χseq n x ∧ χseq n x ≤ 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hR : 0 < Rseq n := by dsimp [Rseq]; positivity
    have h := hχrange (GKEK.ham U x / Rseq n) (div_nonneg hham hR.le)
    simpa [χseq, GKEK.hamiltonianCutoff] using h
  have hcutMeas (n : ℕ) : Measurable (χseq n) := by
    have hUcont : Continuous U := hLip.continuous
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      fun_prop
    have hcut : Continuous (χseq n) := by
      dsimp [χseq, GKEK.hamiltonianCutoff]
      exact hχsmooth.continuous.comp (hham.div_const (Rseq n))
    exact hcut.measurable
  have hcutEventuallyOne (x : GKEK.Phase d) : ∀ᶠ n : ℕ in atTop, χseq n x = 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (GKEK.ham U x)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN' : GKEK.ham U x < (N : ℝ) := by exact_mod_cast hN
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hR : 0 < Rseq n := by dsimp [Rseq]; positivity
    have hratio : GKEK.ham U x / Rseq n ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hham hR.le
      · apply (div_le_iff₀ hR).2
        dsimp [Rseq]
        linarith
    simpa [χseq, GKEK.hamiltonianCutoff] using hχone _ hratio
  have hcutPoint (x : GKEK.Phase d) : Tendsto (fun n => χseq n x) atTop (𝓝 1) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hcutEventuallyOne x] with n hn
    simpa [Real.dist_eq, hn] using hδ
  have hsourceTendsto : Tendsto
      (fun n => ∫ x, (w x * r x) * χseq n x ∂μ) atTop
      (𝓝 (∫ x, w x * r x ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖w x * r x‖)
    · intro n
      exact hwrInt.aestronglyMeasurable.mul (hcutMeas n).aestronglyMeasurable
    · exact hwrInt.norm
    · intro n
      filter_upwards [] with x
      rw [Real.norm_eq_abs, abs_mul]
      apply mul_le_of_le_one_right (abs_nonneg _)
      rw [abs_le]
      constructor <;> linarith [(hcutRange n x).1, (hcutRange n x).2]
    · filter_upwards [] with x
      simpa [mul_one] using (hcutPoint x).const_mul (w x * r x)
  have hcutId (n : ℕ) : Integrable (Fseq n) μ ∧ Integrable (Lseq n) μ ∧
      γ * ε * ∫ x, Fseq n x ∂μ =
        ∫ x, χseq n x * (w x * r x) ∂μ +
          (1 / 2) * ∫ x, w x ^ 2 * Lseq n x ∂μ := by
    have hn : 1 ≤ Rseq n := by norm_num [Rseq]
    simpa [μ, Rseq, χseq, Lseq, Fseq, mul_comm, mul_left_comm, mul_assoc] using
      stationaryEnergyCutoffIdentity hd U γ ε hγ hε hLip hU0 hConf w r hw hbounded
        G hG (Rseq n) hn
  let β : ℝ → ℝ := fun y => (1 / 2) * y ^ 2
  let B : ℝ := (1 / 2) * (lpNorm w ⊤ μ) ^ 2
  have hBnonneg : 0 ≤ B := by positivity
  have hβMeas : AEStronglyMeasurable (fun x => β (w x)) μ := by
    have hβ : ContDiff ℝ 2 β := by
      simpa [β] using (contDiff_const.mul (contDiff_id.pow 2))
    exact hβ.continuous.comp_aestronglyMeasurable hwμ.aestronglyMeasurable
  have hβBound : ∀ᵐ x ∂μ, ‖β (w x)‖ ≤ B := by
    filter_upwards [ae_le_lpNorm_exponent_top hwμ] with x hx
    have habs : |w x| ≤ lpNorm w ⊤ μ := by
      simpa [Real.norm_eq_abs] using hx
    have hβnonneg : 0 ≤ β (w x) := by dsimp [β]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hβnonneg]
    dsimp [β, B]
    have hLpNonneg : 0 ≤ lpNorm w ⊤ μ := lpNorm_nonneg
    have hsquare : |w x| ^ 2 = (w x) ^ 2 := sq_abs _
    have hsq : |w x| ^ 2 ≤ (lpNorm w ⊤ μ) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) hLpNonneg).2 habs
    nlinarith [hsquare, hsq]
  have hresInt (n : ℕ) : Integrable (fun x => β (w x) * Lseq n x) μ := by
    have h := (hcutId n).2.1.mul_bdd hβMeas hβBound (c := B)
    convert h using 1
    ext x
    ring
  have hresEq (n : ℕ) :
      (1 / 2) * ∫ x, w x ^ 2 * Lseq n x ∂μ =
        ∫ x, β (w x) * Lseq n x ∂μ := by
    calc
      _ = ∫ x, (1 / 2) * (w x ^ 2 * Lseq n x) ∂μ := by
        rw [← integral_const_mul]
      _ = ∫ x, β (w x) * Lseq n x ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        simp only [β]
        ring
  have hresBound (n : ℕ) :
      |∫ x, β (w x) * Lseq n x ∂μ| ≤ B * ∫ x, |Lseq n x| ∂μ := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ x, β (w x) * Lseq n x ∂μ‖ ≤
          ∫ x, ‖β (w x) * Lseq n x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, B * ‖Lseq n x‖ ∂μ := by
        apply integral_mono_ae (hresInt n).norm ((hcutId n).2.1.norm.const_mul B)
        filter_upwards [hβBound] with x hx
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      _ = B * ∫ x, |Lseq n x| ∂μ := by
        rw [integral_const_mul]
        rw [show (∫ x, ‖Lseq n x‖ ∂μ) = ∫ x, |Lseq n x| ∂μ by
          apply integral_congr_ae
          filter_upwards [] with x
          rw [Real.norm_eq_abs]]
  have hBtail : Tendsto (fun n => B * ∫ x, |Lseq n x| ∂μ) atTop (𝓝 0) := by
    have hBconst : Tendsto (fun _ : ℕ => B) atTop (𝓝 B) := tendsto_const_nhds
    simpa using hBconst.mul htailSeq
  have hresTendsto : Tendsto (fun n => ∫ x, β (w x) * Lseq n x ∂μ)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hBtail.eventually (Iio_mem_nhds hδ)] with n hn
    simpa [Real.dist_eq] using lt_of_le_of_lt (hresBound n) hn
  have henergyTendsto : Tendsto (fun n => ∫ x, Fseq n x ∂μ) atTop
      (𝓝 ((∫ x, w x * r x ∂μ) / (γ * ε))) := by
    have hsum : Tendsto
        (fun n => ∫ x, χseq n x * (w x * r x) ∂μ +
          ∫ x, β (w x) * Lseq n x ∂μ) atTop
        (𝓝 (∫ x, w x * r x ∂μ)) := by
      have hsourceSwap (n : ℕ) :
          (∫ x, w x * r x * χseq n x ∂μ) =
            ∫ x, χseq n x * (w x * r x) ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        ring
      have hsourceTendsto' := hsourceTendsto.congr'
        (Filter.Eventually.of_forall fun n => hsourceSwap n)
      simpa [add_zero] using hsourceTendsto'.add hresTendsto
    have heq : (fun n => γ * ε * ∫ x, Fseq n x ∂μ) =ᶠ[atTop]
        (fun n => ∫ x, χseq n x * (w x * r x) ∂μ +
          ∫ x, β (w x) * Lseq n x ∂μ) := by
      filter_upwards [] with n
      have hid := (hcutId n).2.2
      rw [hresEq n] at hid
      exact hid
    have hmul := hsum.congr' heq.symm
    have hscaled := hmul.const_mul (γ * ε)⁻¹
    convert hscaled using 1 <;> ext n <;>
      field_simp [ne_of_gt (mul_pos hγ hε)]
  have hFnonneg (n : ℕ) (x : GKEK.Phase d) : 0 ≤ Fseq n x :=
    mul_nonneg (hcutRange n x).1 (sq_nonneg ‖G x‖)
  have hFmeas (n : ℕ) : AEMeasurable (fun x => ENNReal.ofReal (Fseq n x)) μ :=
    (ENNReal.continuous_ofReal.comp_aestronglyMeasurable
      (hcutId n).1.aestronglyMeasurable).aemeasurable
  have hFmono : ∀ᵐ x ∂μ, Monotone (fun n => ENNReal.ofReal (Fseq n x)) := by
    filter_upwards [] with x n m hnm
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hRorder : Rseq n ≤ Rseq m := by
      dsimp [Rseq]
      exact_mod_cast Nat.add_le_add_right hnm 1
    have hratio : GKEK.ham U x / Rseq m ≤ GKEK.ham U x / Rseq n := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith
    have hcutOrder : χseq n x ≤ χseq m x := by
      apply hχmono hratio
    apply ENNReal.ofReal_le_ofReal
    dsimp [Fseq]
    exact mul_le_mul_of_nonneg_right hcutOrder (sq_nonneg ‖G x‖)
  have hFlimit (x : GKEK.Phase d) :
      Tendsto (fun n => ENNReal.ofReal (Fseq n x)) atTop
        (𝓝 (ENNReal.ofReal (‖G x‖ ^ 2))) := by
    have heq : (fun n => ENNReal.ofReal (Fseq n x)) =ᶠ[atTop]
        fun _ => ENNReal.ofReal (‖G x‖ ^ 2) := by
      filter_upwards [hcutEventuallyOne x] with n hn
      simp [Fseq, hn]
    exact tendsto_const_nhds.congr' heq.symm
  have hMCT : Tendsto
      (fun n => ∫⁻ x, ENNReal.ofReal (Fseq n x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone hFmeas hFmono
      (Filter.Eventually.of_forall hFlimit)
  have hA0 : 0 ≤ (∫ x, w x * r x ∂μ) / (γ * ε) := by
    apply isClosed_Ici.mem_of_tendsto henergyTendsto
    filter_upwards [] with n
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun x => hFnonneg n x)
  have hEnergyOfReal : Tendsto
      (fun n => ENNReal.ofReal (∫ x, Fseq n x ∂μ)) atTop
      (𝓝 (ENNReal.ofReal ((∫ x, w x * r x ∂μ) / (γ * ε)))) := by
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp henergyTendsto
  have hlinEq (n : ℕ) :
      ∫⁻ x, ENNReal.ofReal (Fseq n x) ∂μ =
        ENNReal.ofReal (∫ x, Fseq n x ∂μ) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal (hcutId n).1
      (Filter.Eventually.of_forall (hFnonneg n))
  have hMCTlimit :
      (∫⁻ x, ENNReal.ofReal (‖G x‖ ^ 2) ∂μ) =
        ENNReal.ofReal ((∫ x, w x * r x ∂μ) / (γ * ε)) := by
    apply tendsto_nhds_unique
      (hMCT.congr' (Filter.Eventually.of_forall hlinEq)) hEnergyOfReal
  have hGμ : AEStronglyMeasurable G μ := hG.2.1.mono_measure (by simpa using hGibbsLe)
  have hGsqNonneg : 0 ≤ᵐ[μ] (fun x => ‖G x‖ ^ 2) :=
    Filter.Eventually.of_forall fun x => sq_nonneg ‖G x‖
  have hGsqMeas : AEStronglyMeasurable (fun x => ‖G x‖ ^ 2) μ :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable hGμ
  have hGsqInt : Integrable (fun x => ‖G x‖ ^ 2) μ := by
    apply (lintegral_ofReal_ne_top_iff_integrable
      hGsqMeas hGsqNonneg).mp
    rw [hMCTlimit]
    exact ENNReal.ofReal_ne_top
  have hMemLp : MemLp G 2 μ :=
    (memLp_two_iff_integrable_sq_norm hGμ).2 hGsqInt
  have hEnergyIntegral :
      ∫ x, ‖G x‖ ^ 2 ∂μ = (∫ x, w x * r x ∂μ) / (γ * ε) := by
    have h := ofReal_integral_eq_lintegral_ofReal hGsqInt
      (Filter.Eventually.of_forall fun x => sq_nonneg ‖G x‖)
    rw [hMCTlimit] at h
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun x => sq_nonneg ‖G x‖) hA0).mp h
  refine ⟨G, hG, hMemLp, ?_⟩
  rw [hEnergyIntegral]
  field_simp [ne_of_gt (mul_pos hγ hε)]
  apply integral_congr_ae
  filter_upwards [] with x
  simp [mul_comm]

end GKEK.Internal.Cauchy

