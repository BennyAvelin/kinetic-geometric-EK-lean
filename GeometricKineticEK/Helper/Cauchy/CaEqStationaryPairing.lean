/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Stationary forward--adjoint pairing
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private def stationaryPairingCutoffProfile : ℝ → ℝ :=
  fun s => 1 - Real.smoothTransition (s - 1)

private theorem stationaryPairingCutoffProfile_spec :
    ContDiff ℝ ∞ stationaryPairingCutoffProfile ∧
      Antitone stationaryPairingCutoffProfile ∧
      (∀ s, 0 ≤ s → 0 ≤ stationaryPairingCutoffProfile s ∧
        stationaryPairingCutoffProfile s ≤ 1) ∧
      (∀ s, s ∈ Icc (0 : ℝ) 1 → stationaryPairingCutoffProfile s = 1) ∧
      (∀ s, 2 ≤ s → stationaryPairingCutoffProfile s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  · intro a b hab
    dsimp [stationaryPairingCutoffProfile]
    have h := Real.smoothTransition.monotone (sub_le_sub_right hab 1)
    linarith
  · intro s hs
    dsimp [stationaryPairingCutoffProfile]
    constructor <;> linarith [Real.smoothTransition.le_one (s - 1),
      Real.smoothTransition.nonneg (s - 1)]
  · intro s hs
    dsimp [stationaryPairingCutoffProfile]
    rw [Real.smoothTransition.zero_of_nonpos]
    · ring
    · linarith [hs.2]
  · intro s hs
    dsimp [stationaryPairingCutoffProfile]
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    · linarith

private theorem stationaryPairingConfigurationMollifier {d : ℕ} :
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

private theorem stationaryPairingTestDerivativesZero {d : ℕ}
    (χ : GKEK.Phase d → ℝ) {x : GKEK.Phase d}
    (hx : x ∉ tsupport χ) :
    GKEK.gradQ (fun z => χ z.2) (0, x) = 0 ∧
      GKEK.gradP (fun z => χ z.2) (0, x) = 0 := by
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
  have hqder : HasFDerivAt (fun q : GKEK.Pos d => χ (GKEK.Phase.mk q x.p))
      (0 : GKEK.Pos d →L[ℝ] ℝ) x.q :=
    (hasFDerivAt_const (0 : ℝ) x.q).congr_of_eventuallyEq hqeq
  have hpder : HasFDerivAt (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p))
      (0 : GKEK.Pos d →L[ℝ] ℝ) x.p :=
    (hasFDerivAt_const (0 : ℝ) x.p).congr_of_eventuallyEq hpeq
  constructor
  · change gradient (fun q : GKEK.Pos d => χ (GKEK.Phase.mk q x.p)) x.q = 0
    have hgrad : HasGradientAt
        (fun q : GKEK.Pos d => χ (GKEK.Phase.mk q x.p)) 0 x.q := by
      simpa using hqder.hasGradientAt
    exact hgrad.gradient
  · change gradient (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) x.p = 0
    have hgrad : HasGradientAt
        (fun p : GKEK.Pos d => χ (GKEK.Phase.mk x.q p)) 0 x.p := by
      simpa using hpder.hasGradientAt
    exact hgrad.gradient

private theorem stationaryPairingPhaseMomentumPartialContDiff {d : ℕ}
    (a : GKEK.Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (i : Fin d) :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d => GKEK.phaseMomentumPartial a i x) := by
  let F : GKEK.Phase d → GKEK.Pos d → ℝ := fun x p => a (GKEK.Phase.mk x.q p)
  have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
    change ContDiff ℝ ∞ (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    exact WithLp.contDiff_ofLp.snd
  have hq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
    change ContDiff ℝ ∞ (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    exact WithLp.contDiff_ofLp.fst
  have hphase : ContDiff ℝ ∞
      (fun z : GKEK.Phase d × GKEK.Pos d => GKEK.Phase.mk z.1.q z.2) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d × GKEK.Pos d =>
      WithLp.toLp 2 (z.1.q, z.2))
    exact WithLp.contDiff_toLp.comp ((hq.comp contDiff_fst).prodMk contDiff_snd)
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := ha.comp hphase
  have hk : ContDiff ℝ ∞ (fun _ : GKEK.Phase d =>
      EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial : ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      fderiv ℝ (F x) x.p (EuclideanSpace.single i 1)) :=
    hjoint.fderiv_apply hp contDiff_const (by simp)
  simpa [GKEK.phaseMomentumPartial, F] using hpartial

private theorem stationaryPairingGradPContDiff {d : ℕ}
    (a : GKEK.Phase d → ℝ) (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => a z.2) (0, x)) := by
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z => a z.2) (0, x) i) =
      fun x => GKEK.phaseMomentumPartial a i x := by
    funext x
    dsimp [GKEK.gradP, GKEK.phaseMomentumPartial]
    calc
      gradient (fun p : GKEK.Pos d => a (GKEK.Phase.mk x.q p)) x.p i =
        inner ℝ (gradient (fun p : GKEK.Pos d => a (GKEK.Phase.mk x.q p)) x.p)
          (EuclideanSpace.single i 1) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ (fun p : GKEK.Pos d => a (GKEK.Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) := inner_gradient_left
  rw [hcoord]
  exact stationaryPairingPhaseMomentumPartialContDiff a ha i

private theorem stationaryPairingIntegralRestrict {d : ℕ}
    {μ : MeasureTheory.Measure (GKEK.Phase d)} {K : Set (GKEK.Phase d)}
    (hK : MeasurableSet K) (f : GKEK.Phase d → ℝ)
    (hzero : ∀ x ∉ K, f x = 0) :
    ∫ x, f x ∂μ = ∫ x in K, f x ∂μ := by
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [hx, hzero x hx]

private theorem stationaryPairingHamiltonianContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.ham U) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.fst : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  change Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
  exact (hU.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)

private theorem stationaryPairingGibbsIntegralRestrict {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U)
    (K : Set (GKEK.Phase d)) (hK : MeasurableSet K)
    (f : GKEK.Phase d → ℝ) :
    ∫ x in K, f x ∂GKEK.gibbs U ε =
      ∫ x in K, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp
      ((stationaryPairingHamiltonianContinuous U hLip).neg.div_const ε)
  conv_lhs => rw [GKEK.gibbs]
  conv_lhs => rw [← integral_indicator hK]
  rw [integral_withDensity_eq_integral_toReal_smul]
  · have heq : (fun x => (ENNReal.ofReal (GKEK.gibbsDensity U ε x)).toReal •
        K.indicator f x) =ᵐ[volume]
        K.indicator (fun x => GKEK.gibbsDensity U ε x * f x) := by
      filter_upwards with x
      by_cases hx : x ∈ K
      · simp [hx, GKEK.gibbsDensity, smul_eq_mul,
          ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]
      · simp [hx]
    have heq' : (fun x => (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal •
        K.indicator f x) =ᵐ[volume]
        K.indicator (fun x => Real.exp (-GKEK.ham U x / ε) * f x) := by
      simpa [GKEK.gibbsDensity] using heq
    rw [integral_congr_ae heq']
    rw [integral_indicator hK]
    simp [GKEK.gibbsDensity]
  · exact hρcont.measurable.ennreal_ofReal
  · filter_upwards with x
    exact ENNReal.ofReal_lt_top

set_option linter.style.haveILetI false in
private theorem stationaryPairingWeightedInnerSum {d : ℕ}
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (ρ : GKEK.Phase d → ℝ)
    (hρ : MemLp ρ ⊤ (volume.restrict K))
    (V : GKEK.Phase d → GKEK.Pos d)
    (hV : MemLp V 2 (volume.restrict K))
    (g : GKEK.Phase d → GKEK.Pos d) (hg : Continuous g) :
    ∫ x in K, ρ x * inner ℝ (V x) (g x) ∂volume =
      ∑ i : Fin d, ∫ x in K, (ρ x * V x i) * g x i ∂volume := by
  let μK : MeasureTheory.Measure (GKEK.Phase d) := volume.restrict K
  letI cStationaryPairingWeightedInnerVolumeKFinite : IsFiniteMeasure μK :=
    ⟨by simpa [μK] using hK.measure_lt_top⟩
  have hcoord (i : Fin d) : MemLp (fun x => V x i) 2 μK := by
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcomp := hV.continuousLinearMap_comp coord
    simpa [μK, coord, EuclideanSpace.proj, PiLp.proj_apply] using hcomp
  have hgcoord (i : Fin d) : MemLp (fun x => g x i) ⊤ μK := by
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hcont : Continuous (fun x : GKEK.Phase d => coord (g x)) :=
      coord.continuous.comp hg
    have hmem := hcont.continuousOn.memLp_restrict_of_subset_isCompact
      (μ := volume) hK hK.measurableSet subset_rfl (⊤ : ℝ≥0∞)
    simpa [μK, coord, EuclideanSpace.proj, PiLp.proj_apply] using hmem
  have hprod (i : Fin d) :
      MemLp (fun x => (ρ x * V x i) * g x i) 1 μK := by
    have hρv : MemLp (fun x => ρ x * V x i) 2 μK := by
      exact MemLp.mul (by simpa [μK] using hρ) (hcoord i)
    have h2 : MemLp (fun x => (ρ x * V x i) * g x i) 2 μK :=
      MemLp.mul hρv (hgcoord i)
    exact h2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hprodInt (i : Fin d) :
      Integrable (fun x => (ρ x * V x i) * g x i) μK :=
    memLp_one_iff_integrable.mp (hprod i)
  have hdot (x : GKEK.Phase d) :
      inner ℝ (V x) (g x) = ∑ i : Fin d, V x i * g x i := by
    rw [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _hi
    simp [mul_comm]
  have hpoint (x : GKEK.Phase d) :
      ρ x * inner ℝ (V x) (g x) =
        ∑ i : Fin d, (ρ x * V x i) * g x i := by
    rw [hdot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    ring
  change (∫ x, ρ x * inner ℝ (V x) (g x) ∂μK) =
    ∑ i : Fin d, ∫ x, (ρ x * V x i) * g x i ∂μK
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  calc
    ∫ x, (∑ i : Fin d, (ρ x * V x i) * g x i) ∂μK =
        ∑ i ∈ Finset.univ, ∫ x, (ρ x * V x i) * g x i ∂μK := by
          exact integral_finsetSum Finset.univ (by
            intro i _hi
            exact hprodInt i)
    _ = ∑ i : Fin d, ∫ x, (ρ x * V x i) * g x i ∂μK := by simp

private theorem stationaryPairingCutoffMomentumGradientFormula {d : ℕ}
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (U : GKEK.Pos d → ℝ) (R : ℝ) (hR : 0 < R) (x : GKEK.Phase d) :
    GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
      (deriv χ₀ (GKEK.ham U x / R) / R) • x.p := by
  change gradient (fun p : GKEK.Pos d =>
    χ₀ ((U x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
  let g : GKEK.Pos d → ℝ := fun p => (U x.q + ‖p‖ ^ 2 / 2) / R
  have hg : HasGradientAt g ((R⁻¹) • x.p) x.p := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (R⁻¹) (U x.q / R) x.p
    convert h using 1
    · ext p
      dsimp [g]
      field_simp [ne_of_gt hR]
      ring
  have hχdiff : Differentiable ℝ χ₀ := hχsmooth.differentiable (by simp)
  have hχ' : HasDerivAt χ₀ (deriv χ₀ (g x.p)) (g x.p) :=
    (hχdiff (g x.p)).hasDerivAt
  have hgrad := hχ'.comp_hasGradientAt hg |>.gradient
  have harg : g x.p = GKEK.ham U x / R := by
    simp [g, GKEK.ham, Phase.q, Phase.p]
  rw [harg] at hgrad
  simpa [g, Function.comp_def, div_eq_mul_inv, smul_smul, smul_eq_mul,
    mul_comm, mul_left_comm, mul_assoc, Phase.q, Phase.p, GKEK.ham] using hgrad

private theorem stationaryPairingGibbsLeVolume {d : ℕ}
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

set_option linter.style.haveILetI false in
private theorem stationaryPairingLocalizedIdentity {d : ℕ}
    (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u w r rStar : GKEK.Phase d → ℝ) (G H : GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r)
    (hw : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w rStar)
    (hG : HasWeakMomentumGradientOn Set.univ u G)
    (hH : HasWeakMomentumGradientOn Set.univ w H)
    (hbounded : EssentiallyBoundedOn volume Set.univ u ∧
      EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r ∧
      EssentiallyBoundedOn volume Set.univ rStar)
    (hL2 : MemLp G 2 (GKEK.gibbs U ε) ∧ MemLp H 2 (GKEK.gibbs U ε))
    (R : ℝ) (hR : 0 < R) :
    ∫ x, GKEK.hamiltonianCutoff stationaryPairingCutoffProfile U R x *
        (r x * w x - u x * rStar x) ∂GKEK.gibbs U ε =
      γ * ε * ∫ x, inner ℝ (w x • G x - u x • H x)
        (GKEK.gradP (fun z => GKEK.hamiltonianCutoff
          stationaryPairingCutoffProfile U R z.2) (0, x)) ∂GKEK.gibbs U ε := by
  classical
  rcases stationaryPairingCutoffProfile_spec with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  obtain ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ :=
    stationaryPairingConfigurationMollifier (d := d)
  let χR : GKEK.Phase d → ℝ :=
    fun x => GKEK.hamiltonianCutoff stationaryPairingCutoffProfile U R x
  let Uj : ℕ → GKEK.Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χRj : ℕ → GKEK.Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff stationaryPairingCutoffProfile (Uj j) R x
  let μ : MeasureTheory.Measure (GKEK.Phase d) := GKEK.gibbs U ε
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let V : GKEK.Phase d → GKEK.Pos d := fun x => w x • G x - u x • H x
  let F : GKEK.Phase d → ℝ := fun x => r x * w x - u x * rStar x
  let T : GKEK.Phase d → ℝ :=
    fun x => hamiltonianTransport U (fun z => χR z.2) (0, x)
  let gR : GKEK.Phase d → GKEK.Pos d :=
    fun x => GKEK.gradP (fun z => χR z.2) (0, x)
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf
    stationaryPairingCutoffProfile hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass R hR
  dsimp only [χR, χRj, Uj] at happ
  rcases happ with ⟨K, hK, hKU, hKj, _hvalue, _huniform, _hmomentum,
    htransportZero, _htransportFormula, _htransportL2, _htransportPair,
    _hmonotone, _hcutoffLimit⟩
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hμle : μ ≤ volume := by
    simpa [μ] using stationaryPairingGibbsLeVolume U ε hε hU0
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hmass
  letI cStationaryPairingGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  letI cStationaryPairingVolumeKFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  letI cStationaryPairingGibbsKFinite : IsFiniteMeasure (μ.restrict K) :=
    isFiniteMeasure_of_le μ Measure.restrict_le_self
  have huVol : MemLp u ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.1
  have hwVol : MemLp w ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2.1
  have hrVol : MemLp r ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2.2.1
  have hrStarVol : MemLp rStar ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2.2.2
  have hrestrictVol : volume.restrict K ≤ volume :=
    Measure.restrict_le_self
  have huK : MemLp u ⊤ (volume.restrict K) := huVol.mono_measure hrestrictVol
  have hwK : MemLp w ⊤ (volume.restrict K) := hwVol.mono_measure hrestrictVol
  have hGlocal : MemLp G 2 (volume.restrict K) :=
    hG.2.2.2.1 K hK (subset_univ K)
  have hHlocal : MemLp H 2 (volume.restrict K) :=
    hH.2.2.2.1 K hK (subset_univ K)
  have hρcont : Continuous ρ := by
    change Continuous (GKEK.gibbsDensity U ε)
    unfold GKEK.gibbsDensity
    exact Real.continuous_exp.comp
      ((stationaryPairingHamiltonianContinuous U hLip).neg.div_const ε)
  have hρbound (x : GKEK.Phase d) : |ρ x| ≤ 1 := by
    have hham : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hρnonneg : 0 ≤ ρ x := by
      exact le_of_lt (Real.exp_pos _)
    have hρle : ρ x ≤ 1 := by
      have hexp : Real.exp (-GKEK.ham U x / ε) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
      simpa [ρ, GKEK.gibbsDensity] using hexp
    rw [abs_of_nonneg hρnonneg]
    exact hρle
  have hρK : MemLp ρ ⊤ (volume.restrict K) := by
    apply MemLp.of_bound hρcont.measurable.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall (fun x => by
      simpa [Real.norm_eq_abs] using hρbound x)
  have hVK : MemLp V 2 (volume.restrict K) := by
    have hwG : MemLp (fun x => w x • G x) 2 (volume.restrict K) :=
      MemLp.smul hwK hGlocal
    have huH : MemLp (fun x => u x • H x) 2 (volume.restrict K) :=
      MemLp.smul huK hHlocal
    change MemLp ((fun x => w x • G x) - fun x => u x • H x)
      2 (volume.restrict K)
    exact hwG.sub huH
  have huwK : MemLp (fun x => u x * w x) ⊤ (volume.restrict K) :=
    MemLp.mul huK hwK
  have huwLI : LocallyIntegrableOn (fun x => u x * w x) K volume := by
    have hL1 := huwK.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ⊤)
    have hInt : Integrable (fun x => u x * w x) (volume.restrict K) :=
      memLp_one_iff_integrable.mp hL1
    exact (show IntegrableOn (fun x => u x * w x) K volume from by
      simpa [IntegrableOn] using hInt).locallyIntegrableOn
  let A : Fin d → GKEK.Phase d → ℝ := fun i x => ρ x * V x i
  have hALoc : ∀ i, LocallyIntegrableOn (A i) K volume := by
    intro i
    have hVi : MemLp (fun x => V x i) 2 (volume.restrict K) := by
      let coord : GKEK.Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have hcomp := hVK.continuousLinearMap_comp coord
      simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hcomp
    have hAi2 : MemLp (A i) 2 (volume.restrict K) := by
      change MemLp (fun x => ρ x * V x i) 2 (volume.restrict K)
      exact MemLp.mul hρK hVi
    have hAi1 := hAi2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have hInt : Integrable (A i) (volume.restrict K) :=
      memLp_one_iff_integrable.mp hAi1
    exact (show IntegrableOn (A i) K volume from by
      simpa [IntegrableOn] using hInt).locallyIntegrableOn
  have hAdmissible := kineticCutoffBoundsAdmissibleTest hd U γ ε hγ hε hLip hU0 hConf
    stationaryPairingCutoffProfile hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass R hR K hK
    (fun j => (hKj j).1) hKU
  let σ0 : GKEK.SignedRadonMeasureOn K :=
    ⟨0, 0, Measure.Regular.zero, Measure.Regular.zero,
      Measure.MutuallySingular.zero_left⟩
  have hsourceLimit := hAdmissible.1
  have hAdmissibleAfterSigma := hAdmissible.2 σ0
  have hAdmissibleAfterSecondSigma := hAdmissibleAfterSigma.2 σ0
  have hAdmissibleAfterCoordinate := hAdmissibleAfterSecondSigma ⟨0, by omega⟩
  have hgradientLimit := hAdmissibleAfterCoordinate.2.1
  have htransportLimit :=
    (hAdmissibleAfterCoordinate.2.2 (fun x => u x * w x) huwLI).2.1
  have hsourceμK : MemLp F ⊤ (μ.restrict K) := by
    have hμKleVolK : μ.restrict K ≤ volume.restrict K :=
      Measure.restrict_mono_measure hμle K
    have hrμK : MemLp r ⊤ (μ.restrict K) :=
      (hrVol.mono_measure hrestrictVol).mono_measure hμKleVolK
    have hwμK : MemLp w ⊤ (μ.restrict K) :=
      (hwVol.mono_measure hrestrictVol).mono_measure hμKleVolK
    have huμK : MemLp u ⊤ (μ.restrict K) :=
      (huVol.mono_measure hrestrictVol).mono_measure hμKleVolK
    have hrStarμK : MemLp rStar ⊤ (μ.restrict K) :=
      (hrStarVol.mono_measure hrestrictVol).mono_measure hμKleVolK
    have hfirst : MemLp (fun x => r x * w x) ⊤ (μ.restrict K) :=
      MemLp.mul hrμK hwμK
    have hsecond : MemLp (fun x => u x * rStar x) ⊤ (μ.restrict K) :=
      MemLp.mul huμK hrStarμK
    change MemLp ((fun x => r x * w x) - fun x => u x * rStar x)
      ⊤ (μ.restrict K)
    exact hfirst.sub hsecond
  have hsourceSeq : Tendsto (fun j => ∫ x in K, F x * χRj j x ∂μ) atTop
      (𝓝 (∫ x in K, F x * χR x ∂μ)) := by
    exact hsourceLimit μ cStationaryPairingGibbsKFinite F hsourceμK
  have htransportSeq : Tendsto
      (fun j => ∫ x in K, (u x * w x) *
        hamiltonianTransport U (fun z => χRj j z.2) (0, x) ∂μ) atTop
      (𝓝 (∫ x in K, (u x * w x) * T x ∂μ)) :=
    by simpa [μ, T, χRj] using htransportLimit
  have hzeroμ : ∀ᵐ x ∂μ, T x = 0 := by
    apply Filter.Eventually.filter_mono (MeasureTheory.ae_mono hμle)
    simpa [T, χR] using htransportZero
  have htransportLimitZero : ∫ x in K, (u x * w x) * T x ∂μ = 0 := by
    have hTrestrict : ∀ᵐ x ∂(μ.restrict K), T x = 0 :=
      Filter.Eventually.filter_mono
        (MeasureTheory.ae_mono Measure.restrict_le_self) hzeroμ
    have hzero : (fun x => (u x * w x) * T x) =ᵐ[μ.restrict K] fun _ => 0 := by
      filter_upwards [hTrestrict] with x hx
      simp [hx]
    rw [integral_congr_ae hzero]
    simp
  have hgradRformula (x : GKEK.Phase d) :
      gR x = (deriv stationaryPairingCutoffProfile
        (GKEK.ham U x / R) / R) • x.p := by
    exact stationaryPairingCutoffMomentumGradientFormula
      stationaryPairingCutoffProfile hχsmooth U R hR x
  have hpcont : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
    change Continuous ((Prod.snd : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp
      (WithLp.homeomorphProd 2 (GKEK.Pos d) (GKEK.Pos d)).continuous
  have hderivχcont : Continuous (deriv stationaryPairingCutoffProfile) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hcoefR : Continuous (fun x : GKEK.Phase d =>
      deriv stationaryPairingCutoffProfile (GKEK.ham U x / R) / R) :=
    (hderivχcont.comp
      ((stationaryPairingHamiltonianContinuous U hLip).div_const R)).div_const R
  have hgRcont : Continuous gR := by
    have hEq : gR = fun x =>
        (deriv stationaryPairingCutoffProfile (GKEK.ham U x / R) / R) • x.p := by
      funext x
      exact hgradRformula x
    rw [hEq]
    exact hcoefR.smul hpcont
  have hgradRjcont (j : ℕ) : Continuous (fun x =>
      GKEK.gradP (fun z => χRj j z.2) (0, x)) :=
    (stationaryPairingGradPContDiff (χRj j) ((hKj j).2.1)).continuous
  have hgradientCoordinate (i : Fin d) :
      Tendsto (fun j => ∫ x in K, A i x *
        (GKEK.gradP (fun z => χRj j z.2) (0, x)) i ∂volume) atTop
        (𝓝 (∫ x in K, A i x * gR x i ∂volume)) := by
    exact hgradientLimit (A i) (hALoc i) i
  let Lgrad : ℕ → ℝ := fun j =>
    ∫ x in K, ρ x * inner ℝ (V x)
      (GKEK.gradP (fun z => χRj j z.2) (0, x)) ∂volume
  let LgradLimit : ℝ := ∫ x in K, ρ x * inner ℝ (V x) (gR x) ∂volume
  have hsumTendsto : Tendsto
      (fun j => ∑ i : Fin d, ∫ x in K, A i x *
        (GKEK.gradP (fun z => χRj j z.2) (0, x)) i ∂volume) atTop
      (𝓝 (∑ i : Fin d, ∫ x in K, A i x * gR x i ∂volume)) := by
    classical
    have hsum (s : Finset (Fin d)) : Tendsto
        (fun j => ∑ i ∈ s, ∫ x in K, A i x *
          (GKEK.gradP (fun z => χRj j z.2) (0, x)) i ∂volume) atTop
        (𝓝 (∑ i ∈ s, ∫ x in K, A i x * gR x i ∂volume)) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        simpa [Finset.sum_insert hi] using (hgradientCoordinate i).add ih
    simpa using hsum Finset.univ
  have hgradSum (j : ℕ) : Lgrad j =
      ∑ i : Fin d, ∫ x in K, A i x *
        (GKEK.gradP (fun z => χRj j z.2) (0, x)) i ∂volume := by
    simpa [Lgrad, A, V, ρ] using
      stationaryPairingWeightedInnerSum K hK ρ hρK V hVK
        (fun x => GKEK.gradP (fun z => χRj j z.2) (0, x)) (hgradRjcont j)
  have hgradSumLimit : LgradLimit =
      ∑ i : Fin d, ∫ x in K, A i x * gR x i ∂volume := by
    simpa [LgradLimit, A, V, ρ] using
      stationaryPairingWeightedInnerSum K hK ρ hρK V hVK gR hgRcont
  have hgradSeq : Tendsto Lgrad atTop (𝓝 LgradLimit) := by
    have hseqEq : (fun j => Lgrad j) = fun j =>
        ∑ i : Fin d, ∫ x in K, A i x *
          (GKEK.gradP (fun z => χRj j z.2) (0, x)) i ∂volume := by
      funext j
      exact hgradSum j
    simpa [hseqEq, hgradSumLimit] using hsumTendsto
  have hzeroOutside (j : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) : χRj j x = 0 := by
    have hx' : x ∉ tsupport (χRj j) := fun h => hx ((hKj j).1 h)
    have hnot : x ∉ Function.support (χRj j) := fun h => hx' (subset_tsupport _ h)
    simpa [Function.support] using hnot
  have hgradZeroOutside (j : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) :
      GKEK.gradP (fun z => χRj j z.2) (0, x) = 0 :=
    (stationaryPairingTestDerivativesZero (χRj j)
      (fun h => hx ((hKj j).1 h))).2
  have htransportZeroOutside (j : ℕ) (x : GKEK.Phase d) (hx : x ∉ K) :
      hamiltonianTransport U (fun z => χRj j z.2) (0, x) = 0 := by
    have hderiv := stationaryPairingTestDerivativesZero (χRj j)
      (fun h => hx ((hKj j).1 h))
    simp [hamiltonianTransport, hderiv.1, hderiv.2]
  have hsourceRestrict (j : ℕ) :
      ∫ x, χRj j x * F x ∂μ = ∫ x in K, F x * χRj j x ∂μ := by
    calc
      ∫ x, χRj j x * F x ∂μ = ∫ x in K, χRj j x * F x ∂μ :=
        stationaryPairingIntegralRestrict hKmeas _ (by
          intro x hx
          rw [hzeroOutside j x hx]
          ring)
      _ = ∫ x in K, F x * χRj j x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => mul_comm _ _
  have htransportRestrict (j : ℕ) :
      ∫ x, (u x * w x) * hamiltonianTransport U (fun z => χRj j z.2) (0, x) ∂μ =
        ∫ x in K, (u x * w x) *
          hamiltonianTransport U (fun z => χRj j z.2) (0, x) ∂μ :=
    stationaryPairingIntegralRestrict hKmeas _ (fun x hx => by
      rw [htransportZeroOutside j x hx]
      ring)
  have hgradientRestrict (j : ℕ) :
      ∫ x, inner ℝ (V x) (GKEK.gradP (fun z => χRj j z.2) (0, x)) ∂μ =
        ∫ x in K, inner ℝ (V x)
          (GKEK.gradP (fun z => χRj j z.2) (0, x)) ∂μ :=
    stationaryPairingIntegralRestrict hKmeas _ (fun x hx => by
      rw [hgradZeroOutside j x hx]
      simp)
  have hidentity (j : ℕ) :
      ∫ x in K, F x * χRj j x ∂μ =
        ∫ x in K, (u x * w x) *
          hamiltonianTransport U (fun z => χRj j z.2) (0, x) ∂μ +
        γ * ε * Lgrad j := by
    have hpair := GKEK.Internal.Cauchy.localPairing U γ ε hγ hε hLip hU0
      u w r rStar G H hG hH hu hw hbounded hL2 (χRj j) ((hKj j).2)
    have hμtoVol : ∫ x in K, inner ℝ (V x)
        (GKEK.gradP (fun z => χRj j z.2) (0, x)) ∂μ = Lgrad j := by
      rw [stationaryPairingGibbsIntegralRestrict U ε hLip K hKmeas]
    rw [hsourceRestrict j, htransportRestrict j, hgradientRestrict j,
      hμtoVol] at hpair
    simpa [F] using hpair
  have hidentitySeq : Tendsto (fun j => ∫ x in K, F x * χRj j x ∂μ) atTop
      (𝓝 (∫ x in K, (u x * w x) * T x ∂μ + γ * ε * LgradLimit)) := by
    have hright : Tendsto (fun j =>
        (∫ x in K, (u x * w x) *
          hamiltonianTransport U (fun z => χRj j z.2) (0, x) ∂μ) + γ * ε * Lgrad j)
        atTop (𝓝 (∫ x in K, (u x * w x) * T x ∂μ + γ * ε * LgradLimit)) := by
      have hcoefGrad : Tendsto (fun j => γ * ε * Lgrad j) atTop
          (𝓝 (γ * ε * LgradLimit)) := by
        simpa [mul_assoc] using
          ((tendsto_const_nhds : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε))).mul hgradSeq)
      simpa using htransportSeq.add hcoefGrad
    exact hright.congr' (Filter.Eventually.of_forall fun j => (hidentity j).symm)
  have hsourceLimitR : Tendsto (fun j => ∫ x in K, F x * χRj j x ∂μ) atTop
      (𝓝 (∫ x in K, F x * χR x ∂μ)) := hsourceSeq
  have hsetEq : ∫ x in K, F x * χR x ∂μ = γ * ε * LgradLimit := by
    have heq := tendsto_nhds_unique hsourceLimitR hidentitySeq
    rw [htransportLimitZero] at heq
    linarith
  have hsourceFull : ∫ x, χR x * F x ∂μ = ∫ x in K, F x * χR x ∂μ := by
    have hzeroR (x : GKEK.Phase d) (hx : x ∉ K) : χR x = 0 := by
      have hx' : x ∉ tsupport χR := fun h => hx (hKU h)
      have hnot : x ∉ Function.support χR := fun h => hx' (subset_tsupport _ h)
      simpa [Function.support] using hnot
    calc
      ∫ x, χR x * F x ∂μ = ∫ x in K, χR x * F x ∂μ :=
        stationaryPairingIntegralRestrict hKmeas _ (by
          intro x hx
          rw [hzeroR x hx]
          ring)
      _ = ∫ x in K, F x * χR x ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => mul_comm _ _
  have hgradFull : LgradLimit = ∫ x, inner ℝ (V x) (gR x) ∂μ := by
    change ∫ x in K, ρ x * inner ℝ (V x) (gR x) ∂volume = _
    calc
      _ = ∫ x in K, inner ℝ (V x) (gR x) ∂μ :=
        (stationaryPairingGibbsIntegralRestrict U ε hLip K hKmeas _).symm
      _ = ∫ x, inner ℝ (V x) (gR x) ∂μ :=
        (stationaryPairingIntegralRestrict hKmeas _ (fun x hx => by
          have hx' : x ∉ tsupport χR := fun h => hx (hKU h)
          have hgzero := (stationaryPairingTestDerivativesZero χR hx').2
          simp [gR, hgzero])).symm
  calc
    ∫ x, χR x * F x ∂μ = ∫ x in K, F x * χR x ∂μ := hsourceFull
    _ = γ * ε * LgradLimit := hsetEq
    _ = γ * ε * ∫ x, inner ℝ (V x) (gR x) ∂μ := by rw [hgradFull]

set_option linter.style.haveILetI false in
/-- Stationary forward--adjoint pairing, equation (ca:eq:stationary-pairing). -/
theorem stationaryPairing {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u w r rStar : Phase d → ℝ) (G H : Phase d → Pos d)
    (hu : WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r)
    (hw : WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w rStar)
    (hG : HasWeakMomentumGradientOn Set.univ u G)
    (hH : HasWeakMomentumGradientOn Set.univ w H)
    (hbounded : EssentiallyBoundedOn volume Set.univ u ∧
      EssentiallyBoundedOn volume Set.univ w ∧
      EssentiallyBoundedOn volume Set.univ r ∧
      EssentiallyBoundedOn volume Set.univ rStar)
    (hL2 : MemLp G 2 (GKEK.gibbs U ε) ∧ MemLp H 2 (GKEK.gibbs U ε)) :
    ∫ x, r x * w x ∂GKEK.gibbs U ε =
      ∫ x, u x * rStar x ∂GKEK.gibbs U ε := by
  classical
  let μ : MeasureTheory.Measure (Phase d) := GKEK.gibbs U ε
  have hμle : μ ≤ volume := by
    simpa [μ] using stationaryPairingGibbsLeVolume U ε hε hU0
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  have hμfinite : μ Set.univ < ⊤ := by
    simpa [μ, GKEK.gibbsTotalMass] using hmass
  letI cStationaryPairingGlobalGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have huVol : MemLp u ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.1
  have hwVol : MemLp w ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2.1
  have hrVol : MemLp r ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2.2.1
  have hrStarVol : MemLp rStar ⊤ volume := by
    simpa [EssentiallyBoundedOn] using hbounded.2.2.2
  have huμ : MemLp u ⊤ μ := huVol.mono_measure hμle
  have hwμ : MemLp w ⊤ μ := hwVol.mono_measure hμle
  have hrμ : MemLp r ⊤ μ := hrVol.mono_measure hμle
  have hrStarμ : MemLp rStar ⊤ μ := hrStarVol.mono_measure hμle
  have hrwμ : MemLp (fun x => r x * w x) ⊤ μ := MemLp.mul hrμ hwμ
  have hurStarμ : MemLp (fun x => u x * rStar x) ⊤ μ :=
    MemLp.mul huμ hrStarμ
  have hrwInt : Integrable (fun x => r x * w x) μ :=
    memLp_one_iff_integrable.mp (hrwμ.mono_exponent (by norm_num))
  have hurStarInt : Integrable (fun x => u x * rStar x) μ :=
    memLp_one_iff_integrable.mp (hurStarμ.mono_exponent (by norm_num))
  let F : Phase d → ℝ := fun x => r x * w x - u x * rStar x
  have hFInt : Integrable F μ := by
    change Integrable ((fun x => r x * w x) - fun x => u x * rStar x) μ
    exact hrwInt.sub hurStarInt
  rcases stationaryPairingCutoffProfile_spec with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  let χ : ℝ → Phase d → ℝ := fun R x =>
    GKEK.hamiltonianCutoff stationaryPairingCutoffProfile U R x
  let g : ℝ → Phase d → Pos d := fun R x =>
    GKEK.gradP (fun z => GKEK.hamiltonianCutoff
      stationaryPairingCutoffProfile U R z.2) (0, x)
  let V : Phase d → Pos d := fun x => w x • G x - u x • H x
  let S : ℝ → ℝ := fun R => ∫ x, inner ℝ (V x) (g R x) ∂μ
  have hhamcont : Continuous (GKEK.ham U) :=
    stationaryPairingHamiltonianContinuous U hLip
  have hχcont (R : ℝ) : Continuous (χ R) := by
    change Continuous (fun x => stationaryPairingCutoffProfile (GKEK.ham U x / R))
    exact hχsmooth.continuous.comp (hhamcont.div_const R)
  have hprofileLimits := kineticCutoffApproximationProfileLimits U hU0
    stationaryPairingCutoffProfile hχmono hχone
  have hsourceLimit : Tendsto (fun R : ℝ => ∫ x, χ R x * F x ∂μ)
      atTop (𝓝 (∫ x, F x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun x => ‖F x‖)
    · exact Filter.Eventually.of_forall fun R =>
        (hχcont R).aestronglyMeasurable.mul hFInt.aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      filter_upwards with x
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have harg : 0 ≤ GKEK.ham U x / R := div_nonneg hham (by linarith)
      have hχx := (hχrange (GKEK.ham U x / R) harg).2
      have hχnorm : ‖χ R x‖ ≤ 1 := by
        change ‖stationaryPairingCutoffProfile (GKEK.ham U x / R)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg ((hχrange _ harg).1)]
        exact hχx
      calc
        ‖χ R x * F x‖ = ‖χ R x‖ * ‖F x‖ := norm_mul _ _
        _ ≤ 1 * ‖F x‖ := mul_le_mul_of_nonneg_right hχnorm (norm_nonneg _)
        _ = ‖F x‖ := one_mul _
    · exact hFInt.norm
    · filter_upwards with x
      have hχx : Tendsto (fun R : ℝ => χ R x) atTop (𝓝 1) := by
        simpa [χ] using hprofileLimits.2 x
      simpa [F] using hχx.mul
        (tendsto_const_nhds : Tendsto (fun _ : ℝ => F x) atTop (𝓝 (F x)))
  obtain ⟨C, hC, hcutoffBounds⟩ := kineticCutoffBounds hd γ ε hγ hε
    stationaryPairingCutoffProfile hχsmooth hχmono hχrange hχone hχzero
  have hGμ : MemLp G 2 μ := by simpa [μ] using hL2.1
  have hHμ : MemLp H 2 μ := by simpa [μ] using hL2.2
  have hVμ : MemLp V 2 μ := by
    have hwG : MemLp (fun x => w x • G x) 2 μ := MemLp.smul hwμ hGμ
    have huH : MemLp (fun x => u x • H x) 2 μ := MemLp.smul huμ hHμ
    change MemLp ((fun x => w x • G x) - fun x => u x • H x) 2 μ
    exact hwG.sub huH
  have hVInt : Integrable V μ :=
    memLp_one_iff_integrable.mp (hVμ.mono_exponent (by norm_num))
  have hmomentumCont : Continuous (GKEK.Phase.p : Phase d → Pos d) := by
    change Continuous ((Prod.snd : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact continuous_snd.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hderivCont : Continuous (deriv stationaryPairingCutoffProfile) :=
    hχsmooth.continuous_deriv (n := ∞) (by norm_num)
  have hgCont (R : ℝ) (hR : 0 < R) : Continuous (g R) := by
    have hEq : g R = fun x =>
        (deriv stationaryPairingCutoffProfile (GKEK.ham U x / R) / R) • x.p := by
      funext x
      exact stationaryPairingCutoffMomentumGradientFormula
        stationaryPairingCutoffProfile hχsmooth U R hR x
    rw [hEq]
    exact ((hderivCont.comp (hhamcont.div_const R)).div_const R).smul hmomentumCont
  have hgradSBound (R : ℝ) (hR : 1 ≤ R) :
      ‖S R‖ ≤ C * R ^ (-(1 / 2 : ℝ)) * ∫ x, ‖V x‖ ∂μ := by
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
    let B : ℝ := C * R ^ (-(1 / 2 : ℝ))
    have hB : 0 ≤ B := mul_nonneg hC (by positivity)
    have hpoint (x : Phase d) : ‖g R x‖ ≤ B := by
      exact (hcutoffBounds U hLip hU0 hConf R hR).1 x
    have hpairInt : Integrable (fun x => inner ℝ (V x) (g R x)) μ := by
      apply Integrable.mono' (hVInt.norm.const_mul B)
      · exact hVμ.aestronglyMeasurable.inner (hgCont R hRpos).aestronglyMeasurable
      · filter_upwards with x
        calc
          ‖inner ℝ (V x) (g R x)‖ ≤ ‖V x‖ * ‖g R x‖ := norm_inner_le_norm _ _
          _ ≤ ‖V x‖ * B := mul_le_mul_of_nonneg_left (hpoint x) (norm_nonneg _)
          _ = B * ‖V x‖ := by ring
    have hpairNorm : ∫ x, ‖inner ℝ (V x) (g R x)‖ ∂μ ≤
        B * ∫ x, ‖V x‖ ∂μ := by
      calc
        ∫ x, ‖inner ℝ (V x) (g R x)‖ ∂μ ≤ ∫ x, B * ‖V x‖ ∂μ :=
          integral_mono_ae hpairInt.norm (hVInt.norm.const_mul B)
            (Filter.Eventually.of_forall fun x => by
              calc
                ‖inner ℝ (V x) (g R x)‖ ≤ ‖V x‖ * ‖g R x‖ :=
                  norm_inner_le_norm _ _
                _ ≤ ‖V x‖ * B :=
                  mul_le_mul_of_nonneg_left (hpoint x) (norm_nonneg _)
                _ = B * ‖V x‖ := by ring)
        _ = B * ∫ x, ‖V x‖ ∂μ := integral_const_mul B _
    calc
      ‖S R‖ ≤ ∫ x, ‖inner ℝ (V x) (g R x)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ B * ∫ x, ‖V x‖ ∂μ := hpairNorm
      _ = C * R ^ (-(1 / 2 : ℝ)) * ∫ x, ‖V x‖ ∂μ := by rfl
  have hdecay : Tendsto
      (fun R : ℝ => C * R ^ (-(1 / 2 : ℝ)) * ∫ x, ‖V x‖ ∂μ)
      atTop (𝓝 0) := by
    have hscaled : Tendsto (fun R : ℝ => C * R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    simpa [mul_assoc] using hscaled.mul_const (∫ x, ‖V x‖ ∂μ)
  have hSzero : Tendsto S atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      hdecay.eventually (Iio_mem_nhds hδ)] with R hR hsmall
    have hnorm := hgradSBound R hR
    have hdist : dist (S R) 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hnorm) hsmall
    exact hdist
  have hfluxLimit : Tendsto (fun R : ℝ => γ * ε * S R) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hSzero)
  have hidentityEventually : ∀ᶠ R : ℝ in atTop,
      (∫ x, χ R x * F x ∂μ) = γ * ε * S R := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le (by norm_num) hR
    simpa [χ, F, S, V, g] using stationaryPairingLocalizedIdentity
      hd U γ ε hγ hε hLip hU0 hConf u w r rStar G H hu hw hG hH
      hbounded hL2 R hRpos
  have hsourceZero : Tendsto (fun R : ℝ => ∫ x, χ R x * F x ∂μ)
      atTop (𝓝 0) :=
    hfluxLimit.congr' (hidentityEventually.mono fun R hR => hR.symm)
  have hFzero : ∫ x, F x ∂μ = 0 := tendsto_nhds_unique hsourceLimit hsourceZero
  have hFzero' :
      (∫ x, r x * w x ∂μ) - (∫ x, u x * rStar x ∂μ) = 0 := by
    simpa [F, integral_sub hrwInt hurStarInt] using hFzero
  exact sub_eq_zero.mp hFzero'

end GKEK.Internal.Cauchy

end
