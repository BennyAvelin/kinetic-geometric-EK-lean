/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

import GeometricKineticEK.Helper.Capacity.CaEqKineticMassBounds
import GeometricKineticEK.Helper.Capacity.CaEqKineticSoftMassEquality
import GeometricKineticEK.Helper.Capacity.CaEqPdeSoftEnergyStationaryRoute
import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhasePairingLimits

/-! # Penalized stationary energy identity and bound -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem pdeSoftEnergy_indicatorOneMemIff
    {α : Type*} (s t : Set α) (x : α)
    (h : s.indicator (fun _ => (1 : ℝ)) x = t.indicator (fun _ => (1 : ℝ)) x) :
    x ∈ s ↔ x ∈ t := by
  classical
  constructor
  · intro hs
    by_contra ht
    simp [Set.indicator, hs, ht] at h
  · intro ht
    by_contra hs
    simp [Set.indicator, hs, ht] at h

private theorem pdeSoftEnergy_integralTendstoAgainstIntegrable
    {d : ℕ} (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (u : GKEK.Phase d → ℝ) (hu : Integrable u (volume.restrict K))
    (f : ℕ → GKEK.Phase d → ℝ) (g : GKEK.Phase d → ℝ)
    (hf : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hfsupport : ∀ n, tsupport (f n) ⊆ K) (hgsupport : tsupport g ⊆ K)
    (hconv : TendstoUniformly f g atTop) :
    Tendsto (fun n => ∫ x, u x * f n x ∂volume) atTop
      (𝓝 (∫ x, u x * g x ∂volume)) := by
  let μK := volume.restrict K
  have hconvEps : ∀ δ > 0, ∀ᶠ n in atTop, ∀ x, |f n x - g x| < δ := by
    intro δ hδ
    have hh := (Metric.tendstoUniformly_iff.mp hconv) δ hδ
    filter_upwards [hh] with n hn
    intro x
    simpa [Real.dist_eq, abs_sub_comm] using hn x
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hrestrict : Tendsto
      (fun n => ∫ x, u x * f n x ∂μK) atTop (𝓝 (∫ x, u x * g x ∂μK)) := by
    have hmeas : ∀ n, AEStronglyMeasurable (fun x => u x * f n x) μK := by
      intro n
      exact hu.aestronglyMeasurable.mul (hf n).aestronglyMeasurable
    have hgBound : ∃ B : ℝ, ∀ x ∈ K, |g x| ≤ B :=
      hK.exists_bound_of_continuousOn hg.continuousOn
    obtain ⟨B, hB⟩ := hgBound
    let C : ℝ := |B| + 1
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μK, ‖f n x‖ ≤ C := by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hconvEps 1 (by norm_num))
      filter_upwards [Filter.eventually_ge_atTop N] with n hn
      filter_upwards [ae_restrict_mem hKmeas] with x hx
      have hdiff := hN n hn x
      have hgx : |g x| ≤ B := hB x hx
      change |f n x| ≤ |B| + 1
      calc
        |f n x| = |(f n x - g x) + g x| := by congr 1; ring
        _ ≤ |f n x - g x| + |g x| := abs_add_le _ _
        _ ≤ |B| + 1 := by
          have hdiff' : |f n x - g x| ≤ 1 := hdiff.le
          have hgx' : |g x| ≤ |B| := hgx.trans (le_abs_self B)
          calc
            |f n x - g x| + |g x| ≤ 1 + |B| := add_le_add hdiff' hgx'
            _ = |B| + 1 := by ring
    have hpoint : ∀ᵐ x ∂μK,
        Tendsto (fun n => u x * f n x) atTop (𝓝 (u x * g x)) := by
      filter_upwards [] with x
      apply Metric.tendsto_nhds.mpr
      intro η hη
      have hden : 0 < |u x| + 1 := by positivity
      filter_upwards [hconvEps (η / (|u x| + 1)) (by positivity)] with n hn
      have hdist : |u x * f n x - u x * g x| =
          |u x| * |f n x - g x| := by rw [← abs_mul]; congr 1; ring
      have hprod : |u x * f n x - u x * g x| < η := by
        rw [hdist]
        calc
          |u x| * |f n x - g x| ≤ |u x| * (η / (|u x| + 1)) :=
            mul_le_mul_of_nonneg_left (hn x).le (abs_nonneg _)
          _ = η * (|u x| / (|u x| + 1)) := by ring
          _ < η * 1 := by
            apply mul_lt_mul_of_pos_left _ hη
            apply (div_lt_iff₀ hden).2
            nlinarith [abs_nonneg (u x)]
          _ = η := mul_one _
      simpa [Real.dist_eq] using hprod
    have hboundInt : Integrable (fun x => C * ‖u x‖) μK := hu.norm.const_mul C
    exact tendsto_integral_filter_of_dominated_convergence
      (fun x => C * ‖u x‖) (Filter.Eventually.of_forall hmeas)
      (by
        filter_upwards [hbound] with n hn
        filter_upwards [hn] with x hx
        calc
          ‖u x * f n x‖ = ‖u x‖ * ‖f n x‖ := norm_mul _ _
          _ ≤ ‖u x‖ * C := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
          _ = C * ‖u x‖ := by ring)
      hboundInt hpoint
  have hfullSeq (n : ℕ) :
      ∫ x, u x * f n x ∂volume = ∫ x, u x * f n x ∂μK := by
    have hsupport : tsupport (fun x => u x * f n x) ⊆ K :=
      (tsupport_mul_subset_right (f := u) (g := f n)).trans (hfsupport n)
    have hset : ∫ x in K, u x * f n x ∂volume =
        ∫ x, u x * f n x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_contra hne
      exact hx (hsupport (subset_tsupport _ (Function.mem_support.mpr hne)))
    simpa [μK] using hset.symm
  have hfullLimit :
      ∫ x, u x * g x ∂volume = ∫ x, u x * g x ∂μK := by
    have hsupport : tsupport (fun x => u x * g x) ⊆ K :=
      (tsupport_mul_subset_right (f := u) (g := g)).trans hgsupport
    have hset : ∫ x in K, u x * g x ∂volume = ∫ x, u x * g x ∂volume := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      by_contra hne
      exact hx (hsupport (subset_tsupport _ (Function.mem_support.mpr hne)))
    simpa [μK] using hset.symm
  have hfull := Tendsto.congr' (Filter.Eventually.of_forall fun n => (hfullSeq n).symm)
    hrestrict
  simpa only [← hfullLimit] using hfull

private theorem pdeSoftEnergy_stationaryPairing
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u r : GKEK.Phase d → ℝ)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε u φ =
      ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
  rcases heq with ⟨_, huLoc, hrLoc, heqTest⟩
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  obtain ⟨vPlus, vMinus, htests, _hPlusUniform, hMinusUniform,
      _hWeightedLimit, hOrdinaryLimit⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhasePairingLimits
      U γ ε hγ hε Set.univ isOpen_univ hULip .forward φ hφ
      (Set.subset_univ _) u huLoc
  let K : Set (GKEK.Phase d) := tsupport φ
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let g : GKEK.Phase d → ℝ := fun x => φ x * ρ x
  have hK : IsCompact K := hφ.2
  have hρData := GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
    U ε hε Set.univ hUlip.continuous.continuousOn
  have hρ : Continuous ρ := continuousOn_univ.mp hρData.1
  have hg : Continuous g := hφ.1.continuous.mul hρ
  have hseqSupport (n : ℕ) : tsupport (vMinus n) ⊆ K := (htests n).2.2.2.1
  have hlimitSupport : tsupport g ⊆ K := by
    dsimp [g, K]
    exact tsupport_mul_subset_left
  have hrK : Integrable r (volume.restrict K) :=
    hrLoc.integrableOn_compact_subset (Set.subset_univ K) hK
  have hsourceLimit := pdeSoftEnergy_integralTendstoAgainstIntegrable
    K hK r hrK vMinus g
    (fun n => (htests n).2.1.1.continuous) hg hseqSupport hlimitSupport hMinusUniform
  have hordinarySeq : Tendsto
      (fun n => ∫ x, r x * vMinus n x ∂volume) atTop
      (𝓝 (GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε u φ)) := by
    apply hOrdinaryLimit.congr'
    filter_upwards [] with n
    have hn := heqTest (vMinus n) (htests n).2.1 (Set.subset_univ _)
    simpa [GKEK.OrdinaryPhaseTestPairing] using hn
  have hρmeas : AEMeasurable (fun x => ENNReal.ofReal (ρ x)) volume :=
    (ENNReal.continuous_ofReal.comp hρ).measurable.aemeasurable
  have hρtop : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  have hdensityIntegral :
      ∫ x, r x * (φ x * ρ x) ∂volume =
        ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
    calc
      ∫ x, r x * (φ x * ρ x) ∂volume =
          ∫ x, (ENNReal.ofReal (ρ x)).toReal * (r x * φ x) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with x
            have hpos : 0 < ρ x := hρData.2 x
            rw [ENNReal.toReal_ofReal (le_of_lt hpos)]
            ring
      _ = ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
        rw [GKEK.gibbs]
        exact (integral_withDensity_eq_integral_toReal_smul₀
          hρmeas hρtop (fun x => r x * φ x)).symm
  have hlimits := tendsto_nhds_unique hordinarySeq hsourceLimit
  calc
    GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε u φ =
        ∫ x, r x * g x ∂volume := hlimits
    _ = ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
      simpa [g, ρ] using hdensityIntegral

set_option linter.style.haveILetI false in
set_option linter.style.haveILetI false in
private theorem pdeSoftEnergy_operatorIntegrable
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (fun x => |GKEK.adjOp U γ ε (fun z => φ z.2) (0, x)|)
      (GKEK.gibbs U ε) := by
  let K : Set (GKEK.Phase d) := tsupport φ
  let L : GKEK.Phase d → ℝ := fun x =>
    -GKEK.adjOp U γ ε (fun z => φ z.2) (0, x)
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hK : IsCompact K := hφ.2
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hOpData := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ hULip .forward φ hφ (Set.subset_univ _)
  have hLmeas : Measurable L := by
    simpa [L, GKEK.gibbsAdjointTestOperator, GKEK.adjOp] using hOpData.1
  have hLsupport : tsupport L ⊆ tsupport φ := by
    simpa [L, GKEK.gibbsAdjointTestOperator, GKEK.adjOp] using hOpData.2.2.1
  obtain ⟨C, _hC, hLbound⟩ := hOpData.2.2.2.2
  have hρData := GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
    U ε hε Set.univ hUlip.continuous.continuousOn
  have hρ : Continuous ρ := continuousOn_univ.mp hρData.1
  have hρmeas : Measurable (fun x => ENNReal.ofReal (ρ x)) :=
    (ENNReal.continuous_ofReal.comp hρ).measurable
  have hρtop : ∀ᵐ x ∂volume, ENNReal.ofReal (ρ x) < ⊤ := by
    filter_upwards [] with x
    exact ENNReal.ofReal_lt_top
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_abs.comp hρ).continuousOn
  let B : ℝ := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hρbound (x : GKEK.Phase d) (hx : x ∈ K) : |ρ x| ≤ B := by
    have hb : |ρ x| ≤ B₀ := by simpa using hB₀ x hx
    exact hb.trans (le_max_right _ _)
  let F : GKEK.Phase d → ℝ := fun x => ρ x * |L x|
  have hFmeas : AEStronglyMeasurable F (volume.restrict K) := by
    have hm : Measurable F := hρ.measurable.mul hLmeas.abs
    exact hm.aestronglyMeasurable
  let instPdeSoftEnergyCompactFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  letI instPdeSoftEnergyCompactFiniteLocal := instPdeSoftEnergyCompactFinite
  have hFbound : ∀ᵐ x ∂(volume.restrict K), ‖F x‖ ≤ B * C := by
    filter_upwards [hLbound, ae_restrict_mem hK.measurableSet] with x hx hxK
    have hrx : |ρ x| ≤ B := hρbound x hxK
    dsimp [F]
    rw [abs_mul, abs_abs]
    calc
      |ρ x| * |L x| ≤ B * C := by
        have hLx : |L x| ≤ C := by
          simpa [Real.norm_eq_abs, L, GKEK.gibbsAdjointTestOperator,
            GKEK.adjOp, abs_neg] using hx.1
        calc
          |ρ x| * |L x| ≤ B * |L x| :=
            mul_le_mul_of_nonneg_right hrx (abs_nonneg _)
          _ ≤ B * C := mul_le_mul_of_nonneg_left hLx hB
      _ = B * C := rfl
  have hFintK : Integrable F (volume.restrict K) :=
    Integrable.of_bound hFmeas (B * C) hFbound
  have hFsupport : Function.support F ⊆ K := by
    intro x hx
    by_contra hxK
    have hLzero : L x = 0 := by
      by_contra hn
      exact hxK (hLsupport (subset_tsupport L (Function.mem_support.mpr hn)))
    exact (Function.mem_support.mp hx) (by simp [F, hLzero])
  have hFint : Integrable F volume :=
    (integrableOn_iff_integrable_of_support_subset hFsupport).mp hFintK
  have hLAbsInt : Integrable (fun x => |L x|) (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    change Integrable (fun x => |L x|)
      (volume.withDensity fun x => ENNReal.ofReal (ρ x))
    rw [integrable_withDensity_iff hρmeas hρtop]
    have hEq : (fun x => |L x| * (ENNReal.ofReal (ρ x)).toReal) = F := by
      funext x
      calc
        |L x| * (ENNReal.ofReal (ρ x)).toReal = |L x| * ρ x := by
          rw [ENNReal.toReal_ofReal (le_of_lt (hρData.2 x))]
        _ = ρ x * |L x| := by ring
        _ = F x := rfl
    rw [hEq]
    exact hFint
  simpa [L, abs_neg] using hLAbsInt

private theorem pdeSoftEnergy_pairingAbsoluteBound
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : C(GKEK.Phase d, ℝ)) (huRange : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε u φ ≤
      ∫ x, |GKEK.adjOp U γ ε (fun z => φ z.2) (0, x)| ∂GKEK.gibbs U ε := by
  let L : GKEK.Phase d → ℝ := fun x =>
    -GKEK.adjOp U γ ε (fun z => φ z.2) (0, x)
  have hLAbsInt := pdeSoftEnergy_operatorIntegrable U hUlip γ ε hγ hε φ hφ
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hOpData := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ hULip .forward φ hφ (Set.subset_univ _)
  have hLmeas : Measurable L := by
    simpa [L, GKEK.gibbsAdjointTestOperator, GKEK.adjOp] using hOpData.1
  have hLAbsInt' : Integrable (fun x => |L x|) (GKEK.gibbs U ε) := by
    simpa [L, abs_neg] using hLAbsInt
  have hLInt : Integrable L (GKEK.gibbs U ε) := by
    refine hLAbsInt'.mono' hLmeas.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
  have huMeas : AEStronglyMeasurable (u : GKEK.Phase d → ℝ)
      (GKEK.gibbs U ε) := u.continuous.aestronglyMeasurable
  have huBound : ∀ᵐ x ∂GKEK.gibbs U ε, ‖u x‖ ≤ 1 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(huRange x).1], (huRange x).2⟩
  have hproductInt : Integrable (fun x => u x * L x) (GKEK.gibbs U ε) :=
    hLInt.bdd_mul huMeas huBound
  have hW : GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε u φ =
      ∫ x, u x * L x ∂GKEK.gibbs U ε := by
    simp [GKEK.GibbsWeightedPhaseTestPairing, L, GKEK.gibbsAdjointTestOperator]
  have hpos (x : GKEK.Phase d) : u x * L x ≤ |L x| := by
    calc
      u x * L x ≤ |u x * L x| := le_abs_self _
      _ = |u x| * |L x| := abs_mul _ _
      _ ≤ 1 * |L x| :=
        mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(huRange x).1], (huRange x).2⟩) (abs_nonneg _)
      _ = |L x| := one_mul _
  have hfirst : GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε u φ ≤
      ∫ x, |L x| ∂GKEK.gibbs U ε := by
    rw [hW]
    exact integral_mono_ae hproductInt hLAbsInt' (ae_of_all _ hpos)
  simpa [L, abs_neg] using hfirst

private theorem pdeSoftEnergy_withDensityRealApply
    {α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Set α)
    (f : α → ℝ≥0∞) (hs : MeasurableSet s)
    (hf : AEMeasurable f (μ.restrict s))
    (hfinite : (μ.withDensity f) s < ⊤) :
    (μ.withDensity f s).toReal = ∫ x in s, (f x).toReal ∂μ := by
  have hlinfinite : (∫⁻ x in s, f x ∂μ) ≠ ⊤ := by
    rw [← withDensity_apply f hs]
    exact ne_of_lt hfinite
  have hrestrictedFinite : (∫⁻ x, f x ∂(μ.restrict s)) ≠ ⊤ := by
    simpa only [Measure.restrict_apply hs] using hlinfinite
  have htoRealIntegrable : Integrable (fun x => (f x).toReal) (μ.restrict s) :=
    integrable_toReal_of_lintegral_ne_top hf hrestrictedFinite
  have hftop : ∀ᵐ x ∂(μ.restrict s), f x < ⊤ := ae_lt_top' hf hrestrictedFinite
  have hrealLIntegral :
      ∫ x, (f x).toReal ∂(μ.restrict s) =
        (∫⁻ x, f x ∂(μ.restrict s)).toReal := by
    calc
      ∫ x, (f x).toReal ∂(μ.restrict s) =
          (∫⁻ x, ENNReal.ofReal ((f x).toReal) ∂(μ.restrict s)).toReal :=
        integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x => ENNReal.toReal_nonneg)
          htoRealIntegrable.aestronglyMeasurable
      _ = (∫⁻ x, f x ∂(μ.restrict s)).toReal := by
        congr 1
        apply lintegral_congr_ae
        filter_upwards [hftop] with x hx
        exact ENNReal.ofReal_toReal (ne_of_lt hx)
  calc
    (μ.withDensity f s).toReal = (∫⁻ x in s, f x ∂μ).toReal := by
      rw [withDensity_apply f hs]
    _ = ∫ x in s, (f x).toReal ∂μ := by
      simpa only [Measure.restrict_apply hs] using hrealLIntegral.symm

private theorem pdeSoftEnergy_densityMassA
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : 0 < k)
    (A : Set (GKEK.Phase d)) (hA : IsBoundedLipschitzDomainClosure A)
    (h : C(GKEK.Phase d, ℝ)) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))) A).toReal =
      ∫ x in A, k * (1 - h x) ∂GKEK.gibbs U ε := by
  classical
  rcases hA with ⟨Ω, hΩ, hAclosure⟩
  have hAcompact : IsCompact A := by
    rw [hAclosure]
    exact hΩ.1.isCompact_closure
  have hAmeas : MeasurableSet A := hAcompact.measurableSet
  have hGibbsLeVolume : GKEK.gibbs U ε ≤ volume := by
    change volume.withDensity (fun x =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
    calc
      volume.withDensity (fun x =>
          ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
          volume.withDensity (fun _ => (1 : ℝ≥0∞)) := by
        apply withDensity_mono
        filter_upwards [] with x
        apply ENNReal.ofReal_le_one.mpr
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ GKEK.ham U x := by
          rw [GKEK.ham]
          exact add_nonneg (hU0 x.q) (by positivity)
        exact div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
      _ = volume := by simp
  let f : GKEK.Phase d → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))
  have hfmeas : Measurable f := by
    dsimp [f]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.indicator hAmeas)).mul
        (measurable_const.sub h.continuous.measurable))
  have hfdensity : f ≤ᵐ[GKEK.gibbs U ε] fun _ => ENNReal.ofReal k := by
    filter_upwards [] with x
    by_cases hx : x ∈ A
    · have hle : k * (1 - h x) ≤ k := by
        calc
          k * (1 - h x) ≤ k * 1 :=
            mul_le_mul_of_nonneg_left (sub_le_self 1 (hh x).1) hk.le
          _ = k := mul_one _
      simpa [f, Set.indicator_of_mem hx] using ENNReal.ofReal_le_ofReal hle
    · simp [f, Set.indicator, hx]
  have hmassBound : ((GKEK.gibbs U ε).withDensity f) A ≤
      ENNReal.ofReal k * volume A := by
    have hmeasureLe : (GKEK.gibbs U ε).withDensity f ≤
        volume.withDensity (fun _ => ENNReal.ofReal k) := by
      calc
        (GKEK.gibbs U ε).withDensity f ≤
            (GKEK.gibbs U ε).withDensity (fun _ => ENNReal.ofReal k) :=
          withDensity_mono hfdensity
        _ = ENNReal.ofReal k • GKEK.gibbs U ε := by rw [withDensity_const]
        _ ≤ ENNReal.ofReal k • volume :=
          IsOrderedSMul.smul_le_smul_left _ _ hGibbsLeVolume _
        _ = volume.withDensity (fun _ => ENNReal.ofReal k) := by rw [withDensity_const]
    calc
      ((GKEK.gibbs U ε).withDensity f) A ≤
          (volume.withDensity (fun _ => ENNReal.ofReal k)) A := hmeasureLe A
      _ = ENNReal.ofReal k * volume A := by simp [withDensity_const]
  have hfinite : ((GKEK.gibbs U ε).withDensity f) A < ⊤ := by
    exact lt_of_le_of_lt hmassBound
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hAcompact.measure_lt_top)
  have hmass := pdeSoftEnergy_withDensityRealApply A f hAmeas
    hfmeas.aemeasurable.restrict hfinite
  calc
    ((GKEK.gibbs U ε).withDensity f A).toReal =
        ∫ x in A, (f x).toReal ∂GKEK.gibbs U ε := hmass
    _ = ∫ x in A, k * (1 - h x) ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hAmeas] with x hx
      have hnonneg : 0 ≤ k * (1 - h x) :=
        mul_nonneg hk.le (sub_nonneg.mpr (hh x).2)
      simp [f, Set.indicator_of_mem hx, ENNReal.toReal_ofReal hnonneg]

private theorem pdeSoftEnergy_massBound
    {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (h : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (hforward : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x))
    (fA : GKEK.Phase d → ℝ) (hfA : IsKineticBoundaryLifting A.1 B.1 fA) :
    let M := GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
      γ hγ ε hε A B hAB ⟨k, hk⟩ h h
    let Cε := ∫ x, |GKEK.adjOp U γ ε (fun z => fA z.2) (0, x)|
      ∂GKEK.gibbs U ε
    (M.1 A.1).toReal ≤ Cε := by
  classical
  dsimp only
  let M := GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
    γ hγ ε hε A B hAB ⟨k, hk⟩ h h
  obtain ⟨OA, OB, _hOA, _hOB, hAOA, hBOB, _hdisj, hfAone, hfAzero⟩ := hfA.2
  obtain ⟨_, _, _, _, _, _, hAae, hBae⟩ :=
    GKEK.Internal.Capacity.kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf
      γ ε hγ hε A.1 B.1 A.2 B.2
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x
  have hrEq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1 r := by
    simpa [r] using hforward
  have hpair := pdeSoftEnergy_stationaryPairing U hUlip γ ε hγ hε h.1 r hrEq fA hfA.1
  have hsourceA : ∀ᵐ x ∂GKEK.gibbs U ε,
      r x * fA x = k * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - h.1 x) := by
    filter_upwards [hAae, hBae] with x hxAae hxBae
    by_cases hxA : x ∈ A.1
    · have hxIA : x ∈ interior A.1 := by
        have hxValue : (interior A.1).indicator (fun _ => (1 : ℝ)) x = 1 := by
          rw [← hxAae]
          simp [Set.indicator_of_mem hxA]
        by_contra hxNot
        simp [Set.indicator, hxNot] at hxValue
      have hxIB : x ∉ interior B.1 :=
        fun hx => Set.disjoint_left.mp hAB hxA (interior_subset hx)
      have hfx : fA x = 1 := hfAone x (hAOA hxA)
      simp [r, Set.indicator, hxA, hxIA, hxIB, hfx]
      ring
    · by_cases hxUnion : x ∈ interior A.1 ∪ interior B.1
      · have hxIB : x ∈ interior B.1 := by
          rcases hxUnion with hxIA | hxIB
          · exact (hxA (interior_subset hxIA)).elim
          · exact hxIB
        have hfx : fA x = 0 := hfAzero x (hBOB (interior_subset hxIB))
        have hxIA : x ∉ interior A.1 := fun hx => hxA (interior_subset hx)
        simp [r, Set.indicator, hxA, hxIB, hxIA, hfx]
      · have hxIA : x ∉ interior A.1 := fun hx => hxUnion (Or.inl hx)
        have hxIB : x ∉ interior B.1 := fun hx => hxUnion (Or.inr hx)
        simp [r, Set.indicator, hxA, hxIA, hxIB]
  have hsourceIntegral :
      ∫ x, r x * fA x ∂GKEK.gibbs U ε =
        ∫ x in A.1, k * (1 - h.1 x) ∂GKEK.gibbs U ε := by
    calc
      ∫ x, r x * fA x ∂GKEK.gibbs U ε =
          ∫ x, A.1.indicator (fun x => k * (1 - h.1 x)) x ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards [hsourceA] with x hx
            by_cases hxA : x ∈ A.1 <;>
              simp [Set.indicator, hxA, hx]
      _ = ∫ x in A.1, k * (1 - h.1 x) ∂GKEK.gibbs U ε := by
        have hAclosed : IsClosed A.1 := by
          rcases A.2 with ⟨Ω, _, hAcl⟩
          rw [hAcl]
          exact isClosed_closure
        exact integral_indicator hAclosed.measurableSet
  have hmassFormula := pdeSoftEnergy_densityMassA U hU0 ε hε k hk A.1 A.2 h.1 h.2
  have hpairMass : GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h.1 fA =
      (M.1 A.1).toReal := by
    calc
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h.1 fA =
          ∫ x, r x * fA x ∂GKEK.gibbs U ε := hpair
      _ = ∫ x in A.1, k * (1 - h.1 x) ∂GKEK.gibbs U ε := hsourceIntegral
      _ = (M.1 A.1).toReal := by
        simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures] using hmassFormula.symm
  rw [← hpairMass]
  exact pdeSoftEnergy_pairingAbsoluteBound U hUlip γ ε hγ hε h.1 h.2 fA hfA.1

private theorem pdeSoftEnergy_integrableOfBound
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (_hC : 0 ≤ C)
    (hbound : ∀ x, ‖f x‖ ≤ C) : Integrable f μ := by
  have hmem : MemLp f (⊤ : ℝ≥0∞) μ :=
    memLp_top_of_bound hf.aestronglyMeasurable C (ae_of_all _ hbound)
  exact hmem.integrable (by norm_num)

set_option linter.style.haveILetI false in
private theorem pdeSoftEnergy_algebra
    {d : ℕ} (U : GKEK.Pos d → ℝ) (γ ε k : ℝ) (hk : 0 < k)
    (A B : Set (GKEK.Phase d)) (hAB : Disjoint A B)
    (h : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (G : GKEK.Phase d → GKEK.Pos d)
    (hEnergy : GKEK.kineticEnergy U γ ε G =
      ∫ x, h.1 x * (k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h.1 x)
          ∂GKEK.gibbs U ε)
    (hAae : A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[GKEK.gibbs U ε]
      (interior A).indicator (fun _ => (1 : ℝ)))
    (hBae : B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[GKEK.gibbs U ε]
      (interior B).indicator (fun _ => (1 : ℝ)))
    (hAmeas : MeasurableSet A) (hBmeas : MeasurableSet B)
    (hμfinite : GKEK.gibbs U ε Set.univ < ⊤)
    (hMass : ((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h.1 x))) A).toReal =
        ∫ x in A, k * (1 - h.1 x) ∂GKEK.gibbs U ε) :
    GKEK.kineticEnergy U γ ε G +
        k * (∫ x in A, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k * (∫ x in B, (h.1 x) ^ 2 ∂GKEK.gibbs U ε) =
      ((GKEK.gibbs U ε).withDensity (fun x =>
        ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h.1 x))) A).toReal := by
  classical
  let μ := GKEK.gibbs U ε
  let I : Set (GKEK.Phase d) := interior A ∪ interior B
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.indicator (fun _ => (1 : ℝ)) x -
      k * I.indicator (fun _ => (1 : ℝ)) x * h.1 x
  let instPdeSoftEnergyGibbsFinite : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simpa [μ] using hμfinite
  letI instPdeSoftEnergyGibbsFiniteLocal := instPdeSoftEnergyGibbsFinite
  have hImeas : MeasurableSet I := by
    dsimp [I]
    exact isOpen_interior.measurableSet.union isOpen_interior.measurableSet
  have hAindMeas : Measurable (A.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) :=
    measurable_const.indicator hAmeas
  have hBindMeas : Measurable (B.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) :=
    measurable_const.indicator hBmeas
  have hIindMeas : Measurable (I.indicator (fun _ : GKEK.Phase d => (1 : ℝ))) :=
    measurable_const.indicator hImeas
  have hrMeas : Measurable r := by
    dsimp [r]
    exact (measurable_const.mul hAindMeas).sub
      ((measurable_const.mul hIindMeas).mul h.1.continuous.measurable)
  have hAindBound (x : GKEK.Phase d) :
      |A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
  have hIindBound (x : GKEK.Phase d) :
      |I.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| ≤ 1 := by
    by_cases hx : x ∈ I <;> simp [Set.indicator, hx]
  have hRBound (x : GKEK.Phase d) : |r x| ≤ 2 * k := by
    have hw : |h.1 x| ≤ 1 := abs_le.mpr ⟨by linarith [(h.2 x).1], (h.2 x).2⟩
    have hfirst : |k * A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x| ≤ k := by
      rw [abs_mul, abs_of_pos hk]
      calc
        k * |A.indicator (fun _ => (1 : ℝ)) x| ≤ k * 1 :=
          mul_le_mul_of_nonneg_left (hAindBound x) hk.le
        _ = k := by ring
    have hsecond :
        |k * I.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * h.1 x| ≤ k := by
      rw [abs_mul, abs_mul, abs_of_pos hk]
      calc
        k * |I.indicator (fun _ => (1 : ℝ)) x| * |h.1 x| =
            k * (|I.indicator (fun _ => (1 : ℝ)) x| * |h.1 x|) := by ring
        _ ≤ k * (1 * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hIindBound x) hw (abs_nonneg _) zero_le_one) hk.le
        _ = k := by ring
    dsimp [r, I]
    calc
      |k * A.indicator (fun _ => (1 : ℝ)) x -
          k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h.1 x|
          ≤ |k * A.indicator (fun _ => (1 : ℝ)) x| +
            |k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * h.1 x| := abs_sub _ _
      _ ≤ k + k := add_le_add hfirst hsecond
      _ = 2 * k := by ring
  have hProdMeas : Measurable (fun x => h.1 x * r x) :=
    h.1.continuous.measurable.mul hrMeas
  have hProdBound (x : GKEK.Phase d) : ‖h.1 x * r x‖ ≤ 2 * k := by
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |h.1 x| * |r x| ≤ 1 * (2 * k) :=
        mul_le_mul (abs_le.mpr ⟨by linarith [(h.2 x).1], (h.2 x).2⟩)
          (hRBound x) (abs_nonneg _) (by positivity)
      _ = 2 * k := by ring
  have hProdInt : Integrable (fun x => h.1 x * r x) μ := by
    exact pdeSoftEnergy_integrableOfBound _ hProdMeas (2 * k)
      (by positivity) hProdBound
  have hApenMeas : Measurable (A.indicator
      (fun x : GKEK.Phase d => k * (1 - h.1 x) ^ 2)) := by
    exact (measurable_const.mul
      ((measurable_const.sub h.1.continuous.measurable).pow_const 2)).indicator hAmeas
  have hBpenMeas : Measurable (B.indicator
      (fun x : GKEK.Phase d => k * (h.1 x) ^ 2)) := by
    exact (measurable_const.mul (h.1.continuous.measurable.pow_const 2)).indicator hBmeas
  have hApenBound (x : GKEK.Phase d) :
      ‖A.indicator (fun y : GKEK.Phase d => k * (1 - h.1 y) ^ 2) x‖ ≤ k := by
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hk.le (sq_nonneg _))]
      have hsq : (1 - h.1 x) ^ 2 ≤ 1 := by nlinarith [(h.2 x).1, (h.2 x).2]
      calc
        k * (1 - h.1 x) ^ 2 ≤ k * 1 := mul_le_mul_of_nonneg_left hsq hk.le
        _ = k := by ring
    · simp only [Set.indicator_of_notMem hx, norm_zero]
      exact hk.le
  have hBpenBound (x : GKEK.Phase d) :
      ‖B.indicator (fun y : GKEK.Phase d => k * (h.1 y) ^ 2) x‖ ≤ k := by
    by_cases hx : x ∈ B
    · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hk.le (sq_nonneg _))]
      have hsq : (h.1 x) ^ 2 ≤ 1 := by nlinarith [(h.2 x).1, (h.2 x).2]
      calc
        k * (h.1 x) ^ 2 ≤ k * 1 := mul_le_mul_of_nonneg_left hsq hk.le
        _ = k := by ring
    · simp only [Set.indicator_of_notMem hx, norm_zero]
      exact hk.le
  have hMassIntMeas : Measurable (A.indicator
      (fun x : GKEK.Phase d => k * (1 - h.1 x))) :=
    (measurable_const.mul (measurable_const.sub h.1.continuous.measurable)).indicator hAmeas
  have hMassIntBound (x : GKEK.Phase d) :
      ‖A.indicator (fun y : GKEK.Phase d => k * (1 - h.1 y)) x‖ ≤ k := by
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg hk.le (sub_nonneg.mpr (h.2 x).2))]
      calc
        k * (1 - h.1 x) ≤ k * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self 1 (h.2 x).1) hk.le
        _ = k := by ring
    · simp only [Set.indicator_of_notMem hx, norm_zero]
      exact hk.le
  have hApenInt : Integrable (A.indicator
      (fun x : GKEK.Phase d => k * (1 - h.1 x) ^ 2)) μ :=
    pdeSoftEnergy_integrableOfBound _ hApenMeas k (by positivity) hApenBound
  have hBpenInt : Integrable (B.indicator
      (fun x : GKEK.Phase d => k * (h.1 x) ^ 2)) μ :=
    pdeSoftEnergy_integrableOfBound _ hBpenMeas k (by positivity) hBpenBound
  have hMassInt : Integrable (A.indicator
      (fun x : GKEK.Phase d => k * (1 - h.1 x))) μ :=
    pdeSoftEnergy_integrableOfBound _ hMassIntMeas k (by positivity) hMassIntBound
  have hAset : k * ∫ x in A, (1 - h.1 x) ^ 2 ∂μ =
      ∫ x, A.indicator (fun x => k * (1 - h.1 x) ^ 2) x ∂μ := by
    calc
      k * ∫ x in A, (1 - h.1 x) ^ 2 ∂μ =
          ∫ x in A, k * (1 - h.1 x) ^ 2 ∂μ := by
            rw [← integral_const_mul]
      _ = ∫ x, A.indicator (fun x => k * (1 - h.1 x) ^ 2) x ∂μ :=
        (integral_indicator hAmeas).symm
  have hBset : k * ∫ x in B, (h.1 x) ^ 2 ∂μ =
      ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ := by
    calc
      k * ∫ x in B, (h.1 x) ^ 2 ∂μ =
          ∫ x in B, k * (h.1 x) ^ 2 ∂μ := by
            rw [← integral_const_mul]
      _ = ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ :=
        (integral_indicator hBmeas).symm
  have hpointAE :
      (fun x => h.1 x * r x + A.indicator
          (fun y => k * (1 - h.1 y) ^ 2) x + B.indicator
          (fun y => k * (h.1 y) ^ 2) x) =ᵐ[μ]
        (fun x => A.indicator (fun y => k * (1 - h.1 y)) x) := by
    filter_upwards [hAae, hBae] with x hxAae hxBae
    have hxAiff := pdeSoftEnergy_indicatorOneMemIff A (interior A) x hxAae
    have hxBiff := pdeSoftEnergy_indicatorOneMemIff B (interior B) x hxBae
    by_cases hxA : x ∈ interior A
    · have hxAmem : x ∈ A := hxAiff.mpr hxA
      have hxBmem : x ∉ B := by
        intro hx
        have hxB := hxBiff.mp hx
        exact Set.disjoint_left.mp hAB hxAmem hx
      simp [r, I, Set.indicator, hxA, hxAmem, hxBmem]
      ring
    · by_cases hxB : x ∈ interior B
      · have hxAmem : x ∉ A := by
          intro hx
          exact hxA (hxAiff.mp hx)
        have hxBmem : x ∈ B := interior_subset hxB
        simp [r, I, Set.indicator, hxA, hxB, hxAmem, hxBmem]
        ring
      · simp only [r, I]
        have hxAmem : x ∉ A := by
          intro hx
          exact hxA (hxAiff.mp hx)
        have hxBmem : x ∉ B := by
          intro hx
          exact hxB (hxBiff.mp hx)
        simp [Set.indicator, hxA, hxB, hxAmem, hxBmem]
  have hsumIntegral :
      (∫ x, h.1 x * r x ∂μ) +
          (∫ x, A.indicator (fun x => k * (1 - h.1 x) ^ 2) x ∂μ) +
          ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ =
        ∫ x, A.indicator (fun x => k * (1 - h.1 x)) x ∂μ := by
    calc
      _ = ∫ x, (h.1 x * r x +
          A.indicator (fun x => k * (1 - h.1 x) ^ 2) x) +
          B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ := by
        have hAdd1 :
            ∫ x, h.1 x * r x + A.indicator
              (fun x => k * (1 - h.1 x) ^ 2) x ∂μ =
              (∫ x, h.1 x * r x ∂μ) +
                ∫ x, A.indicator (fun x => k * (1 - h.1 x) ^ 2) x ∂μ :=
          integral_add hProdInt hApenInt
        have hAdd2 :
            ∫ x, (h.1 x * r x + A.indicator
              (fun x => k * (1 - h.1 x) ^ 2) x) +
              B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ =
              (∫ x, h.1 x * r x + A.indicator
                (fun x => k * (1 - h.1 x) ^ 2) x ∂μ) +
                ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ :=
          integral_add (hProdInt.add hApenInt) hBpenInt
        calc
          _ = (∫ x, h.1 x * r x ∂μ +
              ∫ x, A.indicator (fun x => k * (1 - h.1 x) ^ 2) x ∂μ) +
              ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ := rfl
          _ = (∫ x, h.1 x * r x +
              A.indicator (fun x => k * (1 - h.1 x) ^ 2) x ∂μ) +
              ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ := by
                exact congrArg (fun z : ℝ => z +
                  ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ) hAdd1.symm
          _ = ∫ x, (h.1 x * r x + A.indicator
              (fun x => k * (1 - h.1 x) ^ 2) x) +
              B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ := hAdd2.symm
      _ = ∫ x, A.indicator (fun x => k * (1 - h.1 x)) x ∂μ := by
        apply integral_congr_ae
        exact hpointAE
  calc
    GKEK.kineticEnergy U γ ε G +
        k * (∫ x in A, (1 - h.1 x) ^ 2 ∂μ) +
        k * (∫ x in B, (h.1 x) ^ 2 ∂μ) =
        (∫ x, h.1 x * r x ∂μ) +
          (∫ x, A.indicator (fun x => k * (1 - h.1 x) ^ 2) x ∂μ) +
          ∫ x, B.indicator (fun x => k * (h.1 x) ^ 2) x ∂μ := by
      rw [hEnergy, hAset, hBset]
    _ = ∫ x, A.indicator (fun x => k * (1 - h.1 x)) x ∂μ := hsumIntegral
    _ = ∫ x in A, k * (1 - h.1 x) ∂μ := integral_indicator hAmeas
    _ = ((GKEK.gibbs U ε).withDensity (fun x =>
        ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h.1 x))) A).toReal :=
      hMass.symm

set_option linter.style.haveILetI false in
/-- Equation (ca:eq:pde-soft-energy): the forward and adjoint penalized energies equal their
finite-penalty terminal masses, and both are bounded by the fixed lifting norm. -/
theorem pdeSoftEnergy {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (h hStar : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (G GStar : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn Set.univ h.1 G)
    (hGStar : GKEK.HasWeakMomentumGradientOn Set.univ hStar.1 GStar)
    (hGmem : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hGStarMem : MemLp GStar (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hforward : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε h.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * h.1 x))
    (hadjoint : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hStar.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar.1 x))
    (fA : GKEK.Phase d → ℝ)
    (hfA : GKEK.Internal.Capacity.IsKineticBoundaryLifting A.1 B.1 fA) :
    let M := GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
      γ hγ ε hε A B hAB ⟨k, hk⟩ h hStar
    let Cε := ∫ x, |GKEK.adjOp U γ ε (fun z => fA z.2) (0, x)|
      ∂GKEK.gibbs U ε
    GKEK.kineticEnergy U γ ε G +
        k * (∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k * (∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε) = (M.1 A.1).toReal ∧
      GKEK.kineticEnergy U γ ε GStar +
        k * (∫ x in A.1, (1 - hStar.1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k * (∫ x in B.1, (hStar.1 x) ^ 2 ∂GKEK.gibbs U ε) =
          (M.2.2.1 A.1).toReal ∧
      GKEK.kineticEnergy U γ ε G +
        k * (∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k * (∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε ∧
      GKEK.kineticEnergy U γ ε GStar +
        k * (∫ x in A.1, (1 - hStar.1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k * (∫ x in B.1, (hStar.1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε ∧
      (M.1 A.1).toReal ≤ Cε ∧ (M.2.2.1 A.1).toReal ≤ Cε := by
  classical
  dsimp only
  let M := GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf
    γ hγ ε hε A B hAB ⟨k, hk⟩ h hStar
  let Cε : ℝ := ∫ x, |GKEK.adjOp U γ ε (fun z => fA z.2) (0, x)|
    ∂GKEK.gibbs U ε
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hUconf with ⟨c, hc, C, hC, hconf⟩
    exact ⟨c, C, hc, hC, hconf⟩
  have hGibbsMass : GKEK.gibbs U ε Set.univ < ⊤ := by
    simpa [GKEK.gibbsTotalMass] using
      (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight hd U ε hε hUlip hU0 hConf).1
  have hGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := ⟨hGibbsMass⟩
  haveI instPdeSoftEnergyGibbsFinite := hGibbsFinite
  have hbounded : ∀ x, 0 ≤ h.1 x ∧ h.1 x ≤ 1 ∧
      0 ≤ hStar.1 x ∧ hStar.1 x ≤ 1 := by
    intro x
    exact ⟨(h.2 x).1, (h.2 x).2, (hStar.2 x).1, (hStar.2 x).2⟩
  have hroute := pdeSoftStationaryEnergyRoute hd U hUlip hU0 hUconf γ ε k
    hγ hε hk A B hAB h.1 hStar.1 G GStar hG hGStar hGmem hGStarMem
    hbounded hforward hadjoint
  obtain ⟨hEnergy, hEnergyStar⟩ := hroute
  have hAclosed : IsClosed A.1 := by
    rcases A.2 with ⟨Ω, _, hAcl⟩
    rw [hAcl]
    exact isClosed_closure
  have hBclosed : IsClosed B.1 := by
    rcases B.2 with ⟨Ω, _, hBcl⟩
    rw [hBcl]
    exact isClosed_closure
  have hAmeas : MeasurableSet A.1 := hAclosed.measurableSet
  have hBmeas : MeasurableSet B.1 := hBclosed.measurableSet
  obtain ⟨_, _, _, _, _, _, hAae, hBae⟩ :=
    GKEK.Internal.Capacity.kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf
      γ ε hγ hε A.1 B.1 A.2 B.2
  have hmassEquality := GKEK.Internal.Capacity.kineticSoftMassEquality hd U hUlip hU0
    hUconf γ ε k hγ hε hk A B hAB h hStar G GStar hG hGStar hGmem hGStarMem
    hforward hadjoint
  have hmassEqualityReal : (M.1 A.1).toReal = (M.2.2.1 A.1).toReal := by
    simpa [M] using congrArg ENNReal.toReal hmassEquality
  have hmassA : (M.1 A.1).toReal =
      ∫ x in A.1, k * (1 - h.1 x) ∂GKEK.gibbs U ε := by
    have hm := pdeSoftEnergy_densityMassA U hU0 ε hε k hk A.1 A.2 h.1 h.2
    simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures] using hm
  have hmassAStar : (M.2.2.1 A.1).toReal =
      ∫ x in A.1, k * (1 - hStar.1 x) ∂GKEK.gibbs U ε := by
    have hm := pdeSoftEnergy_densityMassA U hU0 ε hε k hk A.1 A.2 hStar.1 hStar.2
    simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures] using hm
  have hidentityRaw := pdeSoftEnergy_algebra U γ ε k hk A.1 B.1 hAB h G
    hEnergy hAae hBae hAmeas hBmeas hGibbsMass hmassA
  have hidentityStarRaw := pdeSoftEnergy_algebra U γ ε k hk A.1 B.1 hAB hStar GStar
    hEnergyStar hAae hBae hAmeas hBmeas hGibbsMass hmassAStar
  have hidentity : GKEK.kineticEnergy U γ ε G +
      k * (∫ x in A.1, (1 - h.1 x) ^ 2 ∂GKEK.gibbs U ε) +
      k * (∫ x in B.1, (h.1 x) ^ 2 ∂GKEK.gibbs U ε) = (M.1 A.1).toReal := by
    simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures] using hidentityRaw
  have hidentityStar : GKEK.kineticEnergy U γ ε GStar +
      k * (∫ x in A.1, (1 - hStar.1 x) ^ 2 ∂GKEK.gibbs U ε) +
      k * (∫ x in B.1, (hStar.1 x) ^ 2 ∂GKEK.gibbs U ε) =
        (M.2.2.1 A.1).toReal := by
    simpa [M, GKEK.Internal.Capacity.kineticSoftMeasures] using hidentityStarRaw
  have hmassUpper : (M.1 A.1).toReal ≤ Cε := by
    change ((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - h.1 x))) A.1).toReal ≤ Cε
    exact pdeSoftEnergy_massBound hd U hUlip hU0 hUconf
      γ ε k hγ hε hk A B hAB h hforward fA hfA
  have hmassStarUpper : (M.2.2.1 A.1).toReal ≤ Cε := by
    rw [← hmassEqualityReal]
    exact hmassUpper
  exact ⟨hidentity, hidentityStar, by rw [hidentity]; exact hmassUpper,
    by rw [hidentityStar]; exact hmassStarUpper, hmassUpper, hmassStarUpper⟩

end GKEK.Internal.Capacity

end

