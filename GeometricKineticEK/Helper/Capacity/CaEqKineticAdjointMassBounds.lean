/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhasePairingLimits
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds

/-! # Adjoint mass test formulas and bounds -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

private theorem kineticAdjointMassBounds_integralTendstoAgainstIntegrable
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

private theorem kineticAdjointMassBounds_stationaryPairing
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u r : GKEK.Phase d → ℝ)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε u r)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ =
      ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
  rcases heq with ⟨_, huLoc, hrLoc, heqTest⟩
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  obtain ⟨vPlus, vMinus, htests, _hPlusUniform, hMinusUniform,
      _hWeightedLimit, hOrdinaryLimit⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhasePairingLimits
      U γ ε hγ hε Set.univ isOpen_univ hULip .adjoint φ hφ
      (Set.subset_univ _) u huLoc
  let K : Set (GKEK.Phase d) := tsupport φ
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let g : GKEK.Phase d → ℝ := fun x => φ x * ρ x
  have hK : IsCompact K := hφ.2
  have hρData := GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
    U ε hε Set.univ hUlip.continuous.continuousOn
  have hρ : Continuous ρ := continuousOn_univ.mp hρData.1
  have hg : Continuous g := hφ.1.continuous.mul hρ
  have hKsub : tsupport φ ⊆ Set.univ := Set.subset_univ _
  have hKq : GKEK.Phase.q '' K ⊆ GKEK.Phase.q '' Set.univ := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, Set.mem_univ _, rfl⟩
  have hseqSupport (n : ℕ) : tsupport (vMinus n) ⊆ K :=
    (htests n).2.2.2.1
  have hlimitSupport : tsupport g ⊆ K := by
    dsimp [g, K]
    exact tsupport_mul_subset_left
  have hrK : Integrable r (volume.restrict K) :=
    hrLoc.integrableOn_compact_subset (Set.subset_univ K) hK
  have hsourceLimit := kineticAdjointMassBounds_integralTendstoAgainstIntegrable
    K hK r hrK vMinus g
    (fun n => (htests n).2.1.1.continuous) hg hseqSupport hlimitSupport hMinusUniform
  have hordinarySeq : Tendsto
      (fun n => ∫ x, r x * vMinus n x ∂volume) atTop
      (𝓝 (GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ)) := by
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
      ∫ x, r x * (φ x * ρ x) ∂volume = ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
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
    GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ =
        ∫ x, r x * g x ∂volume := hlimits
    _ = ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
      simpa [g, ρ] using hdensityIntegral

set_option linter.style.haveILetI false in
private theorem kineticAdjointMassBounds_operatorIntegrable
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Integrable (fun x => |GKEK.generator U γ ε (fun z => φ z.2) (0, x)|)
      (GKEK.gibbs U ε) := by
  let K : Set (GKEK.Phase d) := tsupport φ
  let L : GKEK.Phase d → ℝ := fun x =>
    -GKEK.generator U γ ε (fun z => φ z.2) (0, x)
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hK : IsCompact K := hφ.2
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hOpData :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
      U γ ε hγ hε Set.univ isOpen_univ hULip .adjoint φ hφ (Set.subset_univ _)
  have hLmeas : Measurable L := by
    simpa [L, GKEK.gibbsAdjointTestOperator, GKEK.generator] using hOpData.1
  have hLsupport : tsupport L ⊆ tsupport φ := by
    simpa [L, GKEK.gibbsAdjointTestOperator, GKEK.generator] using hOpData.2.2.1
  obtain ⟨C, hC, hLbound⟩ := hOpData.2.2.2.2
  have hρData := GKEK.Internal.Cauchy.weightedTestsEquivalenceDensityContinuousOn
    U ε hε Set.univ hULip.continuousOn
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
    have hm : Measurable F := by
      apply Measurable.mul hρ.measurable
      exact (hLmeas.abs)
    exact hm.aestronglyMeasurable
  letI instCapacityKineticAdjointMassBoundsKFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  have hFbound : ∀ᵐ x ∂(volume.restrict K), ‖F x‖ ≤ B * C := by
    filter_upwards [hLbound, ae_restrict_mem hK.measurableSet] with x hx hxK
    have hrx : |ρ x| ≤ B := hρbound x hxK
    dsimp [F]
    rw [abs_mul, abs_abs]
    calc
      |ρ x| * |L x| ≤ B * C := by
        have hLx : |L x| ≤ C := by
          simpa [Real.norm_eq_abs, L, GKEK.gibbsAdjointTestOperator,
            GKEK.generator, abs_neg] using hx.1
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

private theorem kineticAdjointMassBounds_pairingAbsoluteBound
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : C(GKEK.Phase d, ℝ)) (huRange : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ ≤
      ∫ x, |GKEK.generator U γ ε (fun z => φ z.2) (0, x)| ∂GKEK.gibbs U ε ∧
    -GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ ≤
      ∫ x, |GKEK.generator U γ ε (fun z => φ z.2) (0, x)| ∂GKEK.gibbs U ε := by
  let L : GKEK.Phase d → ℝ := fun x =>
    -GKEK.generator U γ ε (fun z => φ z.2) (0, x)
  have hLAbsInt := kineticAdjointMassBounds_operatorIntegrable U hUlip γ ε hγ hε φ hφ
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hOpData :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
      U γ ε hγ hε Set.univ isOpen_univ hULip .adjoint φ hφ (Set.subset_univ _)
  have hLmeas : Measurable L := by
    simpa [L, GKEK.gibbsAdjointTestOperator, GKEK.generator] using hOpData.1
  have hLAbsInt' : Integrable (fun x => |L x|) (GKEK.gibbs U ε) := by
    simpa [L, abs_neg] using hLAbsInt
  have hLInt : Integrable L (GKEK.gibbs U ε) := by
    refine hLAbsInt'.mono' hLmeas.aestronglyMeasurable ?_
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
  have huMeas : AEStronglyMeasurable (u : GKEK.Phase d → ℝ) (GKEK.gibbs U ε) :=
    u.continuous.aestronglyMeasurable
  have huBound : ∀ᵐ x ∂GKEK.gibbs U ε, ‖u x‖ ≤ 1 := by
    filter_upwards [] with x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(huRange x).1], (huRange x).2⟩
  have hproductInt : Integrable (fun x => u x * L x) (GKEK.gibbs U ε) :=
    hLInt.bdd_mul huMeas huBound
  have hW : GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ =
      ∫ x, u x * L x ∂GKEK.gibbs U ε := by
    simp [GKEK.GibbsWeightedPhaseTestPairing, L,
      GKEK.gibbsAdjointTestOperator]
  have hpos (x : GKEK.Phase d) : u x * L x ≤ |L x| := by
    calc
      u x * L x ≤ |u x * L x| := le_abs_self _
      _ = |u x| * |L x| := abs_mul _ _
      _ ≤ 1 * |L x| :=
        mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(huRange x).1], (huRange x).2⟩) (abs_nonneg _)
      _ = |L x| := one_mul _
  have hneg (x : GKEK.Phase d) : -(u x * L x) ≤ |L x| := by
    calc
      -(u x * L x) ≤ |-(u x * L x)| := le_abs_self _
      _ = |u x| * |L x| := by rw [abs_neg, abs_mul]
      _ ≤ 1 * |L x| :=
        mul_le_mul_of_nonneg_right
          (abs_le.mpr ⟨by linarith [(huRange x).1], (huRange x).2⟩) (abs_nonneg _)
      _ = |L x| := one_mul _
  have hfirst :
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ ≤
        ∫ x, |L x| ∂GKEK.gibbs U ε := by
    rw [hW]
    exact integral_mono_ae hproductInt hLAbsInt' (ae_of_all _ hpos)
  have hsecond :
      -GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε u φ ≤
        ∫ x, |L x| ∂GKEK.gibbs U ε := by
    rw [hW]
    calc
      -(∫ x, u x * L x ∂GKEK.gibbs U ε) =
          ∫ x, -(u x * L x) ∂GKEK.gibbs U ε :=
            (integral_neg (fun x => u x * L x)).symm
      _ ≤ ∫ x, |L x| ∂GKEK.gibbs U ε :=
        integral_mono_ae hproductInt.neg hLAbsInt' (ae_of_all _ hneg)
  simpa [L, abs_neg] using And.intro hfirst hsecond

private theorem kineticAdjointMassBounds_withDensityRealApply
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
          ((∫⁻ x, ENNReal.ofReal ((f x).toReal) ∂(μ.restrict s))).toReal :=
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

private theorem kineticAdjointMassBounds_densityMeasureFinite {d : ℕ}
    (μ : Measure (GKEK.Phase d)) (hμle : μ ≤ volume)
    (s : Set (GKEK.Phase d)) (hs : IsCompact s) (k : ℝ)
    (f : GKEK.Phase d → ℝ≥0∞)
    (hf : f ≤ᵐ[μ] fun _ => ENNReal.ofReal k) : (μ.withDensity f) s < ⊤ := by
  have hmeasureLe : μ.withDensity f ≤ volume.withDensity (fun _ => ENNReal.ofReal k) := by
    calc
      μ.withDensity f ≤ μ.withDensity (fun _ => ENNReal.ofReal k) := withDensity_mono hf
      _ = ENNReal.ofReal k • μ := by rw [withDensity_const]
      _ ≤ ENNReal.ofReal k • volume :=
        IsOrderedSMul.smul_le_smul_left μ volume hμle (ENNReal.ofReal k)
      _ = volume.withDensity (fun _ => ENNReal.ofReal k) := by rw [withDensity_const]
  have hsvolume : volume s < ⊤ := hs.measure_lt_top
  have hmassBound : (μ.withDensity f) s ≤ ENNReal.ofReal k * volume s := by
    calc
      (μ.withDensity f) s ≤ (volume.withDensity (fun _ => ENNReal.ofReal k)) s :=
        hmeasureLe s
      _ = ENNReal.ofReal k * volume s := by simp [withDensity_const]
  exact lt_of_le_of_lt hmassBound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hsvolume)

private theorem kineticAdjointMassBounds_densityMassA
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : 0 < k) (A : Set (GKEK.Phase d))
    (hA : IsBoundedLipschitzDomainClosure A) (h : C(GKEK.Phase d, ℝ))
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - h x))) A).toReal =
      ∫ x in A, k * (1 - h x) ∂GKEK.gibbs U ε := by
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
  have hfinite := kineticAdjointMassBounds_densityMeasureFinite (GKEK.gibbs U ε)
    hGibbsLeVolume A hAcompact k f hfdensity
  have hmass := kineticAdjointMassBounds_withDensityRealApply A f hAmeas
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

private theorem kineticAdjointMassBounds_densityMassB
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hU0 : ∀ q, 0 ≤ U q)
    (ε : ℝ) (hε : 0 < ε) (k : ℝ) (hk : 0 < k)
    (B : Set (GKEK.Phase d)) (hB : IsBoundedLipschitzDomainClosure B)
    (h : C(GKEK.Phase d, ℝ)) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    ((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * B.indicator (fun _ => (1 : ℝ)) x * h x)) B).toReal =
      ∫ x in B, k * h x ∂GKEK.gibbs U ε := by
  rcases hB with ⟨Ω, hΩ, hBclosure⟩
  have hBcompact : IsCompact B := by
    rw [hBclosure]
    exact hΩ.1.isCompact_closure
  have hBmeas : MeasurableSet B := hBcompact.measurableSet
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
    ENNReal.ofReal (k * B.indicator (fun _ => (1 : ℝ)) x * h x)
  have hfmeas : Measurable f := by
    dsimp [f]
    exact ENNReal.measurable_ofReal.comp
      ((measurable_const.mul (measurable_const.indicator hBmeas)).mul h.continuous.measurable)
  have hfdensity : f ≤ᵐ[GKEK.gibbs U ε] fun _ => ENNReal.ofReal k := by
    filter_upwards [] with x
    by_cases hx : x ∈ B
    · have hle : k * h x ≤ k := by
        calc
          k * h x ≤ k * 1 := mul_le_mul_of_nonneg_left (hh x).2 hk.le
          _ = k := mul_one _
      simpa [f, Set.indicator_of_mem hx] using ENNReal.ofReal_le_ofReal hle
    · simp [f, Set.indicator, hx]
  have hfinite := kineticAdjointMassBounds_densityMeasureFinite (GKEK.gibbs U ε)
    hGibbsLeVolume B hBcompact k f hfdensity
  have hmass := kineticAdjointMassBounds_withDensityRealApply B f hBmeas
    hfmeas.aemeasurable.restrict hfinite
  calc
    ((GKEK.gibbs U ε).withDensity f B).toReal =
        ∫ x in B, (f x).toReal ∂GKEK.gibbs U ε := hmass
    _ = ∫ x in B, k * h x ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hBmeas] with x hx
      have hnonneg : 0 ≤ k * h x := mul_nonneg hk.le (hh x).1
      simp [f, Set.indicator_of_mem hx, ENNReal.toReal_ofReal hnonneg]

/-- Adjoint source mass formulas and uniform test bounds for equation
(ca:eq:kinetic-adjoint-mass-bounds). -/
theorem kineticAdjointMassTestBounds {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε k : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hk : 0 < k)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1)
    (h hStar : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (hstationary : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε hStar.1
      (fun x => k * A.1.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar.1 x))
    (fA fB : GKEK.Phase d → ℝ) (hfA : GKEK.IsPhaseTest fA) (hfB : GKEK.IsPhaseTest fB)
    (OA OB : Set (GKEK.Phase d)) (hOA : IsOpen OA) (hOB : IsOpen OB)
    (hAOA : A.1 ⊆ OA) (hBOB : B.1 ⊆ OB)
    (hAvalues : ∀ x ∈ OA, fA x = 1) (hAzero : ∀ x ∈ OB, fA x = 0)
    (hBvalues : ∀ x ∈ OB, fB x = 1) (hBzero : ∀ x ∈ OA, fB x = 0) :
    let M := GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
      A B hAB ⟨k, hk⟩ h hStar
    (M.2.2.1 A.1).toReal = GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar.1 fA ∧
    (M.2.2.2 B.1).toReal = -GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar.1 fB ∧
    (M.2.2.1 A.1).toReal ≤ ∫ x, |GKEK.generator U γ ε (fun z => fA z.2) (0, x)| ∂GKEK.gibbs U ε ∧
    (M.2.2.2 B.1).toReal ≤
      ∫ x, |GKEK.generator U γ ε (fun z => fB z.2) (0, x)| ∂GKEK.gibbs U ε := by
  classical
  have _hOA := hOA
  have _hOB := hOB
  dsimp only
  let M := GKEK.Internal.Capacity.kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε
    A B hAB ⟨k, hk⟩ h hStar
  have hAmeas : MeasurableSet A.1 := by
    rcases A.2 with ⟨Ω, _, hΩ⟩
    rw [hΩ]
    exact isClosed_closure.measurableSet
  have hBmeas : MeasurableSet B.1 := by
    rcases B.2 with ⟨Ω, _, hΩ⟩
    rw [hΩ]
    exact isClosed_closure.measurableSet
  have hmassA : (M.2.2.1 A.1).toReal = ∫ x in A.1, k * (1 - hStar.1 x) ∂GKEK.gibbs U ε := by
    change ((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - hStar.1 x))) A.1).toReal = _
    exact kineticAdjointMassBounds_densityMassA U hU0 ε hε k hk A.1 A.2 hStar.1 hStar.2
  have hmassB : (M.2.2.2 B.1).toReal = ∫ x in B.1, k * hStar.1 x ∂GKEK.gibbs U ε := by
    change ((GKEK.gibbs U ε).withDensity (fun x =>
      ENNReal.ofReal (k * B.1.indicator (fun _ => (1 : ℝ)) x * hStar.1 x)) B.1).toReal = _
    exact kineticAdjointMassBounds_densityMassB U hU0 ε hε k hk B.1 B.2 hStar.1 hStar.2
  obtain ⟨_, _, _, _, _, _, hAae, hBae⟩ :=
    GKEK.Internal.Capacity.kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf
      γ ε hγ hε A.1 B.1 A.2 B.2
  let r : GKEK.Phase d → ℝ := fun x =>
    k * A.1.indicator (fun _ => (1 : ℝ)) x -
      k * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * hStar.1 x
  have hsourceA : ∀ᵐ x ∂GKEK.gibbs U ε,
      r x * fA x = k * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - hStar.1 x) := by
    filter_upwards [hAae] with x hxBoundary
    by_cases hxA : x ∈ A.1
    · have hxIA : x ∈ interior A.1 := by
        have hxValue : (interior A.1).indicator (fun _ => (1 : ℝ)) x = 1 := by
          rw [← hxBoundary]
          simp [Set.indicator_of_mem hxA]
        by_contra hxNot
        simp [Set.indicator, hxNot] at hxValue
      have hxIB : x ∉ interior B.1 :=
        fun hx => Set.disjoint_left.mp hAB hxA (interior_subset hx)
      have hfx : fA x = 1 := hAvalues x (hAOA hxA)
      simp [r, Set.indicator, hxA, hxIA, hxIB, hfx]
      ring
    · by_cases hxUnionSet : x ∈ interior A.1 ∪ interior B.1
      · have hxIB : x ∈ interior B.1 := by
          rcases hxUnionSet with hxIA | hxIB
          · exact (hxA (interior_subset hxIA)).elim
          · exact hxIB
        have hfx : fA x = 0 := hAzero x (hBOB (interior_subset hxIB))
        simp [r, Set.indicator, hxA, hxIB, hfx]
      · have hxIA : x ∉ interior A.1 := fun hx => hxUnionSet (Or.inl hx)
        have hxIB : x ∉ interior B.1 := fun hx => hxUnionSet (Or.inr hx)
        simp [r, Set.indicator, hxA, hxIA, hxIB]
  have hsourceB : ∀ᵐ x ∂GKEK.gibbs U ε,
      r x * fB x = -k * B.1.indicator (fun _ => (1 : ℝ)) x * hStar.1 x := by
    filter_upwards [hBae] with x hxBoundary
    by_cases hxB : x ∈ B.1
    · have hxIB : x ∈ interior B.1 := by
        have hxValue : (interior B.1).indicator (fun _ => (1 : ℝ)) x = 1 := by
          rw [← hxBoundary]
          simp [Set.indicator_of_mem hxB]
        by_contra hxNot
        simp [Set.indicator, hxNot] at hxValue
      have hxIA : x ∉ interior A.1 :=
        fun hx => Set.disjoint_left.mp hAB (interior_subset hx) hxB
      have hfx : fB x = 1 := hBvalues x (hBOB hxB)
      have hxNotA : x ∉ A.1 := fun hx => Set.disjoint_left.mp hAB hx hxB
      simp [r, Set.indicator, hxNotA, hxB, hxIB, hxIA, hfx]
    · by_cases hxUnionSet : x ∈ interior A.1 ∪ interior B.1
      · have hxIA : x ∈ interior A.1 := by
          rcases hxUnionSet with hxIA | hxIB
          · exact hxIA
          · exact (hxB (interior_subset hxIB)).elim
        have hfx : fB x = 0 := hBzero x (hAOA (interior_subset hxIA))
        simp [r, Set.indicator, hxB, hxIA, hfx]
      · by_cases hxA : x ∈ A.1
        · have hfx : fB x = 0 := hBzero x (hAOA hxA)
          have hxIA : x ∉ interior A.1 := fun hx => hxUnionSet (Or.inl hx)
          have hxIB : x ∉ interior B.1 := fun hx => hxUnionSet (Or.inr hx)
          simp [r, Set.indicator, hxA, hxB, hxIA, hxIB, hfx]
        · have hxIA : x ∉ interior A.1 := fun hx => hxUnionSet (Or.inl hx)
          have hxIB : x ∉ interior B.1 := fun hx => hxUnionSet (Or.inr hx)
          simp [r, Set.indicator, hxA, hxB, hxIA, hxIB]
  have hpairA := kineticAdjointMassBounds_stationaryPairing U hUlip γ ε hγ hε hStar.1 r
    hstationary fA hfA
  have hpairB := kineticAdjointMassBounds_stationaryPairing U hUlip γ ε hγ hε hStar.1 r
    hstationary fB hfB
  have hsourceAIntegral :
      ∫ x, r x * fA x ∂GKEK.gibbs U ε = ∫ x in A.1, k * (1 - hStar.1 x) ∂GKEK.gibbs U ε := by
    calc
      ∫ x, r x * fA x ∂GKEK.gibbs U ε =
          ∫ x, A.1.indicator (fun x => k * (1 - hStar.1 x)) x ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards [hsourceA] with x hx
            by_cases hxA : x ∈ A.1 <;> simp [Set.indicator, hxA, hx]
      _ = ∫ x in A.1, k * (1 - hStar.1 x) ∂GKEK.gibbs U ε := integral_indicator hAmeas
  have hsourceBIntegral :
      ∫ x, r x * fB x ∂GKEK.gibbs U ε = -∫ x in B.1, k * hStar.1 x ∂GKEK.gibbs U ε := by
    calc
      ∫ x, r x * fB x ∂GKEK.gibbs U ε =
          ∫ x, B.1.indicator (fun x => -k * hStar.1 x) x ∂GKEK.gibbs U ε := by
            apply integral_congr_ae
            filter_upwards [hsourceB] with x hx
            by_cases hxB : x ∈ B.1 <;> simp [Set.indicator, hxB, hx]
      _ = ∫ x in B.1, -k * hStar.1 x ∂GKEK.gibbs U ε := integral_indicator hBmeas
      _ = -∫ x in B.1, k * hStar.1 x ∂GKEK.gibbs U ε := by
        calc
          ∫ x in B.1, -k * hStar.1 x ∂GKEK.gibbs U ε =
              ∫ x in B.1, -(k * hStar.1 x) ∂GKEK.gibbs U ε := by
                apply integral_congr_ae
                filter_upwards [] with x
                ring
          _ = -∫ x in B.1, k * hStar.1 x ∂GKEK.gibbs U ε :=
            integral_neg (μ := (GKEK.gibbs U ε).restrict B.1) (fun x => k * hStar.1 x)
  have hpairingA :
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar.1 fA =
        (M.2.2.1 A.1).toReal := by
    calc
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar.1 fA =
          ∫ x, r x * fA x ∂GKEK.gibbs U ε := hpairA
      _ = ∫ x in A.1, k * (1 - hStar.1 x) ∂GKEK.gibbs U ε := hsourceAIntegral
      _ = (M.2.2.1 A.1).toReal := hmassA.symm
  have hpairingB :
      -GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar.1 fB =
        (M.2.2.2 B.1).toReal := by
    calc
      -GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar.1 fB =
          -∫ x, r x * fB x ∂GKEK.gibbs U ε := by rw [hpairB]
      _ = ∫ x in B.1, k * hStar.1 x ∂GKEK.gibbs U ε := by rw [hsourceBIntegral]; ring
      _ = (M.2.2.2 B.1).toReal := hmassB.symm
  have hboundA := kineticAdjointMassBounds_pairingAbsoluteBound U hUlip γ ε hγ hε
    hStar.1 hStar.2 fA hfA
  have hboundB := kineticAdjointMassBounds_pairingAbsoluteBound U hUlip γ ε hγ hε
    hStar.1 hStar.2 fB hfB
  exact ⟨hpairingA.symm, hpairingB.symm, hpairingA.symm ▸ hboundA.1,
    hpairingB.symm ▸ hboundB.2⟩

end GKEK.Internal.Capacity

end
