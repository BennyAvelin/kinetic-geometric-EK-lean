/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsConvergence
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.SmoothPotentialSequence
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseConjugation
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseDensity
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compactly supported phase pairing limits for weighted tests
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem weightedTestsEquivalencePhaseIntegralDensity {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (D K : Set (Phase d))
    (hε : 0 < ε) (hU : ContinuousOn U (Phase.q '' D))
    (hK : IsCompact K) (hKD : K ⊆ D) (f : Phase d → ℝ) :
    (∫ x in K, f x ∂gibbs U ε) =
      ∫ x in K, gibbsDensity U ε x * f x ∂volume := by
  let ρ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (gibbsDensity U ε x)
  have hρ := weightedTestsEquivalencePhaseDensityOnCompact U ε hε D hU K hK hKD
  have hρae : AEMeasurable ρ (volume.restrict K) := by
    simpa [ρ] using hρ.1
  rw [gibbs]
  change (∫ x in K, f x ∂volume.withDensity ρ) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hρae
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)
    f hK.measurableSet]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  have hpos : 0 < gibbsDensity U ε x := by
    simp [gibbsDensity, Real.exp_pos]
  change (ENNReal.ofReal (gibbsDensity U ε x)).toReal * f x = _
  rw [ENNReal.toReal_ofReal (le_of_lt hpos)]

private theorem weightedTestsEquivalenceUniformMulOn {ι α : Type*}
    [Preorder ι] [PseudoMetricSpace α] (K : Set α) (f : α → ℝ) (g : ι → α → ℝ)
    (g₀ : α → ℝ) (hK : IsCompact K) (hf : Continuous f)
    (hg : TendstoUniformlyOn g g₀ atTop K) :
    TendstoUniformlyOn (fun n x => f x * g n x) (fun x => f x * g₀ x) atTop K := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let C := |B| + 1
  have hC : 0 < C := by positivity
  apply Metric.tendstoUniformlyOn_iff.2
  intro δ hδ
  have hclose := (Metric.tendstoUniformlyOn_iff.1 hg) (δ / C) (div_pos hδ hC)
  filter_upwards [hclose] with n hn
  intro x hx
  have hgn : ‖g₀ x - g n x‖ < δ / C := by
    simpa [dist_eq_norm] using hn x hx
  have hfBound : ‖f x‖ ≤ C := by
    calc
      _ ≤ B := hB x hx
      _ ≤ |B| := le_abs_self B
      _ ≤ C := by dsimp [C]; linarith
  rw [dist_eq_norm]
  calc
    ‖f x * g₀ x - f x * g n x‖ = ‖f x‖ * ‖g₀ x - g n x‖ := by
      rw [← mul_sub, norm_mul]
    _ ≤ C * ‖g₀ x - g n x‖ := mul_le_mul_of_nonneg_right hfBound (norm_nonneg _)
    _ < C * (δ / C) := (mul_lt_mul_of_pos_left hgn hC)
    _ = δ := by field_simp

private theorem weightedTestsEquivalencePhaseExponentialUniformOn {d : ℕ}
    (U : Pos d → ℝ) (W : ℕ → Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (K : Set (Phase d)) (hK : IsCompact K)
    (hW : TendstoUniformlyOn W U atTop (Phase.q '' K))
    (hU : ContinuousOn U (Phase.q '' K)) (s : GibbsTestSign) :
    TendstoUniformlyOn
      (fun n x => Real.exp (s.exponent * ham (W n) x / ε))
      (fun x => Real.exp (s.exponent * ham U x / ε)) atTop K := by
  classical
  let A : Phase d → ℝ := fun x => s.exponent * ham U x / ε
  let Aseq : ℕ → Phase d → ℝ := fun n x => s.exponent * ham (W n) x / ε
  have hq : Continuous (Phase.q : Phase d → Pos d) := WithLp.continuous_fst 2 _ _
  have hp : Continuous (Phase.p : Phase d → Pos d) := WithLp.continuous_snd 2 _ _
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_norm.comp hp).pow 2).div_const 2
  have hAcont : ContinuousOn A K := by
    dsimp [A]
    exact ((hU.comp hq.continuousOn (by
      intro x hx
      exact ⟨x, hx, rfl⟩)).add hkin.continuousOn).const_smul s.exponent |>.div_const ε
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hAcont
  let B : ℝ := |B₀| + 1
  have hB : 0 < B := by positivity
  have hAUniform : TendstoUniformlyOn Aseq A atTop K := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro δ hδ
    have hevent := (Metric.tendstoUniformlyOn_iff.1 hW) (δ * ε) (mul_pos hδ hε)
    filter_upwards [hevent] with n hn
    intro x hx
    have hqx : x.q ∈ Phase.q '' K := ⟨x, hx, rfl⟩
    have hdiff := hn x.q hqx
    have hnorm : ‖A x - Aseq n x‖ = dist (U x.q) (W n x.q) / ε := by
      calc
        ‖A x - Aseq n x‖ = |A x - Aseq n x| := Real.norm_eq_abs _
        _ = |(U x.q - W n x.q) / ε| := by
          cases s with
          | positiveExponent =>
              simp only [Aseq, A, GibbsTestSign.exponent, ham]
              congr 1; ring_nf
          | negativeExponent =>
              simp only [Aseq, A, GibbsTestSign.exponent, ham]
              rw [show
                (-1 * (U x.q + ‖x.p‖ ^ 2 / 2) / ε) -
                    (-1 * (W n x.q + ‖x.p‖ ^ 2 / 2) / ε) =
                  -((U x.q - W n x.q) / ε) by ring]
              rw [abs_neg]
        _ = dist (U x.q) (W n x.q) / ε := by
          rw [abs_div, abs_of_pos hε, dist_eq_norm, Real.norm_eq_abs]
    rw [dist_eq_norm, hnorm]
    exact (div_lt_iff₀ hε).2 (by simpa [mul_comm] using hdiff)
  have hAevent : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K, ‖Aseq n x‖ ≤ B := by
    have hclose := (Metric.tendstoUniformlyOn_iff.1 hAUniform) 1 (by norm_num)
    filter_upwards [hclose] with n hn
    intro x hx
    have hnorm : ‖A x - Aseq n x‖ < 1 := by
      simpa [dist_eq_norm] using hn x hx
    have hAx : ‖A x‖ ≤ |B₀| := le_trans (hB₀ x hx) (le_abs_self _)
    calc
      ‖Aseq n x‖ ≤ ‖A x - Aseq n x‖ + ‖A x‖ := by
        calc
          ‖Aseq n x‖ = ‖A x + (Aseq n x - A x)‖ := by congr 1; abel
          _ ≤ ‖A x‖ + ‖Aseq n x - A x‖ := norm_add_le _ _
          _ = ‖A x - Aseq n x‖ + ‖A x‖ := by rw [norm_sub_rev, add_comm]
      _ ≤ 1 + |B₀| := add_le_add hnorm.le hAx
      _ ≤ B := by dsimp [B]; linarith
  have hAbound : ∀ x ∈ K, ‖A x‖ ≤ B := by
    intro x hx
    exact le_trans (hB₀ x hx) (by dsimp [B]; linarith [le_abs_self B₀])
  have hball : IsCompact (Metric.closedBall (0 : ℝ) B) := isCompact_closedBall 0 B
  have hexpUC : UniformContinuousOn Real.exp (Metric.closedBall (0 : ℝ) B) :=
    hball.uniformContinuousOn_of_continuous Real.continuous_exp.continuousOn
  have hAevent' : ∀ᶠ n : ℕ in atTop, ∀ x ∈ K,
      Aseq n x ∈ Metric.closedBall (0 : ℝ) B := by
    filter_upwards [hAevent] with n hn
    intro x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hn x hx
  have hAbound' : ∀ x ∈ K, A x ∈ Metric.closedBall (0 : ℝ) B := by
    intro x hx
    simpa [Metric.mem_closedBall, dist_eq_norm] using hAbound x hx
  have hExpUniform := UniformContinuousOn.comp_tendstoUniformlyOn_eventually
    hAevent' hAbound' hexpUC hAUniform
  simpa [A, Aseq, Function.comp_def] using hExpUniform

private theorem weightedTestsEquivalencePhaseTestContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (s : GibbsTestSign) (φ : Phase d → ℝ)
    (hφ : IsPhaseTest φ) (hU : ContDiff ℝ ∞ U) :
    IsPhaseTest (GibbsWeightedPhaseTest U ε s φ) := by
  have hq : ContDiff ℝ ∞ (Phase.q : Phase d → Pos d) := WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (Phase.p : Phase d → Pos d) := WithLp.contDiff_ofLp.snd
  have hkin : ContDiff ℝ ∞ (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    (hp.norm_sq ℝ).div_const 2
  have hham : ContDiff ℝ ∞ (fun x : Phase d => ham U x) := by
    change ContDiff ℝ ∞ (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hU.comp hq).add hkin
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ ∞ (fun x => φ x * Real.exp (s.exponent * ham U x / ε))
    exact hφ.1.mul (Real.contDiff_exp.comp ((hham.const_smul s.exponent).div_const ε))
  · exact (weightedTestsCompactSupport U ε hε s
      φ ⟨hφ.1.of_le (by norm_num), hφ.2⟩).1

private def weightedTestsEquivalencePhaseErrorSign : KineticOperatorDirection → ℝ
  | .forward => -1
  | .adjoint => 1

private theorem weightedTestsEquivalencePairingRestrict {α : Type*}
    [TopologicalSpace α] [MeasurableSpace α] {D K : Set α}
    (μ : Measure α) (u F : α → ℝ) (hDm : MeasurableSet D) (hKD : K ⊆ D)
    (hF : tsupport F ⊆ K) :
    (∫ x in D, u x * F x ∂μ) = ∫ x in K, u x * F x ∂μ := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hDm hKD
  intro x hx
  have hFx : F x = 0 := by
    by_contra hne
    exact hx.2 (hF (subset_tsupport F (Function.mem_support.mpr hne)))
  simp [hFx]

private theorem weightedTestsEquivalenceEventuallyBoundOnCompact
    {ι α : Type*} [Preorder ι] [PseudoMetricSpace α]
    (K : Set α) (F : ι → α → ℝ) (f : α → ℝ) (hK : IsCompact K)
    (hf : ContinuousOn f K) (hF : TendstoUniformlyOn F f atTop K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ι in atTop, ∀ x ∈ K, ‖F n x‖ ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hf
  let B := |B₀| + 1
  have hB : 0 < B := by positivity
  have hclose := (Metric.tendstoUniformlyOn_iff.1 hF) 1 (by norm_num)
  refine ⟨B, hB, ?_⟩
  filter_upwards [hclose] with n hn
  intro x hx
  have hdiff : ‖f x - F n x‖ < 1 := by simpa [dist_eq_norm] using hn x hx
  calc
    ‖F n x‖ ≤ ‖f x - F n x‖ + ‖f x‖ := by
      calc
        ‖F n x‖ = ‖f x + (F n x - f x)‖ := by congr 1; abel
        _ ≤ ‖f x‖ + ‖F n x - f x‖ := norm_add_le _ _
        _ = ‖f x - F n x‖ + ‖f x‖ := by rw [norm_sub_rev, add_comm]
    _ ≤ 1 + |B₀| := add_le_add hdiff.le (le_trans (hB₀ x hx) (le_abs_self _))
    _ = B := by dsimp [B]; ring

/-- A step in the proof of item (item:weighted-tests-equivalence): one pair of nonnegative smooth
phase tests, supported in the original test support, approximates both reciprocal-density tests and
has the corresponding operator-pairing limits. -/
theorem weightedTestsEquivalencePhasePairingLimits {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' D) U)
    (direction : KineticOperatorDirection) (φ : Phase d → ℝ)
    (hφ : IsPhaseTest φ) (hφD : tsupport φ ⊆ D)
    (u : Phase d → ℝ) (hu : LocallyIntegrableOn u D volume) :
    ∃ (vPlus vMinus : ℕ → Phase d → ℝ),
      (∀ j, IsPhaseTest (vPlus j) ∧ IsPhaseTest (vMinus j) ∧
        tsupport (vPlus j) ⊆ tsupport φ ∧ tsupport (vMinus j) ⊆ tsupport φ ∧
        ∀ x, 0 ≤ φ x → 0 ≤ vPlus j x ∧ 0 ≤ vMinus j x) ∧
      TendstoUniformly vPlus (fun x => φ x / gibbsDensity U ε x) atTop ∧
      TendstoUniformly vMinus (fun x => φ x * gibbsDensity U ε x) atTop ∧
      Tendsto (fun j => GibbsWeightedPhaseTestPairing direction D U γ ε u (vPlus j)) atTop
        (𝓝 (OrdinaryPhaseTestPairing direction D U γ ε u φ)) ∧
      Tendsto (fun j => OrdinaryPhaseTestPairing direction D U γ ε u (vMinus j)) atTop
        (𝓝 (GibbsWeightedPhaseTestPairing direction D U γ ε u φ)) := by
  classical
  let K : Set (Phase d) := tsupport φ
  let ρ : Phase d → ℝ := gibbsDensity U ε
  have hK : IsCompact K := hφ.2
  have hKD : K ⊆ D := by simpa [K] using hφD
  have hKq : Phase.q '' K ⊆ Phase.q '' D := by
    rintro q ⟨x, hx, rfl⟩
    exact ⟨x, hKD hx, rfl⟩
  have hUcont : ContinuousOn U (Phase.q '' K) := hLip.continuousOn.mono hKq
  obtain ⟨W, C, hC, hWsmooth, hWuniform, hWgradBound, hWgrad⟩ :=
    weightedTestsEquivalenceSmoothPotentialSequence U D hD hLip K hK hKD
  let vPlus : ℕ → Phase d → ℝ := fun j =>
    GibbsWeightedPhaseTest (W j) ε .positiveExponent φ
  let vMinus : ℕ → Phase d → ℝ := fun j =>
    GibbsWeightedPhaseTest (W j) ε .negativeExponent φ
  have hvPlusFormula : vPlus = fun j x => φ x * Real.exp (ham (W j) x / ε) := by
    funext j x
    simp [vPlus, GibbsWeightedPhaseTest, GibbsTestSign.exponent]
  have hvMinusFormula : vMinus = fun j x => φ x * Real.exp (-ham (W j) x / ε) := by
    funext j x
    simp [vMinus, GibbsWeightedPhaseTest, GibbsTestSign.exponent]
  have hφC2 : IsPhaseC2Test φ := ⟨hφ.1.of_le (by norm_num), hφ.2⟩
  have htestPlus (j : ℕ) : IsPhaseTest (vPlus j) := by
    exact weightedTestsEquivalencePhaseTestContinuous (W j) ε hε .positiveExponent
      φ hφ (hWsmooth j)
  have htestMinus (j : ℕ) : IsPhaseTest (vMinus j) := by
    exact weightedTestsEquivalencePhaseTestContinuous (W j) ε hε .negativeExponent
      φ hφ (hWsmooth j)
  have hsupportPlus (j : ℕ) : tsupport (vPlus j) ⊆ K := by
    simpa [K, vPlus] using
      (weightedTestsCompactSupport (W j) ε hε .positiveExponent φ hφC2).2
  have hsupportMinus (j : ℕ) : tsupport (vMinus j) ⊆ K := by
    simpa [K, vMinus] using
      (weightedTestsCompactSupport (W j) ε hε .negativeExponent φ hφC2).2
  have hExpPlus := weightedTestsEquivalencePhaseExponentialUniformOn
    U W ε hε K hK hWuniform hUcont .positiveExponent
  have hExpMinus := weightedTestsEquivalencePhaseExponentialUniformOn
    U W ε hε K hK hWuniform hUcont .negativeExponent
  have hExpPlus' : TendstoUniformlyOn
      (fun j x => Real.exp (ham (W j) x / ε))
      (fun x => Real.exp (ham U x / ε)) atTop K := by
    simpa [GibbsTestSign.exponent] using hExpPlus
  have hExpMinus' : TendstoUniformlyOn
      (fun j x => Real.exp (-ham (W j) x / ε))
      (fun x => Real.exp (-ham U x / ε)) atTop K := by
    simpa [GibbsTestSign.exponent] using hExpMinus
  have hφexpPlus : (fun x : Phase d => φ x * Real.exp (ham U x / ε)) =
      (fun x => φ x / ρ x) := by
    funext x
    simp [ρ, gibbsDensity, div_eq_mul_inv, Real.exp_neg]
  have hφexpMinus : (fun x : Phase d => φ x * Real.exp (-ham U x / ε)) =
      (fun x => φ x * ρ x) := by
    funext x
    rfl
  have htestPlusOn := weightedTestsEquivalenceUniformMulOn K φ
    (fun j x => Real.exp (ham (W j) x / ε))
    (fun x => Real.exp (ham U x / ε)) hK hφ.1.continuous hExpPlus'
  have htestMinusOn := weightedTestsEquivalenceUniformMulOn K φ
    (fun j x => Real.exp (-ham (W j) x / ε))
    (fun x => Real.exp (-ham U x / ε)) hK hφ.1.continuous hExpMinus'
  have htestPlusOn' : TendstoUniformlyOn vPlus (fun x => φ x / ρ x) atTop K := by
    rw [hvPlusFormula]
    exact htestPlusOn.congr_right (fun x _ => congrFun hφexpPlus x)
  have htestMinusOn' : TendstoUniformlyOn vMinus (fun x => φ x * ρ x) atTop K := by
    rw [hvMinusFormula]
    exact htestMinusOn.congr_right (fun x _ => congrFun hφexpMinus x)
  have htestPlusUniform : TendstoUniformly vPlus (fun x => φ x / ρ x) atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro δ hδ
    have hclose := (Metric.tendstoUniformlyOn_iff.1 htestPlusOn') δ hδ
    filter_upwards [hclose] with j hj
    intro x
    by_cases hx : x ∈ K
    · exact hj x hx
    · have hφzero : φ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
      have hpluszero : vPlus j x = 0 := by simp [vPlus, GibbsWeightedPhaseTest, hφzero]
      simpa [hpluszero, hφzero] using hδ
  have htestMinusUniform : TendstoUniformly vMinus (fun x => φ x * ρ x) atTop := by
    apply Metric.tendstoUniformly_iff.2
    intro δ hδ
    have hclose := (Metric.tendstoUniformlyOn_iff.1 htestMinusOn') δ hδ
    filter_upwards [hclose] with j hj
    intro x
    by_cases hx : x ∈ K
    · exact hj x hx
    · have hφzero : φ x = 0 := by
        by_contra hne
        exact hx (subset_tsupport φ (Function.mem_support.mpr hne))
      have hminuszero : vMinus j x = 0 := by simp [vMinus, GibbsWeightedPhaseTest, hφzero]
      simpa [hminuszero, hφzero] using hδ
  have hTests : ∀ j, IsPhaseTest (vPlus j) ∧ IsPhaseTest (vMinus j) ∧
      tsupport (vPlus j) ⊆ tsupport φ ∧ tsupport (vMinus j) ⊆ tsupport φ ∧
      ∀ x, 0 ≤ φ x → 0 ≤ vPlus j x ∧ 0 ≤ vMinus j x := by
    intro j
    refine ⟨htestPlus j, htestMinus j, ?_, ?_, ?_⟩
    · simpa [K] using hsupportPlus j
    · simpa [K] using hsupportMinus j
    · intro x hx
      constructor <;> simp [vPlus, vMinus, GibbsWeightedPhaseTest,
        mul_nonneg hx (le_of_lt (Real.exp_pos _))]
  let G0 : Phase d → ℝ := fun x =>
    -gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0,x)
  let O0 : Phase d → ℝ := fun x => -phaseLebesgueAdjointFor direction U γ ε φ x
  let GWPlus : ℕ → Phase d → ℝ := fun j x =>
    -gibbsAdjointTestOperator direction U γ ε (fun z => vPlus j z.2) (0,x)
  let OLMinus : ℕ → Phase d → ℝ := fun j x =>
    -phaseLebesgueAdjointFor direction U γ ε (vMinus j) x
  let ρData := weightedTestsEquivalenceDensityContinuousOn U ε hε D hLip.continuousOn
  have hρcont : ContinuousOn ρ K := ρData.1.mono hKD
  have hρpos (x : Phase d) : 0 < ρ x := by
    simpa [ρ] using ρData.2 x
  have hBaseData := weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε D hD
    hLip direction φ hφ hφD
  have hBaseData' : Measurable G0 ∧ Measurable O0 ∧ tsupport G0 ⊆ K ∧
      tsupport O0 ⊆ K ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ᵐ x ∂(volume.restrict K), ‖G0 x‖ ≤ C₀ ∧ ‖O0 x‖ ≤ C₀ := by
    simpa [G0, O0, K] using hBaseData
  obtain ⟨hG0meas, hO0meas, hG0support, hO0support, ⟨C₀, hC₀, hBaseBound⟩⟩ :=
    hBaseData'
  have hDataPlus (j : ℕ) :=
    weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε D hD hLip direction
      (vPlus j) (htestPlus j) ((hsupportPlus j).trans hKD)
  have hDataMinus (j : ℕ) :=
    weightedTestsEquivalencePhaseOperatorData U γ ε hγ hε D hD hLip direction
      (vMinus j) (htestMinus j) ((hsupportMinus j).trans hKD)
  have hGWPlusData (j : ℕ) : Measurable (GWPlus j) ∧ tsupport (GWPlus j) ⊆ K := by
    have h := hDataPlus j
    simpa [GWPlus, K] using And.intro h.1 (h.2.2.1.trans (hsupportPlus j))
  have hOLMinusData (j : ℕ) : Measurable (OLMinus j) ∧ tsupport (OLMinus j) ⊆ K := by
    have h := hDataMinus j
    simpa [OLMinus, K] using And.intro h.2.1 (h.2.2.2.1.trans (hsupportMinus j))
  have hPairPlusRestrict (j : ℕ) :
      GibbsWeightedPhaseTestPairing direction D U γ ε u (vPlus j) =
        ∫ x in K, u x * GWPlus j x ∂gibbs U ε := by
    unfold GibbsWeightedPhaseTestPairing
    exact weightedTestsEquivalencePairingRestrict (gibbs U ε) u (GWPlus j)
      hD.measurableSet hKD (hGWPlusData j).2
  have hPairMinusRestrict (j : ℕ) :
      OrdinaryPhaseTestPairing direction D U γ ε u (vMinus j) =
        ∫ x in K, u x * OLMinus j x ∂volume := by
    unfold OrdinaryPhaseTestPairing
    exact weightedTestsEquivalencePairingRestrict volume u (OLMinus j)
      hD.measurableSet hKD (hOLMinusData j).2
  have hPairPlusDensity (j : ℕ) :
      GibbsWeightedPhaseTestPairing direction D U γ ε u (vPlus j) =
        ∫ x in K, ρ x * (u x * GWPlus j x) ∂volume := by
    calc
      _ = ∫ x in K, u x * GWPlus j x ∂gibbs U ε := hPairPlusRestrict j
      _ = ∫ x in K, ρ x * (u x * GWPlus j x) ∂volume := by
        simpa [ρ] using weightedTestsEquivalencePhaseIntegralDensity U ε D K hε
          hLip.continuousOn hK hKD (fun x => u x * GWPlus j x)
  have hPairMinusVolume (j : ℕ) :
      OrdinaryPhaseTestPairing direction D U γ ε u (vMinus j) =
        ∫ x in K, u x * OLMinus j x ∂volume := hPairMinusRestrict j
  have hOrdinaryBaseRestrict :
      OrdinaryPhaseTestPairing direction D U γ ε u φ =
        ∫ x in K, u x * O0 x ∂volume := by
    unfold OrdinaryPhaseTestPairing
    exact weightedTestsEquivalencePairingRestrict volume u O0
      hD.measurableSet hKD hO0support
  have hGibbsBaseDensity :
      GibbsWeightedPhaseTestPairing direction D U γ ε u φ =
        ∫ x in K, ρ x * (u x * G0 x) ∂volume := by
    calc
      _ = ∫ x in K, u x * G0 x ∂gibbs U ε := by
        unfold GibbsWeightedPhaseTestPairing
        exact weightedTestsEquivalencePairingRestrict (gibbs U ε) u G0
          hD.measurableSet hKD hG0support
      _ = ∫ x in K, ρ x * (u x * G0 x) ∂volume := by
        simpa [ρ] using weightedTestsEquivalencePhaseIntegralDensity U ε D K hε
          hLip.continuousOn hK hKD (fun x => u x * G0 x)
  let E : ℕ → Phase d → ℝ := fun j x =>
    weightedTestsEquivalencePhaseErrorSign direction * (φ x / ε) *
        inner ℝ x.p (gradient (W j) x.q - gradient U x.q)
  let RPlus : ℕ → Phase d → ℝ := fun j x =>
    ρ x * Real.exp (ham (W j) x / ε)
  let RMinus : ℕ → Phase d → ℝ := fun j x =>
    Real.exp (-ham (W j) x / ε)
  let FPlus : ℕ → Phase d → ℝ := fun j x => ρ x * (u x * GWPlus j x)
  let FMinus : ℕ → Phase d → ℝ := fun j x => u x * OLMinus j x
  have hConjPlus (j : ℕ) (x : Phase d) (hUx : DifferentiableAt ℝ U x.q) :
      ρ x * (-GWPlus j x) = RPlus j x *
        (phaseLebesgueAdjointFor direction U γ ε φ x + E j x) := by
    cases direction with
    | forward =>
        have hc := weightedTestsEquivalencePhaseConjugation U (W j) γ ε hγ hε
          (hWsmooth j) .forward φ hφ x hUx
        simpa [GWPlus, vPlus, E, RPlus, ρ, GibbsWeightedPhaseTest,
          GibbsTestSign.exponent, weightedTestsEquivalencePhaseErrorSign] using hc.1
    | adjoint =>
        have hc := weightedTestsEquivalencePhaseConjugation U (W j) γ ε hγ hε
          (hWsmooth j) .adjoint φ hφ x hUx
        simpa [GWPlus, vPlus, E, RPlus, ρ, GibbsWeightedPhaseTest,
          GibbsTestSign.exponent, weightedTestsEquivalencePhaseErrorSign] using hc.1
  have hConjMinus (j : ℕ) (x : Phase d) (hUx : DifferentiableAt ℝ U x.q) :
      phaseLebesgueAdjointFor direction U γ ε (vMinus j) x =
        RMinus j x * (gibbsAdjointTestOperator direction U γ ε
          (fun z => φ z.2) (0,x) - E j x) := by
    cases direction with
    | forward =>
        have hc := weightedTestsEquivalencePhaseConjugation U (W j) γ ε hγ hε
          (hWsmooth j) .forward φ hφ x hUx
        simpa [vMinus, E, RMinus, GibbsWeightedPhaseTest,
          GibbsTestSign.exponent, weightedTestsEquivalencePhaseErrorSign] using hc.2
    | adjoint =>
        have hc := weightedTestsEquivalencePhaseConjugation U (W j) γ ε hγ hε
          (hWsmooth j) .adjoint φ hφ x hUx
        simpa [vMinus, E, RMinus, GibbsWeightedPhaseTest,
          GibbsTestSign.exponent, weightedTestsEquivalencePhaseErrorSign] using hc.2
  have hRPlusEq (j : ℕ) (x : Phase d) (hUx : DifferentiableAt ℝ U x.q) :
      ρ x * GWPlus j x = RPlus j x * (O0 x - E j x) := by
    calc
      ρ x * GWPlus j x = -(ρ x * (-GWPlus j x)) := by ring
      _ = -(RPlus j x * (phaseLebesgueAdjointFor direction U γ ε φ x + E j x)) :=
        congrArg Neg.neg (hConjPlus j x hUx)
      _ = RPlus j x * (O0 x - E j x) := by dsimp [O0]; ring
  have hRMinusEq (j : ℕ) (x : Phase d) (hUx : DifferentiableAt ℝ U x.q) :
      OLMinus j x = RMinus j x * (G0 x + E j x) := by
    calc
      OLMinus j x = -phaseLebesgueAdjointFor direction U γ ε (vMinus j) x := rfl
      _ = -(RMinus j x *
          (gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0,x) - E j x)) :=
        congrArg Neg.neg (hConjMinus j x hUx)
      _ = RMinus j x * (G0 x + E j x) := by dsimp [G0]; ring
  let μ : Measure (Phase d) := volume.restrict K
  have huK : Integrable u μ := hu.integrableOn_compact_subset hKD hK
  have hρsub : Continuous fun x : K => ρ x := by
    apply continuousOn_univ.mp
    exact hρcont.comp continuous_subtype_val.continuousOn
      (by intro x hx; exact x.property)
  have hρae : AEMeasurable ρ μ :=
    aemeasurable_restrict_of_measurable_subtype hK.measurableSet hρsub.measurable
  have hUgradBound : ∀ᵐ x ∂μ, ‖gradient U x.q‖ ≤ C := by
    filter_upwards [hWgrad, ae_restrict_mem hK.measurableSet] with x hx hxK
    have hnorm : Tendsto (fun j => ‖gradient (W j) x.q‖) atTop
        (𝓝 ‖gradient U x.q‖) := continuous_norm.continuousAt.tendsto.comp hx.2
    exact le_of_tendsto hnorm (Filter.Eventually.of_forall fun j => hWgradBound j x hxK)
  obtain ⟨Bρ₀, hBρ₀⟩ := hK.exists_bound_of_continuousOn hρcont
  let Bρ := |Bρ₀| + 1
  have hBρ : 0 < Bρ := by positivity
  have hρBound (x : Phase d) (hx : x ∈ K) : ‖ρ x‖ ≤ Bρ := by
    calc
      ‖ρ x‖ ≤ Bρ₀ := hBρ₀ x hx
      _ ≤ |Bρ₀| := le_abs_self _
      _ ≤ Bρ := by dsimp [Bρ]; linarith
  obtain ⟨Bφ₀, hBφ₀⟩ := hK.exists_bound_of_continuousOn hφ.1.continuous.continuousOn
  let Bφ := |Bφ₀| + 1
  have hBφ : 0 < Bφ := by positivity
  have hφBound (x : Phase d) (hx : x ∈ K) : ‖φ x‖ ≤ Bφ := by
    calc
      ‖φ x‖ ≤ Bφ₀ := hBφ₀ x hx
      _ ≤ |Bφ₀| := le_abs_self _
      _ ≤ Bφ := by dsimp [Bφ]; linarith
  have hpcont : Continuous (Phase.p : Phase d → Pos d) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  obtain ⟨Bp₀, hBp₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_norm.comp hpcont).continuousOn
  let Bp := |Bp₀| + 1
  have hBp : 0 < Bp := by positivity
  have hpBound (x : Phase d) (hx : x ∈ K) : ‖x.p‖ ≤ Bp := by
    calc
      ‖x.p‖ ≤ Bp₀ := by simpa using hBp₀ x hx
      _ ≤ |Bp₀| := le_abs_self _
      _ ≤ Bp := by dsimp [Bp]; linarith
  let BE := (Bφ / ε) * Bp * (2 * C)
  have hBE : 0 ≤ BE := by dsimp [BE]; positivity
  have hErrorBound : ∀ᵐ x ∂μ, ∀ j, ‖E j x‖ ≤ BE := by
    filter_upwards [hUgradBound, ae_restrict_mem hK.measurableSet] with x hgradU hxK
    intro j
    have hgradDiff : ‖gradient (W j) x.q - gradient U x.q‖ ≤ 2 * C := by
      calc
        ‖gradient (W j) x.q - gradient U x.q‖ ≤
            ‖gradient (W j) x.q‖ + ‖gradient U x.q‖ := norm_sub_le _ _
        _ ≤ C + C := add_le_add (hWgradBound j x hxK) hgradU
        _ = 2 * C := by ring
    have hφabs : |φ x| ≤ Bφ := by
      simpa [Real.norm_eq_abs] using hφBound x hxK
    have hφquot : |φ x / ε| ≤ Bφ / ε := by
      rw [abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right hφabs (le_of_lt hε)
    have hinner := abs_real_inner_le_norm x.p
      (gradient (W j) x.q - gradient U x.q)
    have hdir : |weightedTestsEquivalencePhaseErrorSign direction| = 1 := by
      cases direction <;> norm_num [weightedTestsEquivalencePhaseErrorSign]
    change |weightedTestsEquivalencePhaseErrorSign direction * (φ x / ε) *
      inner ℝ x.p (gradient (W j) x.q - gradient U x.q)| ≤ BE
    rw [abs_mul, abs_mul, hdir]
    calc
      1 * |φ x / ε| * |inner ℝ x.p
          (gradient (W j) x.q - gradient U x.q)| ≤
          1 * (Bφ / ε) * (‖x.p‖ *
            ‖gradient (W j) x.q - gradient U x.q‖) := by
        gcongr
      _ ≤ 1 * (Bφ / ε) * (Bp * (2 * C)) := by
        apply mul_le_mul_of_nonneg_left
          (mul_le_mul (hpBound x hxK) hgradDiff (norm_nonneg _) (le_of_lt hBp))
        positivity
      _ = BE := by dsimp [BE]; ring
  have hqcont : Continuous (Phase.q : Phase d → Pos d) :=
    WithLp.continuous_fst 2 (Pos d) (Pos d)
  have hkinCont : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_norm.comp hpcont).pow 2).div_const 2
  have hUphaseCont : ContinuousOn (fun x : Phase d => U x.q) K :=
    hUcont.comp hqcont.continuousOn (by intro x hx; exact ⟨x, hx, rfl⟩)
  have hhamCont : ContinuousOn (fun x : Phase d => ham U x) K := by
    change ContinuousOn (fun x => U x.q + ‖x.p‖ ^ 2 / 2) K
    exact hUphaseCont.add hkinCont.continuousOn
  have hExpUPlusCont : ContinuousOn (fun x : Phase d => Real.exp (ham U x / ε)) K :=
    Real.continuous_exp.comp_continuousOn (hhamCont.div_const ε)
  have hExpUMinusCont : ContinuousOn
      (fun x : Phase d => Real.exp (-ham U x / ε)) K :=
    Real.continuous_exp.comp_continuousOn (hhamCont.neg.div_const ε)
  obtain ⟨BExpPlus, hBExpPlus, hExpPlusBound⟩ :=
    weightedTestsEquivalenceEventuallyBoundOnCompact K
      (fun j x => Real.exp (ham (W j) x / ε))
      (fun x => Real.exp (ham U x / ε)) hK hExpUPlusCont hExpPlus'
  obtain ⟨BExpMinus, hBExpMinus, hExpMinusBound⟩ :=
    weightedTestsEquivalenceEventuallyBoundOnCompact K
      (fun j x => Real.exp (-ham (W j) x / ε))
      (fun x => Real.exp (-ham U x / ε)) hK hExpUMinusCont hExpMinus'
  let MPlus := Bρ * BExpPlus * (C₀ + BE)
  let MMinus := BExpMinus * (C₀ + BE)
  have hMPlus : 0 ≤ MPlus := by dsimp [MPlus]; positivity
  have hMMinus : 0 ≤ MMinus := by dsimp [MMinus]; positivity
  have hFPlusMeas (j : ℕ) : AEStronglyMeasurable (FPlus j) μ := by
    dsimp [FPlus]
    exact hρae.aestronglyMeasurable.mul
      (huK.aestronglyMeasurable.mul (hGWPlusData j).1.aestronglyMeasurable)
  have hFMinusMeas (j : ℕ) : AEStronglyMeasurable (FMinus j) μ := by
    dsimp [FMinus]
    exact huK.aestronglyMeasurable.mul (hOLMinusData j).1.aestronglyMeasurable
  have hFPlusBound : ∀ᶠ j : ℕ in atTop,
      ∀ᵐ x ∂μ, ‖FPlus j x‖ ≤ MPlus * ‖u x‖ := by
    filter_upwards [hExpPlusBound] with j hExpBound
    filter_upwards [hBaseBound, hErrorBound, hWgrad, ae_restrict_mem hK.measurableSet]
      with x hbase herr hgrad hxK
    obtain ⟨hUx, _⟩ := hgrad
    have hRbound : ‖RPlus j x‖ ≤ Bρ * BExpPlus := by
      change |ρ x * Real.exp (ham (W j) x / ε)| ≤ Bρ * BExpPlus
      rw [abs_mul]
      exact mul_le_mul (by simpa using hρBound x hxK)
        (by simpa using hExpBound x hxK)
        (abs_nonneg _) (le_of_lt hBρ)
    have hObound : ‖O0 x - E j x‖ ≤ C₀ + BE := by
      calc
        ‖O0 x - E j x‖ ≤ ‖O0 x‖ + ‖E j x‖ := norm_sub_le _ _
        _ ≤ C₀ + BE := add_le_add hbase.2 (herr j)
    have hcoeff : ‖ρ x * GWPlus j x‖ ≤ MPlus := by
      rw [hRPlusEq j x hUx, norm_mul]
      calc
        ‖RPlus j x‖ * ‖O0 x - E j x‖ ≤ (Bρ * BExpPlus) * (C₀ + BE) :=
          mul_le_mul hRbound hObound (norm_nonneg _) (by positivity)
        _ = MPlus := by dsimp [MPlus]
    calc
      ‖FPlus j x‖ = ‖u x‖ * ‖ρ x * GWPlus j x‖ := by
        change |ρ x * (u x * GWPlus j x)| = |u x| * |ρ x * GWPlus j x|
        simp only [abs_mul]
        ring
      _ ≤ MPlus * ‖u x‖ := by
        calc
          ‖u x‖ * ‖ρ x * GWPlus j x‖ ≤ ‖u x‖ * MPlus :=
            mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
          _ = MPlus * ‖u x‖ := by ring
  have hFMinusBound : ∀ᶠ j : ℕ in atTop,
      ∀ᵐ x ∂μ, ‖FMinus j x‖ ≤ MMinus * ‖u x‖ := by
    filter_upwards [hExpMinusBound] with j hExpBound
    filter_upwards [hBaseBound, hErrorBound, hWgrad, ae_restrict_mem hK.measurableSet]
      with x hbase herr hgrad hxK
    obtain ⟨hUx, _⟩ := hgrad
    have hRbound : ‖RMinus j x‖ ≤ BExpMinus := by
      dsimp [RMinus]
      exact hExpBound x hxK
    have hGbound : ‖G0 x + E j x‖ ≤ C₀ + BE := by
      calc
        ‖G0 x + E j x‖ ≤ ‖G0 x‖ + ‖E j x‖ := norm_add_le _ _
        _ ≤ C₀ + BE := add_le_add hbase.1 (herr j)
    have hcoeff : ‖OLMinus j x‖ ≤ MMinus := by
      rw [hRMinusEq j x hUx, norm_mul]
      calc
        ‖RMinus j x‖ * ‖G0 x + E j x‖ ≤ BExpMinus * (C₀ + BE) :=
          mul_le_mul hRbound hGbound (norm_nonneg _) (by positivity)
        _ = MMinus := by dsimp [MMinus]
    calc
      ‖FMinus j x‖ = ‖u x‖ * ‖OLMinus j x‖ := by
        change |u x * OLMinus j x| = |u x| * |OLMinus j x|
        rw [abs_mul]
      _ ≤ MMinus * ‖u x‖ := by
        calc
          ‖u x‖ * ‖OLMinus j x‖ ≤ ‖u x‖ * MMinus :=
            mul_le_mul_of_nonneg_left hcoeff (norm_nonneg _)
          _ = MMinus * ‖u x‖ := by ring
  have hBoundPlusInt : Integrable (fun x : Phase d => MPlus * ‖u x‖) μ := by
    simpa [mul_comm] using huK.norm.const_mul MPlus
  have hBoundMinusInt : Integrable (fun x : Phase d => MMinus * ‖u x‖) μ := by
    simpa [mul_comm] using huK.norm.const_mul MMinus
  have hEzero : ∀ᵐ x ∂μ, Tendsto (fun j => E j x) atTop (𝓝 0) := by
    filter_upwards [hWgrad] with x hx
    have hgradDiff : Tendsto (fun j => gradient (W j) x.q - gradient U x.q)
        atTop (𝓝 0) := by
      simpa using hx.2.sub (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => gradient U x.q) atTop (𝓝 (gradient U x.q)))
    have hinner : Tendsto (fun j => inner ℝ x.p
        (gradient (W j) x.q - gradient U x.q)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => x.p) atTop (𝓝 x.p)).inner hgradDiff
    simpa [E, mul_assoc] using
      (tendsto_const_nhds.mul (tendsto_const_nhds.mul hinner))
  have hρexp (x : Phase d) : ρ x * Real.exp (ham U x / ε) = 1 := by
    simp only [ρ, gibbsDensity, ← Real.exp_add]
    rw [show -ham U x / ε + ham U x / ε = 0 by ring, Real.exp_zero]
  have hRPlusTendsto (x : Phase d) (hx : x ∈ K) :
      Tendsto (fun j => RPlus j x) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => ρ x) atTop (𝓝 (ρ x)) := tendsto_const_nhds
    simpa [RPlus, hρexp x] using hconst.mul (hExpPlus'.tendsto_at hx)
  have hRMinusTendsto (x : Phase d) (hx : x ∈ K) :
      Tendsto (fun j => RMinus j x) atTop (𝓝 (ρ x)) := by
    simpa [RMinus, ρ, gibbsDensity] using hExpMinus'.tendsto_at hx
  have hFPlusPoint : ∀ᵐ x ∂μ,
      Tendsto (fun j => FPlus j x) atTop (𝓝 (u x * O0 x)) := by
    filter_upwards [hWgrad, hEzero, ae_restrict_mem hK.measurableSet]
      with x hx hEtend hxK
    rcases hx with ⟨hUx, _⟩
    have hcorr : Tendsto (fun j => ρ x * GWPlus j x) atTop (𝓝 (O0 x)) := by
      have hOminusE : Tendsto (fun j => O0 x - E j x) atTop (𝓝 (O0 x)) := by
        simpa using (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => O0 x) atTop (𝓝 (O0 x))).sub hEtend
      have hprod : Tendsto (fun j => RPlus j x * (O0 x - E j x)) atTop
          (𝓝 (O0 x)) := by
        simpa using (hRPlusTendsto x hxK).mul hOminusE
      have heq : (fun j => ρ x * GWPlus j x) =
          fun j => RPlus j x * (O0 x - E j x) := by
        funext j
        exact hRPlusEq j x hUx
      rw [heq]
      exact hprod
    have huConst : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) := tendsto_const_nhds
    have hF := huConst.mul hcorr
    simpa [FPlus, mul_assoc, mul_left_comm, mul_comm] using hF
  have hFMinusPoint : ∀ᵐ x ∂μ,
      Tendsto (fun j => FMinus j x) atTop (𝓝 (u x * (ρ x * G0 x))) := by
    filter_upwards [hWgrad, hEzero, ae_restrict_mem hK.measurableSet]
      with x hx hEtend hxK
    rcases hx with ⟨hUx, _⟩
    have hcorr : Tendsto (fun j => OLMinus j x) atTop (𝓝 (ρ x * G0 x)) := by
      have hGplusE : Tendsto (fun j => G0 x + E j x) atTop (𝓝 (G0 x)) := by
        simpa using (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => G0 x) atTop (𝓝 (G0 x))).add hEtend
      have hprod : Tendsto (fun j => RMinus j x * (G0 x + E j x)) atTop
          (𝓝 (ρ x * G0 x)) := by
        simpa using (hRMinusTendsto x hxK).mul hGplusE
      have heq : (fun j => OLMinus j x) =
          fun j => RMinus j x * (G0 x + E j x) := by
        funext j
        exact hRMinusEq j x hUx
      rw [heq]
      exact hprod
    have huConst : Tendsto (fun _ : ℕ => u x) atTop (𝓝 (u x)) := tendsto_const_nhds
    have hF := huConst.mul hcorr
    simpa [FMinus] using hF
  have hFPlusIntTendsto : Tendsto (fun j => ∫ x, FPlus j x ∂μ) atTop
      (𝓝 (∫ x, u x * O0 x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (bound := fun x => MPlus * ‖u x‖) (F := FPlus)
      (f := fun x => u x * O0 x)
      (Filter.Eventually.of_forall hFPlusMeas) hFPlusBound hBoundPlusInt hFPlusPoint
  have hFMinusIntTendsto : Tendsto (fun j => ∫ x, FMinus j x ∂μ) atTop
      (𝓝 (∫ x, u x * (ρ x * G0 x) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (bound := fun x => MMinus * ‖u x‖) (F := FMinus)
      (f := fun x => u x * (ρ x * G0 x))
      (Filter.Eventually.of_forall hFMinusMeas) hFMinusBound hBoundMinusInt hFMinusPoint
  have hFPlusSetTendsto : Tendsto (fun j => ∫ x in K, FPlus j x ∂volume) atTop
      (𝓝 (∫ x in K, u x * O0 x ∂volume)) := by
    simpa [μ] using hFPlusIntTendsto
  have hFMinusSetTendsto : Tendsto (fun j => ∫ x in K, FMinus j x ∂volume) atTop
      (𝓝 (∫ x in K, u x * (ρ x * G0 x) ∂volume)) := by
    simpa [μ] using hFMinusIntTendsto
  have hPairPlusEq : (fun j => GibbsWeightedPhaseTestPairing direction D U γ ε u (vPlus j)) =
      fun j => ∫ x in K, FPlus j x ∂volume := by
    funext j
    rw [hPairPlusDensity j]
  have hPairMinusEq : (fun j => OrdinaryPhaseTestPairing direction D U γ ε u (vMinus j)) =
      fun j => ∫ x in K, FMinus j x ∂volume := by
    funext j
    rw [hPairMinusVolume j]
  have hMinusLimitEq : ∫ x in K, u x * (ρ x * G0 x) ∂volume =
      GibbsWeightedPhaseTestPairing direction D U γ ε u φ := by
    calc
      _ = ∫ x in K, ρ x * (u x * G0 x) ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        ring
      _ = GibbsWeightedPhaseTestPairing direction D U γ ε u φ := hGibbsBaseDensity.symm
  refine ⟨vPlus, vMinus, hTests, ?_, ?_, ?_⟩
  · simpa [ρ] using htestPlusUniform
  · simpa [ρ] using htestMinusUniform
  · constructor
    · -- positive weighted tests converge to the ordinary pairing
      simpa only [hOrdinaryBaseRestrict] using
        (Filter.Tendsto.congr'
          (Filter.Eventually.of_forall fun j => (congrFun hPairPlusEq j).symm)
          hFPlusSetTendsto)
    · -- negative weighted tests converge to the Gibbs pairing
      simpa only [hMinusLimitEq] using
        (Filter.Tendsto.congr'
          (Filter.Eventually.of_forall fun j => (congrFun hPairMinusEq j).symm)
          hFMinusSetTendsto)

/-! The fixed-support witnesses and their uniform limits are prepared before the pairing limits. -/

/-!
The operator convergence uses the same compact support for the two signs. The density identity is
only needed on that compact set, where the potential is continuous.
-/


end GKEK.Internal.Cauchy

end

