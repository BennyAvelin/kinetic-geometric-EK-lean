/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs

import GeometricKineticEK.Helper.Capacity.CaLemKineticSoftTerminalBoundariesNull
import GeometricKineticEK.Helper.Cauchy.CaEqKineticDivergenceFiniteWeight
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.DensityContinuous
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhasePairingLimits
import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.PhaseOperatorBounds
import TauCeti.MeasureTheory.Measure.Prokhorov

/-! # Simultaneous weak subsequences of the four finite-penalty measures

The measure subsequences step in the proof of Lemma (ca:lem:kinetic-weak-capacity). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Capacity

/-- A mass-bounded sequence carried by a fixed compact set has a weakly convergent subsequence,
whose limit is carried by the same set, and which converges against every continuous test. -/
private theorem kwcms_weakLimitOfCompactCarried {d : ℕ} (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (σ : ℕ → Measure (GKEK.Phase d)) (hσK : ∀ n, σ n Kᶜ = 0) (C : ℝ)
    (hmass : ∀ n, σ n Set.univ ≤ ENNReal.ofReal C) :
    ∃ (ψ : ℕ → ℕ) (μ : Measure (GKEK.Phase d)), StrictMono ψ ∧ IsFiniteMeasure μ ∧ μ Kᶜ = 0 ∧
      ∀ f : GKEK.Phase d → ℝ, Continuous f →
        Tendsto (fun n => ∫ x, f x ∂σ (ψ n)) atTop (𝓝 (∫ x, f x ∂μ)) := by
  classical
  have hTight : IsTightMeasureSet (range σ) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨n, rfl⟩
    simp [hσK n]
  have hmass' : ∀ n, σ n Set.univ ≤ ((C.toNNReal : ℝ≥0) : ℝ≥0∞) := by
    intro n
    simpa [ENNReal.ofReal] using hmass n
  obtain ⟨μ, ψ, hfin, hψ, -, hlim⟩ :=
    TauCeti.finite_measure_subseq_limit σ C.toNNReal hmass' hTight
  have hfinσ : ∀ n, IsFiniteMeasure (σ n) := fun n =>
    ⟨(hmass' n).trans_lt ENNReal.coe_lt_top⟩
  let σf : ℕ → FiniteMeasure (GKEK.Phase d) := fun n => ⟨σ n, hfinσ n⟩
  let μf : FiniteMeasure (GKEK.Phase d) := ⟨μ, hfin⟩
  have hweak : Tendsto (fun n => σf (ψ n)) atTop (𝓝 μf) := by
    rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    simpa [σf, μf] using hlim g
  have hsupport : μ Kᶜ = 0 := by
    have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
    have := FiniteMeasure.apply_le_of_tendsto_of_isOpen (c := 0) hweak hopen
      (Eventually.of_forall fun n => by simp [σf, hσK (ψ n)])
    have h0 : (μ Kᶜ).toNNReal = 0 := by simpa [μf] using this
    rcases (ENNReal.toNNReal_eq_zero_iff _).mp h0 with h | h
    · exact h
    · exact absurd h (measure_ne_top μ _)
  refine ⟨ψ, μ, hψ, hfin, hsupport, ?_⟩
  intro f hf
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  let M' : ℝ := max M 0
  let g : GKEK.Phase d → ℝ := fun x => max (-M') (min M' (f x))
  have hgc : Continuous g := continuous_const.max (continuous_const.min hf)
  have hgb : ∀ x, ‖g x‖ ≤ M' := by
    intro x
    have h0 : 0 ≤ M' := le_max_right _ _
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  let gb : BoundedContinuousFunction (GKEK.Phase d) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hgc M' hgb
  have hfg : ∀ x ∈ K, f x = g x := by
    intro x hx
    have h1 : |f x| ≤ M' := (hM x hx).trans (le_max_left _ _)
    have h2 := abs_le.mp h1
    simp only [g]
    rw [min_eq_right h2.2, max_eq_right h2.1]
  have hnull : ∀ ν : Measure (GKEK.Phase d), ν Kᶜ = 0 → ∫ x, f x ∂ν = ∫ x, g x ∂ν := by
    intro ν hν
    apply integral_congr_ae
    have := (measure_eq_zero_iff_ae_notMem.mp hν)
    filter_upwards [this] with x hx
    exact hfg x (by simpa using hx)
  have hlimg := hlim gb
  have hlimg' : Tendsto (fun n => ∫ x, g x ∂σ (ψ n)) atTop (𝓝 (∫ x, g x ∂μ)) := hlimg
  rw [hnull μ hsupport]
  exact hlimg'.congr (fun n => (hnull _ (hσK _)).symm)


/-! ### Copied helpers

The next two lemmas are copied (with the operator direction generalized) from the private lemmas
`kineticMassBounds_integralTendstoAgainstIntegrable` and `kineticMassBounds_stationaryPairing` of
`GeometricKineticEK/Helper/Capacity/CaEqKineticMassBounds.lean` (same repository, same licence). -/

private theorem kwcms_integralTendstoAgainstIntegrable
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

private theorem kwcms_stationaryPairing
    {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u r : GKEK.Phase d → ℝ)
    (direction : GKEK.KineticOperatorDirection)
    (heq : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u r)
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
      ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
  rcases heq with ⟨_, huLoc, hrLoc, heqTest⟩
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  obtain ⟨vPlus, vMinus, htests, _hPlusUniform, hMinusUniform,
      _hWeightedLimit, hOrdinaryLimit⟩ :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhasePairingLimits
      U γ ε hγ hε Set.univ isOpen_univ hULip direction φ hφ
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
  have hsourceLimit := kwcms_integralTendstoAgainstIntegrable
    K hK r hrK vMinus g
    (fun n => (htests n).2.1.1.continuous) hg hseqSupport hlimitSupport hMinusUniform
  have hordinarySeq : Tendsto
      (fun n => ∫ x, r x * vMinus n x ∂volume) atTop
      (𝓝 (GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ)) := by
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
    GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
        ∫ x, r x * g x ∂volume := hlimits
    _ = ∫ x, r x * φ x ∂GKEK.gibbs U ε := by
      simpa [g, ρ] using hdensityIntegral

/-- Elementary Cauchy–Schwarz-type bound: `|∫ a G| ≤ (t/2) ∫ a² + (1/(2t)) ∫ G²`. -/
private theorem kwcms_pairingBound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a G : α → ℝ) (ha : MemLp a 2 μ) (hG : MemLp G 2 μ) (t : ℝ) (ht : 0 < t) :
    |∫ x, a x * G x ∂μ| ≤ t / 2 * ∫ x, a x ^ 2 ∂μ + 1 / (2 * t) * ∫ x, G x ^ 2 ∂μ := by
  have haInt : Integrable (fun x => a x ^ 2) μ := ha.integrable_sq
  have hGInt : Integrable (fun x => G x ^ 2) μ := hG.integrable_sq
  have hprod : Integrable (fun x => a x * G x) μ := ha.integrable_mul hG
  have hmajor : Integrable (fun x => t / 2 * a x ^ 2 + 1 / (2 * t) * G x ^ 2) μ :=
    (haInt.const_mul _).add (hGInt.const_mul _)
  have hpoint : ∀ x, ‖a x * G x‖ ≤ t / 2 * a x ^ 2 + 1 / (2 * t) * G x ^ 2 := by
    intro x
    rw [Real.norm_eq_abs, abs_mul]
    have h1 : 0 ≤ (t * |a x| - |G x|) ^ 2 := sq_nonneg _
    have h2 : (|a x|) ^ 2 = a x ^ 2 := sq_abs _
    have h3 : (|G x|) ^ 2 = G x ^ 2 := sq_abs _
    have h4 : |a x| * |G x| ≤ t / 2 * |a x| ^ 2 + 1 / (2 * t) * |G x| ^ 2 := by
      have : 2 * t * (|a x| * |G x|) ≤ t * (t * |a x| ^ 2) + |G x| ^ 2 := by nlinarith
      rw [show t / 2 * |a x| ^ 2 + 1 / (2 * t) * |G x| ^ 2 =
        (t * (t * |a x| ^ 2) + |G x| ^ 2) / (2 * t) by field_simp]
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [h2, h3] at h4
    exact h4
  calc
    |∫ x, a x * G x ∂μ| = ‖∫ x, a x * G x ∂μ‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x, ‖a x * G x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (t / 2 * a x ^ 2 + 1 / (2 * t) * G x ^ 2) ∂μ :=
        integral_mono hprod.norm hmajor hpoint
    _ = t / 2 * ∫ x, a x ^ 2 ∂μ + 1 / (2 * t) * ∫ x, G x ^ 2 ∂μ := by
        rw [integral_add (haInt.const_mul _) (hGInt.const_mul _), integral_const_mul,
          integral_const_mul]

/-- If `a n → 0` in `L²(μ)` (as `∫ (a n)² → 0`) and `G ∈ L²(μ)`, then `∫ a n G → 0`. -/
private theorem kwcms_tendsto_pairing_zero {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (a : ℕ → α → ℝ) (G : α → ℝ) (ha : ∀ n, MemLp (a n) 2 μ) (hG : MemLp G 2 μ)
    (hlim : Tendsto (fun n => ∫ x, a n x ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a n x * G x ∂μ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  let M : ℝ := ∫ x, G x ^ 2 ∂μ
  have hM : 0 ≤ M := integral_nonneg fun x => sq_nonneg _
  let t : ℝ := 4 * (M + 1) / δ
  have ht : 0 < t := by positivity
  have hsmall : ∀ᶠ n in atTop, ∫ x, a n x ^ 2 ∂μ < δ / (2 * t) := by
    have hpos : 0 < δ / (2 * t) := by positivity
    exact (Metric.tendsto_nhds.mp hlim) _ hpos |>.mono fun n hn => by
      have hnn : 0 ≤ ∫ x, a n x ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
      simpa [Real.dist_eq, abs_of_nonneg hnn] using hn
  filter_upwards [hsmall] with n hn
  have hb := kwcms_pairingBound μ (a n) G (ha n) hG t ht
  rw [Real.dist_eq, sub_zero]
  have h1 : t / 2 * ∫ x, a n x ^ 2 ∂μ < δ / 4 := by
    calc
      t / 2 * ∫ x, a n x ^ 2 ∂μ < t / 2 * (δ / (2 * t)) :=
        mul_lt_mul_of_pos_left hn (by positivity)
      _ = δ / 4 := by field_simp; ring
  have h2 : 1 / (2 * t) * M < δ / 4 := by
    have : 1 / (2 * t) * M = δ * M / (8 * (M + 1)) := by
      simp only [t]; field_simp; ring
    rw [this, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- The Gibbs-weighted test operator of a phase test lies in `L²(gibbs)`. -/
private theorem kwcms_operatorMemLp {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection) (φ : GKEK.Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) :
    MemLp (fun x => -GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x))
      (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  have hULip : LocallyLipschitzOn
      (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U :=
    hUlip.locallyLipschitzOn.mono (Set.subset_univ _)
  have hOpData :=
    GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
      U γ ε hγ hε Set.univ isOpen_univ hULip direction φ hφ (Set.subset_univ _)
  obtain ⟨hGmeas, -, hGsupp, -, C, hC, hbound⟩ := hOpData
  have hKmeas : MeasurableSet (tsupport φ) := hφ.2.isCompact.measurableSet
  have hvol : ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)),
      ‖-GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)‖ ≤ C := by
    have h1 := (ae_restrict_iff' hKmeas).mp (hbound.mono fun x hx => hx.1)
    filter_upwards [h1] with x hx
    by_cases hxK : x ∈ tsupport φ
    · exact hx hxK
    · have hzero : -GKEK.gibbsAdjointTestOperator direction U γ ε
          (fun z => φ z.2) (0, x) = 0 := by
        by_contra hne
        exact hxK (hGsupp (subset_tsupport _ (Function.mem_support.mpr hne)))
      rw [hzero, norm_zero]; exact hC
  have hGibbs : GKEK.gibbs U ε ≪ volume := by
    rw [GKEK.gibbs]
    exact withDensity_absolutelyContinuous volume _
  exact MemLp.of_bound hGmeas.aestronglyMeasurable C (hGibbs.ae_le hvol)

/-- Strong `L²(gibbs)` convergence passes the Gibbs-weighted pairing against a phase test to the
limit. -/
private theorem kwcms_pairingTendsto {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (direction : GKEK.KineticOperatorDirection) (un : ℕ → GKEK.Phase d → ℝ)
    (h : GKEK.Phase d → ℝ) (hun : ∀ n, MemLp (un n) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hh : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hL2 : Tendsto (fun n => ∫ x, (un n x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε (un n) φ)
      atTop (𝓝 (GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ)) := by
  let G : GKEK.Phase d → ℝ := fun x =>
    -GKEK.gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x)
  have hG : MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    kwcms_operatorMemLp U hUlip γ ε hγ hε direction φ hφ
  have hdiff : ∀ n, MemLp (fun x => un n x - h x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    fun n => (hun n).sub hh
  have hzero := kwcms_tendsto_pairing_zero (GKEK.gibbs U ε) (fun n x => un n x - h x) G hdiff
    hG hL2
  have hpair : ∀ u : GKEK.Phase d → ℝ,
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
        ∫ x, u x * G x ∂GKEK.gibbs U ε := by
    intro u
    simp [GKEK.GibbsWeightedPhaseTestPairing, G]
  have hsub : ∀ n, GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε (un n) φ -
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ =
        ∫ x, (un n x - h x) * G x ∂GKEK.gibbs U ε := by
    intro n
    have h1 : Integrable (fun x => un n x * G x) (GKEK.gibbs U ε) := (hun n).integrable_mul hG
    have h2 : Integrable (fun x => h x * G x) (GKEK.gibbs U ε) := hh.integrable_mul hG
    rw [hpair, hpair, ← integral_sub h1 h2]
    congr 1
    funext x
    ring
  have : Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε (un n) φ -
      GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ) atTop (𝓝 0) :=
    hzero.congr fun n => (hsub n).symm
  simpa using this.add_const (GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε h φ)

/-- Integral against a real-density measure of a nonnegative measurable density. -/
private theorem kwcms_integral_withDensity {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (g : α → ℝ) :
    ∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (f x)) = ∫ x, f x * g x ∂μ := by
  have hm : AEMeasurable (fun x => ENNReal.ofReal (f x)) μ :=
    (ENNReal.measurable_ofReal.comp hf).aemeasurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (hf0 x)]

/-- The finite-rate weak equation gives the signed boundary identity for the Gibbs-weighted
pairing against a phase test, with the explicit density measures. -/
private theorem kwcms_signedIdentity {d : ℕ} (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) [IsFiniteMeasure (GKEK.gibbs U ε)]
    (k : ℝ) (hk : 0 < k) (A B : Set (GKEK.Phase d)) (hAc : IsClosed A) (hBc : IsClosed B)
    (hAB : Disjoint A B)
    (hAn : A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[GKEK.gibbs U ε]
      (interior A).indicator (fun _ => (1 : ℝ)))
    (hBn : B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) =ᵐ[GKEK.gibbs U ε]
      (interior B).indicator (fun _ => (1 : ℝ)))
    (direction : GKEK.KineticOperatorDirection) (u : GKEK.Phase d → ℝ)
    (hucont : Continuous u) (hu : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (heq : GKEK.WeakNegativeGeneratorEquationOn direction Set.univ U γ ε u
      (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x))
    (φ : GKEK.Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) :
    GKEK.GibbsWeightedPhaseTestPairing direction Set.univ U γ ε u φ =
      ∫ x, φ x ∂(GKEK.gibbs U ε).withDensity
          (fun x => ENNReal.ofReal (k * A.indicator (fun _ => (1 : ℝ)) x * (1 - u x))) -
        ∫ x, φ x ∂(GKEK.gibbs U ε).withDensity
          (fun x => ENNReal.ofReal (k * B.indicator (fun _ => (1 : ℝ)) x * u x)) := by
  classical
  let μ := GKEK.gibbs U ε
  have hpair := kwcms_stationaryPairing U hUlip γ ε hγ hε u
    (fun x => k * A.indicator (fun _ => (1 : ℝ)) x -
        k * (interior A ∪ interior B).indicator (fun _ => (1 : ℝ)) x * u x)
    direction heq φ hφ
  have hind0 : ∀ (S : Set (GKEK.Phase d)) x,
      0 ≤ S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x :=
    fun S x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hind1 : ∀ (S : Set (GKEK.Phase d)) x,
      S.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x ≤ 1 :=
    fun S x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
  have hdensA : ∀ x, 0 ≤ k * A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * (1 - u x) :=
    fun x => mul_nonneg (mul_nonneg hk.le (hind0 _ _)) (sub_nonneg.mpr (hu x).2)
  have hdensB : ∀ x, 0 ≤ k * B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * u x :=
    fun x => mul_nonneg (mul_nonneg hk.le (hind0 _ _)) (hu x).1
  have hmA : Measurable fun x => k * A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x *
      (1 - u x) :=
    ((measurable_const.mul (measurable_const.indicator hAc.measurableSet)).mul
      (measurable_const.sub hucont.measurable))
  have hmB : Measurable fun x => k * B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * u x :=
    ((measurable_const.mul (measurable_const.indicator hBc.measurableSet)).mul
      hucont.measurable)
  rw [kwcms_integral_withDensity μ _ hmA hdensA, kwcms_integral_withDensity μ _ hmB hdensB]
  have hφint : Integrable φ μ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2
  have hI : ∀ (f : GKEK.Phase d → ℝ), Measurable f → (∀ x, |f x| ≤ k) →
      Integrable (fun x => f x * φ x) μ := by
    intro f hf hb
    exact hφint.bdd_mul hf.aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)
  have hbA : ∀ x, |k * A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * (1 - u x)| ≤ k := by
    intro x
    rw [abs_of_nonneg (hdensA x), mul_assoc]
    have hux : 0 ≤ u x ∧ u x ≤ 1 := hu x
    have h1 : A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * (1 - u x) ≤ 1 :=
      calc A.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * (1 - u x) ≤ 1 * (1 - u x) :=
            mul_le_mul_of_nonneg_right (hind1 A x) (by linarith)
        _ ≤ 1 := by linarith
    nlinarith
  have hbB : ∀ x, |k * B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * u x| ≤ k := by
    intro x
    rw [abs_of_nonneg (hdensB x), mul_assoc]
    have hux : 0 ≤ u x ∧ u x ≤ 1 := hu x
    have h1 : B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * u x ≤ 1 :=
      calc B.indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x * u x ≤ 1 * u x :=
            mul_le_mul_of_nonneg_right (hind1 B x) hux.1
        _ ≤ 1 := by linarith
    nlinarith
  rw [hpair, ← integral_sub (hI _ hmA hbA) (hI _ hmB hbB)]
  apply integral_congr_ae
  filter_upwards [hAn, hBn] with x hxA hxB
  have hunion : (interior A ∪ interior B).indicator (fun _ : GKEK.Phase d => (1 : ℝ)) x =
      (interior A).indicator (fun _ => (1 : ℝ)) x +
        (interior B).indicator (fun _ => (1 : ℝ)) x := by
    rw [Set.indicator_union_of_disjoint]
    exact (hAB.mono interior_subset interior_subset)
  rw [hunion, ← hxA, ← hxB]
  ring

/-- A density supported in `S` gives a measure carried by `S`. -/
private theorem kwcms_withDensity_compl {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Set α) (hS : MeasurableSet S) (f : α → ℝ≥0∞) (hf : ∀ x, x ∉ S → f x = 0) :
    μ.withDensity f Sᶜ = 0 := by
  rw [withDensity_apply _ hS.compl]
  calc
    ∫⁻ x in Sᶜ, f x ∂μ = ∫⁻ _ in Sᶜ, 0 ∂μ :=
      setLIntegral_congr_fun hS.compl (fun x hx => hf x hx)
    _ = 0 := lintegral_zero

private theorem kwcms_memLp_unit {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    MemLp f (2 : ℝ≥0∞) μ :=
  MemLp.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]; exact (hb x).2)


/-- The measure subsequences step in the proof of Lemma (ca:lem:kinetic-weak-capacity) (for the
statement): along any penalty sequence `k n → ∞` with uniformly bounded masses there is one common
subsequence along which the four actual finite-penalty soft measures converge weakly to finite
nonnegative limits carried by the fixed compact terminals `A`, `B`, the limits are the same against
continuous tests, and the limits satisfy both signed Gibbs equations against compactly supported
smooth tests. -/
theorem kineticWeakCapacityMeasureSubsequences {d : ℕ} (hd : 1 ≤ d) (U : GKEK.Pos d → ℝ) (hUlip :
    LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q) (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c *
    ‖q‖ ^ 2 - C ≤ U q) (ε γ : ℝ) (hε : 0 < ε) (hγ : 0 < γ) (A B : {D : Set (GKEK.Phase d) //
    IsBoundedLipschitzDomainClosure D}) (hAB : Disjoint A.1 B.1) (k : ℕ → {r : ℝ // 0 < r}) (hkinf
    : Tendsto (fun n => (k n).1) atTop atTop) (hₙ hStarₙ : ℕ → {f : C(GKEK.Phase d,ℝ) // ∀ x, 0 ≤
    f x ∧ f x ≤ 1}) (h hStar : GKEK.Phase d → ℝ) (hmem : MemLp h (2 : ℝ≥0∞) (GKEK.gibbs U ε) ∧
    MemLp hStar (2 : ℝ≥0∞) (GKEK.gibbs U ε)) (hL2 : Tendsto (fun n => ∫ x, ((hₙ n).1 x - h x) ^ 2
    ∂GKEK.gibbs U ε) atTop (𝓝 0) ∧ Tendsto (fun n => ∫ x, ((hStarₙ n).1 x - hStar x) ^ 2
    ∂GKEK.gibbs U ε) atTop (𝓝 0)) (hstationary : ∀ n, GKEK.WeakNegativeGeneratorEquationOn
    .forward Set.univ U γ ε (hₙ n).1 (fun x => (k n).1 * A.1.indicator (fun _ => (1 : ℝ)) x - (k
    n).1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hₙ n).1 x) ∧
    GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε (hStarₙ n).1 (fun x => (k n).1 *
    A.1.indicator (fun _ => (1 : ℝ)) x - (k n).1 * (interior A.1 ∪ interior B.1).indicator (fun _
    => (1 : ℝ)) x * (hStarₙ n).1 x)) (μAₙ μBₙ ηAₙ ηBₙ : ℕ → Measure (GKEK.Phase d)) (hdensity : ∀
    n, μAₙ n = (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k n) (hₙ n) (hStarₙ
    n)).1 ∧ μBₙ n = (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k n) (hₙ n)
    (hStarₙ n)).2.1 ∧ ηAₙ n = (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k n)
    (hₙ n) (hStarₙ n)).2.2.1 ∧ ηBₙ n = (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B
    hAB (k n) (hₙ n) (hStarₙ n)).2.2.2) (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, (μAₙ n) Set.univ ≤
    ENNReal.ofReal C ∧ (μBₙ n) Set.univ ≤ ENNReal.ofReal C ∧ (ηAₙ n) Set.univ ≤ ENNReal.ofReal C ∧
    (ηBₙ n) Set.univ ≤ ENNReal.ofReal C) : ∃ κ : ℕ → ℕ, StrictMono κ ∧ ∃ μA μB ηA ηB : Measure
    (GKEK.Phase d), IsFiniteMeasure μA ∧ IsFiniteMeasure μB ∧ IsFiniteMeasure ηA ∧ IsFiniteMeasure
    ηB ∧ μA A.1ᶜ = 0 ∧ μB B.1ᶜ = 0 ∧ ηA A.1ᶜ = 0 ∧ ηB B.1ᶜ = 0 ∧ (∀ φ, GKEK.IsPhaseTest φ →
    Tendsto (fun n => ∫ x, φ x ∂μAₙ (κ n)) atTop (𝓝 (∫ x, φ x ∂μA)) ∧ Tendsto (fun n => ∫ x, φ x
    ∂μBₙ (κ n)) atTop (𝓝 (∫ x, φ x ∂μB)) ∧ Tendsto (fun n => ∫ x, φ x ∂ηAₙ (κ n)) atTop (𝓝 (∫ x, φ
    x ∂ηA)) ∧ Tendsto (fun n => ∫ x, φ x ∂ηBₙ (κ n)) atTop (𝓝 (∫ x, φ x ∂ηB))) ∧ (∀ (f :
    GKEK.Phase d → ℝ), Continuous f → Tendsto (fun n => ∫ x, f x ∂(kineticSoftMeasures hd U hUlip
    hU0 hUconf γ hγ ε hε A B hAB (k (κ n)) (hₙ (κ n)) (hStarₙ (κ n))).1) atTop (𝓝 (∫ x, f x
    ∂μA)))∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun n => ∫ x, f x
    ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k (κ n)) (hₙ (κ n)) (hStarₙ (κ
    n))).2.1) atTop (𝓝 (∫ x, f x ∂μB)))∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f → Tendsto (fun n
    => ∫ x, f x ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k (κ n)) (hₙ (κ n))
    (hStarₙ (κ n))).2.2.1) atTop (𝓝 (∫ x, f x ∂ηA)))∧ (∀ (f : GKEK.Phase d → ℝ), Continuous f →
    Tendsto (fun n => ∫ x, f x ∂(kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k (κ
    n)) (hₙ (κ n)) (hStarₙ (κ n))).2.2.2) atTop (𝓝 (∫ x, f x ∂ηB))) ∧ (∀ φ, GKEK.IsPhaseTest φ →
    GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ = ∫ x, φ x ∂μA - ∫ x, φ x ∂μB)
    ∧ ∀ φ, GKEK.IsPhaseTest φ → GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ
    = ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB := by
  classical
  have _hkinfUnused := hkinf
  obtain ⟨C, hC0, hCb⟩ := hbound
  have hUconf' := hUconf
  obtain ⟨c, hc, Cc, hCc, hconf⟩ := hUconf'
  have hfinG : IsFiniteMeasure (GKEK.gibbs U ε) := by
    have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := ⟨c, Cc, hc, hCc, hconf⟩
    have hMass := (GKEK.Internal.Cauchy.kineticDivergenceFiniteWeight
      hd U ε hε hUlip hU0 hConf).1
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hMass
  have hcompact : ∀ D : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D},
      IsCompact D.1 := by
    intro D
    obtain ⟨Ω, hΩ, hD⟩ := D.2
    rw [hD]
    exact hΩ.1.isCompact_closure
  have hAc := hcompact A
  have hBc := hcompact B
  obtain ⟨-, -, -, -, -, -, hAn, hBn⟩ :=
    kineticSoftTerminalBoundariesNull hd U hUlip hU0 hUconf γ ε hγ hε A.1 B.1 A.2 B.2
  -- the explicit density form of the four measures
  have hmuA : ∀ n, μAₙ n = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      ((k n).1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hₙ n).1 x))) := by
    intro n; rw [(hdensity n).1]; rfl
  have hmuB : ∀ n, μBₙ n = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      ((k n).1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hₙ n).1 x)) := by
    intro n; rw [(hdensity n).2.1]; rfl
  have hetaA : ∀ n, ηAₙ n = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      ((k n).1 * A.1.indicator (fun _ => (1 : ℝ)) x * (1 - (hStarₙ n).1 x))) := by
    intro n; rw [(hdensity n).2.2.1]; rfl
  have hetaB : ∀ n, ηBₙ n = (GKEK.gibbs U ε).withDensity (fun x => ENNReal.ofReal
      ((k n).1 * B.1.indicator (fun _ => (1 : ℝ)) x * (hStarₙ n).1 x)) := by
    intro n; rw [(hdensity n).2.2.2]; rfl
  have hzeroOff : ∀ (S : Set (GKEK.Phase d)) (a : ℝ) (v : ℝ) x, x ∉ S →
      ENNReal.ofReal (a * S.indicator (fun _ => (1 : ℝ)) x * v) = 0 := by
    intro S a v x hx
    simp [Set.indicator_of_notMem hx]
  have hsuppA : ∀ n, μAₙ n A.1ᶜ = 0 := fun n => by
    rw [hmuA n]; exact kwcms_withDensity_compl _ _ hAc.isClosed.measurableSet _
      (fun x hx => hzeroOff A.1 _ _ x hx)
  have hsuppB : ∀ n, μBₙ n B.1ᶜ = 0 := fun n => by
    rw [hmuB n]; exact kwcms_withDensity_compl _ _ hBc.isClosed.measurableSet _
      (fun x hx => hzeroOff B.1 _ _ x hx)
  have hsuppηA : ∀ n, ηAₙ n A.1ᶜ = 0 := fun n => by
    rw [hetaA n]; exact kwcms_withDensity_compl _ _ hAc.isClosed.measurableSet _
      (fun x hx => hzeroOff A.1 _ _ x hx)
  have hsuppηB : ∀ n, ηBₙ n B.1ᶜ = 0 := fun n => by
    rw [hetaB n]; exact kwcms_withDensity_compl _ _ hBc.isClosed.measurableSet _
      (fun x hx => hzeroOff B.1 _ _ x hx)
  -- four nested extractions
  obtain ⟨ψ₁, μA, hψ₁, hμAfin, hμAsupp, hμAlim⟩ :=
    kwcms_weakLimitOfCompactCarried A.1 hAc μAₙ hsuppA C (fun n => (hCb n).1)
  obtain ⟨ψ₂, μB, hψ₂, hμBfin, hμBsupp, hμBlim⟩ :=
    kwcms_weakLimitOfCompactCarried B.1 hBc (fun n => μBₙ (ψ₁ n)) (fun n => hsuppB _) C
      (fun n => (hCb _).2.1)
  obtain ⟨ψ₃, ηA, hψ₃, hηAfin, hηAsupp, hηAlim⟩ :=
    kwcms_weakLimitOfCompactCarried A.1 hAc (fun n => ηAₙ (ψ₁ (ψ₂ n))) (fun n => hsuppηA _) C
      (fun n => (hCb _).2.2.1)
  obtain ⟨ψ₄, ηB, hψ₄, hηBfin, hηBsupp, hηBlim⟩ :=
    kwcms_weakLimitOfCompactCarried B.1 hBc (fun n => ηBₙ (ψ₁ (ψ₂ (ψ₃ n)))) (fun n => hsuppηB _) C
      (fun n => (hCb _).2.2.2)
  let κ : ℕ → ℕ := fun n => ψ₁ (ψ₂ (ψ₃ (ψ₄ n)))
  have hκ : StrictMono κ := hψ₁.comp (hψ₂.comp (hψ₃.comp hψ₄))
  have hκtop : Tendsto κ atTop atTop := hκ.tendsto_atTop
  have hlimA : ∀ f : GKEK.Phase d → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂μAₙ (κ n)) atTop (𝓝 (∫ x, f x ∂μA)) := fun f hf =>
    (hμAlim f hf).comp (hψ₂.comp (hψ₃.comp hψ₄)).tendsto_atTop
  have hlimB : ∀ f : GKEK.Phase d → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂μBₙ (κ n)) atTop (𝓝 (∫ x, f x ∂μB)) := fun f hf =>
    (hμBlim f hf).comp (hψ₃.comp hψ₄).tendsto_atTop
  have hlimηA : ∀ f : GKEK.Phase d → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂ηAₙ (κ n)) atTop (𝓝 (∫ x, f x ∂ηA)) := fun f hf =>
    (hηAlim f hf).comp hψ₄.tendsto_atTop
  have hlimηB : ∀ f : GKEK.Phase d → ℝ, Continuous f →
      Tendsto (fun n => ∫ x, f x ∂ηBₙ (κ n)) atTop (𝓝 (∫ x, f x ∂ηB)) := hηBlim
  -- signed equations
  have hMemN : ∀ n, MemLp (hₙ n).1 (2 : ℝ≥0∞) (GKEK.gibbs U ε) := fun n =>
    kwcms_memLp_unit _ _ (hₙ n).1.continuous.measurable (hₙ n).2
  have hMemStarN : ∀ n, MemLp (hStarₙ n).1 (2 : ℝ≥0∞) (GKEK.gibbs U ε) := fun n =>
    kwcms_memLp_unit _ _ (hStarₙ n).1.continuous.measurable (hStarₙ n).2
  have hforward : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ =
        ∫ x, φ x ∂μA - ∫ x, φ x ∂μB := by
    intro φ hφ
    have hper : ∀ n, GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (hₙ (κ n)).1 φ = ∫ x, φ x ∂μAₙ (κ n) - ∫ x, φ x ∂μBₙ (κ n) := by
      intro n
      rw [hmuA (κ n), hmuB (κ n)]
      exact kwcms_signedIdentity U hUlip γ ε hγ hε (k (κ n)).1 (k (κ n)).2 A.1 B.1
        hAc.isClosed hBc.isClosed hAB hAn hBn .forward (hₙ (κ n)).1
        (hₙ (κ n)).1.continuous (hₙ (κ n)).2 (hstationary (κ n)).1 φ hφ
    have hL : Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε
        (hₙ (κ n)).1 φ) atTop
        (𝓝 (GKEK.GibbsWeightedPhaseTestPairing .forward Set.univ U γ ε h φ)) :=
      kwcms_pairingTendsto U hUlip γ ε hγ hε .forward (fun n => (hₙ (κ n)).1) h
        (fun n => hMemN _) hmem.1 (hL2.1.comp hκtop) φ hφ
    have hR := (hlimA φ hφ.1.continuous).sub (hlimB φ hφ.1.continuous)
    exact tendsto_nhds_unique (hL.congr hper) hR
  have hadjoint : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ =
        ∫ x, φ x ∂ηA - ∫ x, φ x ∂ηB := by
    intro φ hφ
    have hper : ∀ n, GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
        (hStarₙ (κ n)).1 φ = ∫ x, φ x ∂ηAₙ (κ n) - ∫ x, φ x ∂ηBₙ (κ n) := by
      intro n
      rw [hetaA (κ n), hetaB (κ n)]
      exact kwcms_signedIdentity U hUlip γ ε hγ hε (k (κ n)).1 (k (κ n)).2 A.1 B.1
        hAc.isClosed hBc.isClosed hAB hAn hBn .adjoint (hStarₙ (κ n)).1
        (hStarₙ (κ n)).1.continuous (hStarₙ (κ n)).2 (hstationary (κ n)).2 φ hφ
    have hL : Tendsto (fun n => GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε
        (hStarₙ (κ n)).1 φ) atTop
        (𝓝 (GKEK.GibbsWeightedPhaseTestPairing .adjoint Set.univ U γ ε hStar φ)) :=
      kwcms_pairingTendsto U hUlip γ ε hγ hε .adjoint (fun n => (hStarₙ (κ n)).1) hStar
        (fun n => hMemStarN _) hmem.2 (hL2.2.comp hκtop) φ hφ
    have hR := (hlimηA φ hφ.1.continuous).sub (hlimηB φ hφ.1.continuous)
    exact tendsto_nhds_unique (hL.congr hper) hR
  have hsoftA : ∀ n, (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k (κ n))
      (hₙ (κ n)) (hStarₙ (κ n))).1 = μAₙ (κ n) := fun n => ((hdensity (κ n)).1).symm
  have hsoftB : ∀ n, (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k (κ n))
      (hₙ (κ n)) (hStarₙ (κ n))).2.1 = μBₙ (κ n) := fun n => ((hdensity (κ n)).2.1).symm
  have hsoftηA : ∀ n, (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k (κ n))
      (hₙ (κ n)) (hStarₙ (κ n))).2.2.1 = ηAₙ (κ n) := fun n => ((hdensity (κ n)).2.2.1).symm
  have hsoftηB : ∀ n, (kineticSoftMeasures hd U hUlip hU0 hUconf γ hγ ε hε A B hAB (k (κ n))
      (hₙ (κ n)) (hStarₙ (κ n))).2.2.2 = ηBₙ (κ n) := fun n => ((hdensity (κ n)).2.2.2).symm
  refine ⟨κ, hκ, μA, μB, ηA, ηB, hμAfin, hμBfin, hηAfin, hηBfin, hμAsupp, hμBsupp, hηAsupp,
    hηBsupp, ?_, ?_, ?_, ?_, ?_, hforward, hadjoint⟩
  · intro φ hφ
    have hc := hφ.1.continuous
    exact ⟨hlimA φ hc, hlimB φ hc, hlimηA φ hc, hlimηB φ hc⟩
  · intro f hf
    simp only [hsoftA]
    exact hlimA f hf
  · intro f hf
    simp only [hsoftB]
    exact hlimB f hf
  · intro f hf
    simp only [hsoftηA]
    exact hlimηA f hf
  · intro f hf
    simp only [hsoftηB]
    exact hlimηB f hf

end GKEK.Internal.Capacity

end
