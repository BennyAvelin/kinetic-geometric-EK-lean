/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SmoothConvexTest
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ParabolicOperatorBounds
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence.ProductDensity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Limits of smooth convex comparison tests
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem comparisonConvexLimitsLipschitzOnInterval
    (B : ℝ) (f : ℝ → ℝ)
    (hf : ∀ x, DifferentiableAt ℝ f x) (hdf : Continuous (deriv f)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |x| ≤ B → ∀ y, |y| ≤ B →
      |f x - f y| ≤ L * |x - y| := by
  let J : Set ℝ := Icc (-B) B
  have hJ : IsCompact J := isCompact_Icc
  obtain ⟨C₀, hC₀⟩ := hJ.exists_bound_of_continuousOn hdf.continuousOn
  let L : ℝ := |C₀| + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  intro x hx y hy
  have hxJ : x ∈ J := by
    simp only [J, mem_Icc]
    have := abs_le.mp hx
    constructor <;> linarith
  have hyJ : y ∈ J := by
    simp only [J, mem_Icc]
    have := abs_le.mp hy
    constructor <;> linarith
  have hbound (z : ℝ) (hz : z ∈ J) : ‖deriv f z‖ ≤ L := by
    calc
      ‖deriv f z‖ ≤ C₀ := hC₀ z hz
      _ ≤ |C₀| := le_abs_self C₀
      _ ≤ L := by dsimp [L]; linarith
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := J) (f := f) (x := y) (y := x) (fun z _ => hf z) hbound
    (convex_Icc (-B) B) hyJ hxJ
  simpa [Real.norm_eq_abs, abs_sub_comm] using hmean

private theorem comparisonConvexLimitsLp2ToLp1
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : ℕ → α → ℝ) (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (hconv : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) 1 μ) atTop (𝓝 0) := by
  have hupper : Tendsto
      (fun n => eLpNorm (f n) 2 μ * μ Set.univ ^ (1 / (2 : ℝ≥0∞)).toReal)
      atTop (𝓝 0) := by
    let c : ℝ≥0∞ := μ Set.univ ^ (1 / (2 : ℝ≥0∞)).toReal
    have hc : c ≠ (∞ : ℝ≥0∞) := by
      dsimp [c]
      have hμtop : μ Set.univ ≠ (∞ : ℝ≥0∞) :=
        (IsFiniteMeasure.measure_univ_lt_top (μ := μ)).ne
      exact ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hμtop)
    have hcont := (ENNReal.continuous_mul_const hc).continuousAt.tendsto.comp hconv
    simpa [c, Function.comp_def, mul_comm] using hcont
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun _ => bot_le)
  filter_upwards [] with n
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (f := f n) (μ := μ)
    (by norm_num) (hf n)
  convert h using 1; norm_num

private theorem comparisonConvexLimitsL2PairingTendsto
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f g : ℕ → α → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ)
    (hfc : Tendsto (fun n => eLpNorm (f n) 2 μ) atTop (𝓝 0))
    (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (C : ℝ) (hC : 0 ≤ C)
    (hgb : ∀ n, ∀ᵐ x ∂μ, ‖g n x‖ ≤ C) :
    (∀ n, Integrable (fun x => f n x * g n x) μ) ∧
      Tendsto (fun n => ∫ x, f n x * g n x ∂μ) atTop (𝓝 0) := by
  have hf1 : ∀ n, MemLp (f n) 1 μ := fun n =>
    (hf n).mono_exponent (by norm_num)
  have hf1c : ∀ n, AEStronglyMeasurable (f n) μ := fun n => (hf n).aestronglyMeasurable
  have hfc1 := comparisonConvexLimitsLp2ToLp1 μ f hf1c hfc
  let Cnn : NNReal := ⟨C, hC⟩
  have hCconv : Tendsto (fun n => (Cnn : ℝ≥0∞) * eLpNorm (f n) 1 μ)
      atTop (𝓝 0) := by
    have hCnnTop : (Cnn : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.coe_ne_top
    have hcont := (ENNReal.continuous_const_mul hCnnTop).continuousAt.tendsto.comp hfc1
    simpa [Function.comp_def] using hcont
  have hbound (n : ℕ) :
      eLpNorm (fun x => f n x * g n x) 1 μ ≤ Cnn • eLpNorm (f n) 1 μ := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      ((hf1 n).aestronglyMeasurable.mul (hg n)) ?_ 1
    filter_upwards [hgb n] with x hx
    change ‖f n x * g n x‖₊ ≤ ⟨C, hC⟩ * ‖f n x‖₊
    have hx' : ‖g n x‖₊ ≤ Cnn := by exact_mod_cast hx
    calc
      ‖f n x * g n x‖₊ = ‖f n x‖₊ * ‖g n x‖₊ := by simp
      _ ≤ ‖f n x‖₊ * Cnn := by
        exact mul_le_mul_of_nonneg_left hx' (by positivity)
      _ = Cnn * ‖f n x‖₊ := by ring
  have hupper : Tendsto
      (fun n => Cnn • eLpNorm (f n) 1 μ) atTop (𝓝 0) := by
    simpa [ENNReal.smul_def] using hCconv
  have hprodconv : Tendsto
      (fun n => eLpNorm (fun x => f n x * g n x) 1 μ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hbound)
  have hInt : ∀ n, Integrable (fun x => f n x * g n x) μ := by
    intro n
    exact ((hf1 n).integrable (by norm_num)).mul_bdd
      (hg n) (hgb n)
  have hreal : Tendsto
      (fun n => (eLpNorm (fun x => f n x * g n x) 1 μ).toReal) atTop (𝓝 0) :=
    (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hprodconv
  refine ⟨hInt, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  filter_upwards [hreal.eventually (Iio_mem_nhds hδ)] with n hn
  rw [Real.dist_eq]
  calc
    |∫ x, f n x * g n x ∂μ - 0| = ‖∫ x, f n x * g n x ∂μ‖ := by
      rw [sub_zero, Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f n x * g n x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (eLpNorm (fun x => f n x * g n x) 1 μ).toReal := by
      rw [← lpNorm_one_eq_integral_norm (hInt n).aestronglyMeasurable,
        ← toReal_eLpNorm]
    _ < δ := hn

private theorem comparisonConvexLimitsGibbsMeasureControl
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (K : Set (ℝ × Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ≥0∞, C ≠ (∞ : ℝ≥0∞) ∧
      (volume.prod (gibbs U ε)).restrict K ≤
        C • ((volume.prod volume).restrict K) := by
  let μ : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let ν : Measure (ℝ × Phase d) := volume.prod volume
  let ρ : ℝ × Phase d → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (gibbsDensity U ε z.2)
  let Kp : Set (Phase d) := Prod.snd '' K
  let H : Set (ℝ × Phase d) := Set.univ ×ˢ Kp
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKp : IsCompact Kp := hK.image continuous_snd
  have hKH : K ⊆ H := by
    intro z hz
    exact ⟨Set.mem_univ _, ⟨z, hz, rfl⟩⟩
  have hU : ContinuousOn U (Phase.q '' (Set.univ : Set (Phase d))) := by
    exact hLip.continuous.continuousOn.mono (Set.subset_univ _)
  have hDensity := weightedTestsEquivalenceProductDensityOnCompactBase
    U ε hε Set.univ hU Kp hKp (Set.subset_univ _) volume
  have hDensityH : μ.restrict H = (ν.restrict H).withDensity ρ := by
    simpa [μ, ν, H, Kp, ρ] using hDensity.2
  have hρcont : Continuous (fun z : ℝ × Phase d => gibbsDensity U ε z.2) := by
    have hUcont : Continuous U := hLip.continuous
    have hq : Continuous (Phase.q : Phase d → Pos d) :=
      WithLp.continuous_fst 2 (Pos d) (Pos d)
    have hp : Continuous (Phase.p : Phase d → Pos d) :=
      WithLp.continuous_snd 2 (Pos d) (Pos d)
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      exact (hUcont.comp hq).add (((continuous_norm.comp hp).pow 2).div_const 2)
    change Continuous (fun z : ℝ × Phase d => Real.exp (-GKEK.ham U z.2 / ε))
    exact Real.continuous_exp.comp ((hham.comp continuous_snd).neg.div_const ε)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hρcont.continuousOn
  let B : ℝ := |B₀| + 1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hρbound : ∀ z ∈ K, gibbsDensity U ε z.2 ≤ B := by
    intro z hz
    have hn := hB₀ z hz
    have hpos : 0 ≤ gibbsDensity U ε z.2 := le_of_lt (Real.exp_pos _)
    rw [Real.norm_eq_abs, abs_of_nonneg hpos] at hn
    dsimp [B]
    linarith [le_abs_self B₀]
  have hρae : ∀ᵐ z ∂(ν.restrict K), ρ z ≤ ENNReal.ofReal B := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [] with z hz
    dsimp [ρ]
    exact ENNReal.ofReal_le_ofReal (hρbound z hz)
  have hDensityK : μ.restrict K = (ν.restrict K).withDensity ρ := by
    calc
      μ.restrict K = (μ.restrict H).restrict K :=
        (Measure.restrict_restrict_of_subset hKH).symm
      _ = ((ν.restrict H).withDensity ρ).restrict K := by rw [hDensityH]
      _ = ((ν.restrict H).restrict K).withDensity ρ :=
        MeasureTheory.restrict_withDensity hKmeas ρ
      _ = (ν.restrict K).withDensity ρ := by
        rw [Measure.restrict_restrict_of_subset hKH]
  refine ⟨ENNReal.ofReal B, ENNReal.ofReal_ne_top, ?_⟩
  rw [hDensityK]
  calc
    (ν.restrict K).withDensity ρ ≤
        (ν.restrict K).withDensity (fun _ => ENNReal.ofReal B) :=
      withDensity_mono hρae
    _ = ENNReal.ofReal B • (ν.restrict K) := withDensity_const _

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the smooth convex-test
inequality passes to bounded local (L^2) limits of the functions and their residuals. -/
theorem comparisonConvexLimits {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (w r : ℝ × Phase d → ℝ)
    (hw : EssentiallyBoundedOn volume D w) (hr : EssentiallyBoundedOn volume D r)
    (v s : ℕ → ℝ × Phase d → ℝ) (M : ℝ)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ ∞ β)
    (hβ' : ∀ a, 0 ≤ deriv β a) (hβ'' : ∀ a, 0 ≤ deriv (deriv β) a)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) (hψ0 : ∀ z, 0 ≤ ψ z)
    (hv : ∀ n, ContDiff ℝ ∞ (v n) ∧
      (∀ z ∈ tsupport ψ, |v n z| ≤ M) ∧
      MemLp (s n) 2 (volume.restrict (tsupport ψ)) ∧
      ∀ᵐ z ∂volume.restrict (tsupport ψ),
        dT (v n) z - generator U γ ε (v n) z ≤ s n z)
    (hvw : Tendsto
      (fun n => eLpNorm (fun z => v n z - w z) 2
        (volume.restrict (tsupport ψ))) atTop (𝓝 0))
    (hsr : Tendsto
      (fun n => eLpNorm (fun z => s n z - r z) 2
        (volume.restrict (tsupport ψ))) atTop (𝓝 0)) :
    GibbsWeightedParabolicTestPairing .forward D U γ ε
        (fun z => β (w z)) ψ ≤
      ∫ z in D, (r z * deriv β (w z)) * ψ z
        ∂(volume.prod (gibbs U ε)) := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  let ν : Measure (ℝ × Phase d) := volume.prod volume
  let μ : Measure (ℝ × Phase d) := volume.prod (gibbs U ε)
  let νK : Measure (ℝ × Phase d) := ν.restrict K
  let μK : Measure (ℝ × Phase d) := μ.restrict K
  have hK : IsCompact K := hψ.2
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hKD : K ⊆ D := hψD
  have hvolume : (volume : Measure (ℝ × Phase d)) = ν :=
    Measure.volume_eq_prod ℝ (Phase d)
  have hνfinite : IsFiniteMeasure νK := by
    refine ⟨?_⟩
    simpa [νK, ν, hvolume] using hK.measure_lt_top
  obtain ⟨c, hc, hμle⟩ := comparisonConvexLimitsGibbsMeasureControl
    U ε hε hLip K hK
  have hμfinite : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    calc
      μK Set.univ ≤ (c • νK) Set.univ := hμle Set.univ
      _ = c * νK Set.univ := by simp [smul_eq_mul]
      _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc)
        hνfinite.measure_univ_lt_top
  letI comparisonConvexLimitsLebesgueCompactFinite : IsFiniteMeasure νK := hνfinite
  letI comparisonConvexLimitsGibbsCompactFinite : IsFiniteMeasure μK := hμfinite
  have hνvol : νK = volume.restrict K := by
    simp [νK, ν, hvolume]
  have hμdensity : μ = volume.prod (gibbs U ε) := rfl
  have hwK : MemLp w (∞ : ℝ≥0∞) νK := by
    change MemLp w (∞ : ℝ≥0∞) (volume.restrict K)
    exact hw.mono_measure (Measure.restrict_mono hKD le_rfl)
  have hrK : MemLp r (∞ : ℝ≥0∞) νK := by
    change MemLp r (∞ : ℝ≥0∞) (volume.restrict K)
    exact hr.mono_measure (Measure.restrict_mono hKD le_rfl)
  have hwμ : MemLp w (∞ : ℝ≥0∞) μK := MemLp.of_measure_le_smul hc hμle hwK
  have hrμ : MemLp r (∞ : ℝ≥0∞) μK := MemLp.of_measure_le_smul hc hμle hrK
  have hvwμ : Tendsto (fun n => eLpNorm (fun z => v n z - w z) 2 μK)
      atTop (𝓝 0) := by
    let c₂ : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞)).toReal
    have hc₂ : c₂ ≠ (∞ : ℝ≥0∞) := by
      dsimp [c₂]
      exact ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc)
    have hscale : Tendsto (fun n => c₂ * eLpNorm (fun z => v n z - w z) 2 νK)
        atTop (𝓝 0) := by
      have hcont := (ENNReal.continuous_const_mul hc₂).continuousAt.tendsto.comp hvw
      simpa [Function.comp_def, hνvol] using hcont
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hscale (Filter.Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [] with n
    have h := eLpNorm_le_of_measure_le_smul (p := (2 : ℝ≥0∞)) hμle
      (f := fun z => v n z - w z)
    simpa [μK, νK, ENNReal.smul_def, c₂] using h
  have hsrμ : Tendsto (fun n => eLpNorm (fun z => s n z - r z) 2 μK)
      atTop (𝓝 0) := by
    let c₂ : ℝ≥0∞ := c ^ (1 / (2 : ℝ≥0∞)).toReal
    have hc₂ : c₂ ≠ (∞ : ℝ≥0∞) := by
      dsimp [c₂]
      exact ne_of_lt (ENNReal.rpow_lt_top_of_nonneg (by positivity) hc)
    have hscale : Tendsto (fun n => c₂ * eLpNorm (fun z => s n z - r z) 2 νK)
        atTop (𝓝 0) := by
      have hcont := (ENNReal.continuous_const_mul hc₂).continuousAt.tendsto.comp hsr
      simpa [Function.comp_def, hνvol] using hcont
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hscale (Filter.Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [] with n
    have h := eLpNorm_le_of_measure_le_smul (p := (2 : ℝ≥0∞)) hμle
      (f := fun z => s n z - r z)
    simpa [μK, νK, ENNReal.smul_def, c₂] using h
  have hLipAll : LocallyLipschitzOn (Set.univ : Set (Pos d)) U :=
    (locallyLipschitzOn_univ).2 hLip
  have hLipData : LocallyLipschitzOn
      (Phase.q '' Prod.snd '' D) U := hLipAll.mono (Set.subset_univ _)
  obtain ⟨hAmeas, _, hAsupport, _, C_A, hCA, hAbounds⟩ :=
    weightedTestsEquivalenceParabolicOperatorData U γ ε hγ hε D hD hLipData
      .forward ψ hψ hψD
  let A : ℝ × Phase d → ℝ :=
    fun z => -dT ψ z - gibbsAdjointTestOperator .forward U γ ε ψ z
  have hAmeas' : Measurable A := by
    change Measurable (fun z => -dT ψ z - gibbsAdjointTestOperator .forward U γ ε ψ z)
    exact hAmeas
  have hAsupport' : tsupport A ⊆ K := by
    simpa [A, K] using hAsupport
  have hAboundsν : ∀ᵐ z ∂νK, ‖A z‖ ≤ C_A := by
    have h := hAbounds.mono fun z hz => hz.1
    simpa [νK, ν, A] using h
  have hAboundsμ : ∀ᵐ z ∂μK, ‖A z‖ ≤ C_A :=
    hAboundsν.filter_mono (Measure.absolutelyContinuous_of_le_smul hμle).ae_le
  have hAmemν : MemLp A ∞ νK :=
    memLp_top_of_bound hAmeas'.aestronglyMeasurable C_A hAboundsν
  have hAmemμ : MemLp A ∞ μK := MemLp.of_measure_le_smul hc hμle hAmemν
  have hAstrongμ : AEStronglyMeasurable A μK := hAmemμ.aestronglyMeasurable
  have hβcont : Continuous β := hβ.continuous
  have hβ'cont : Continuous (deriv β) := hβ.continuous_deriv (by norm_num)
  have hβ₂ : ContDiff ℝ 2 β := hβ.of_le (by norm_num)
  have hβ'diff : Differentiable ℝ (deriv β) := hβ₂.differentiable_deriv_two
  have hβ'₂ : ContDiff ℝ 1 (deriv β) := hβ₂.deriv'
  have hβ''cont : Continuous (deriv (deriv β)) :=
    hβ'₂.continuous_deriv (by norm_num)
  have hwBound := ae_le_lpNorm_exponent_top hwK
  let B : ℝ := max |M| (lpNorm w ∞ νK)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hvBoundν (n : ℕ) : ∀ᵐ z ∂νK, |v n z| ≤ B := by
    rw [ae_restrict_iff' hKmeas]
    filter_upwards [] with z hz
    have hvn := (hv n).2.1 z hz
    dsimp [B]
    exact hvn.trans (le_max_of_le_left (le_abs_self M))
  have hwBoundν : ∀ᵐ z ∂νK, |w z| ≤ B := by
    filter_upwards [hwBound] with z hz
    dsimp [B]
    rw [Real.norm_eq_abs] at hz
    exact hz.trans (le_max_right _ _)
  have hvBoundμ (n : ℕ) : ∀ᵐ z ∂μK, |v n z| ≤ B :=
    (hvBoundν n).filter_mono
      (Measure.absolutelyContinuous_of_le_smul hμle).ae_le
  have hwBoundμ : ∀ᵐ z ∂μK, |w z| ≤ B :=
    hwBoundν.filter_mono
      (Measure.absolutelyContinuous_of_le_smul hμle).ae_le
  obtain ⟨Lβ, hLβ, hβLip⟩ := comparisonConvexLimitsLipschitzOnInterval
    B β (fun x => (hβ.differentiable (by norm_num)).differentiableAt) hβ'cont
  obtain ⟨Lβ', hLβ', hβ'Lip⟩ := comparisonConvexLimitsLipschitzOnInterval
    B (deriv β) (fun x => hβ'diff x) hβ''cont
  let Cβ' : ℝ := |deriv β 0| + Lβ' * B + 1
  have hCβ'pos : 0 < Cβ' := by dsimp [Cβ']; positivity
  have hβ'bound (x : ℝ) (hx : |x| ≤ B) : |deriv β x| ≤ Cβ' := by
    calc
      |deriv β x| = |(deriv β x - deriv β 0) + deriv β 0| := by congr 1; ring
      _ ≤ |deriv β x - deriv β 0| + |deriv β 0| := abs_add_le _ _
      _ ≤ Lβ' * |x| + |deriv β 0| := by
        have hzero : |(0 : ℝ)| ≤ B := by simpa using hB
        exact add_le_add (by simpa using hβ'Lip x hx 0 hzero) le_rfl
      _ ≤ Cβ' := by dsimp [Cβ']; nlinarith [abs_nonneg x, abs_nonneg (deriv β 0), hB]
  have hψcont : Continuous ψ := hψ.1.continuous
  obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψcont.continuousOn
  let Cψ : ℝ := |Bψ| + 1
  have hCψ : 0 < Cψ := by dsimp [Cψ]; positivity
  have hψBound (z : ℝ × Phase d) (hz : z ∈ K) : ‖ψ z‖ ≤ Cψ := by
    calc
      ‖ψ z‖ ≤ Bψ := hBψ z hz
      _ ≤ |Bψ| := le_abs_self Bψ
      _ ≤ Cψ := by dsimp [Cψ]; linarith
  let Cβ'ψ : ℝ := Cβ' * Cψ
  have hCβ'ψ : 0 ≤ Cβ'ψ := by dsimp [Cβ'ψ]; positivity
  have hβ'ψBound (n : ℕ) : ∀ᵐ z ∂μK,
      ‖deriv β (v n z) * ψ z‖ ≤ Cβ'ψ := by
    filter_upwards [hvBoundμ n, ae_restrict_mem hKmeas] with z hzv hzK
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hβ'bound (v n z) hzv) (hψBound z hzK)
      (norm_nonneg _) (le_of_lt hCβ'pos)
  have hβ'ψStrong (n : ℕ) : AEStronglyMeasurable
      (fun z => deriv β (v n z) * ψ z) μK := by
    exact (hβ'cont.comp (hv n).1.continuous).mul hψcont |>.aestronglyMeasurable
  have hrψStrong : AEStronglyMeasurable (fun z => r z * ψ z) μK :=
    hrμ.aestronglyMeasurable.mul hψcont.aestronglyMeasurable
  have hrψBound : ∀ᵐ z ∂μK,
      ‖r z * ψ z‖ ≤ lpNorm r ∞ μK * Cψ := by
    filter_upwards [ae_le_lpNorm_exponent_top hrμ, ae_restrict_mem hKmeas] with z hrz hzK
    calc
      ‖r z * ψ z‖ = ‖r z‖ * ‖ψ z‖ := norm_mul _ _
      _ ≤ lpNorm r ∞ μK * Cψ := by
        gcongr
        · exact le_trans (norm_nonneg _) hrz
        · exact hψBound z hzK
  have hrψmem : MemLp (fun z => r z * ψ z) ∞ μK :=
    memLp_top_of_bound hrψStrong (lpNorm r ∞ μK * Cψ) hrψBound
  have hBnonneg : 0 ≤ B := hB
  let Cβval : ℝ := |β 0| + Lβ * B + 1
  have hCβvalpos : 0 < Cβval := by dsimp [Cβval]; positivity
  have hβBound (x : ℝ) (hx : |x| ≤ B) : |β x| ≤ Cβval := by
    calc
      |β x| = |(β x - β 0) + β 0| := by congr 1; ring
      _ ≤ |β x - β 0| + |β 0| := abs_add_le _ _
      _ ≤ Lβ * |x| + |β 0| := by
        have hzero : |(0 : ℝ)| ≤ B := by simpa using hB
        exact add_le_add (by simpa using hβLip x hx 0 hzero) le_rfl
      _ ≤ Cβval := by dsimp [Cβval]; nlinarith [abs_nonneg x, abs_nonneg (β 0), hB]
  have hβwStrong : AEStronglyMeasurable (fun z => β (w z)) μK :=
    hβcont.comp_aestronglyMeasurable hwμ.aestronglyMeasurable
  have hβwBound : ∀ᵐ z ∂μK, ‖β (w z)‖ ≤ Cβval := by
    filter_upwards [hwBoundμ] with z hz
    rw [Real.norm_eq_abs]
    exact hβBound (w z) hz
  have hβwMem : MemLp (fun z => β (w z)) ∞ μK :=
    memLp_top_of_bound hβwStrong Cβval hβwBound
  have hβvMem (n : ℕ) : MemLp (fun z => β (v n z)) ∞ μK := by
    apply memLp_top_of_bound
      ((hβcont.comp (hv n).1.continuous).aestronglyMeasurable) Cβval
    filter_upwards [hvBoundμ n] with z hz
    rw [Real.norm_eq_abs]
    exact hβBound (v n z) hz
  have hβdiffStrong (n : ℕ) : AEStronglyMeasurable
      (fun z => β (v n z) - β (w z)) μK :=
    (hβvMem n).aestronglyMeasurable.sub hβwMem.aestronglyMeasurable
  let Lβnn : NNReal := ⟨Lβ, hLβ⟩
  have hβdiffBound (n : ℕ) : ∀ᵐ z ∂μK,
      ‖β (v n z) - β (w z)‖₊ ≤ Lβnn * ‖v n z - w z‖₊ := by
    filter_upwards [hvBoundμ n, hwBoundμ] with z hzv hzw
    exact_mod_cast hβLip (v n z) hzv (w z) hzw
  have hβdiffL2 (n : ℕ) :
      eLpNorm (fun z => β (v n z) - β (w z)) 2 μK ≤
        Lβnn • eLpNorm (fun z => v n z - w z) 2 μK :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (hβdiffStrong n) (hβdiffBound n) 2
  have hβdiffConv : Tendsto
      (fun n => eLpNorm (fun z => β (v n z) - β (w z)) 2 μK) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => Lβnn • eLpNorm
        (fun z => v n z - w z) 2 μK) atTop (𝓝 0) := by
      have hconst : Tendsto (fun n => (Lβnn : ℝ≥0∞) *
          eLpNorm (fun z => v n z - w z) 2 μK) atTop (𝓝 0) := by
        have hcont := (ENNReal.continuous_const_mul
          (a := (Lβnn : ℝ≥0∞)) ENNReal.coe_ne_top).continuousAt.tendsto.comp hvwμ
        simpa [Function.comp_def] using hcont
      simpa [ENNReal.smul_def] using hconst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hupper
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hβdiffL2)
  have hβdiffMem (n : ℕ) : MemLp
      (fun z => β (v n z) - β (w z)) 2 μK := by
    exact (hβvMem n).sub hβwMem |>.mono_exponent (by norm_num)
  have hβdiffPair := comparisonConvexLimitsL2PairingTendsto μK
    (fun n z => β (v n z) - β (w z)) (fun _ z => A z)
    hβdiffMem hβdiffConv (fun _ => hAstrongμ) C_A hCA
    (fun _ => hAboundsμ)
  have hβ'vStrong (n : ℕ) : AEStronglyMeasurable
      (fun z => deriv β (v n z)) μK :=
    (hβ'cont.comp (hv n).1.continuous).aestronglyMeasurable
  have hβ'vMem (n : ℕ) : MemLp (fun z => deriv β (v n z)) ∞ μK :=
    memLp_top_of_bound (hβ'vStrong n) Cβ'
      (by
        filter_upwards [hvBoundμ n] with z hz
        rw [Real.norm_eq_abs]
        exact hβ'bound (v n z) hz)
  have hβ'wStrong : AEStronglyMeasurable (fun z => deriv β (w z)) μK :=
    hβ'cont.comp_aestronglyMeasurable hwμ.aestronglyMeasurable
  have hβ'wMem : MemLp (fun z => deriv β (w z)) ∞ μK :=
    memLp_top_of_bound hβ'wStrong Cβ'
      (by
        filter_upwards [hwBoundμ] with z hz
        rw [Real.norm_eq_abs]
        exact hβ'bound (w z) hz)
  have hβ'wdiffStrong (n : ℕ) : AEStronglyMeasurable
      (fun z => deriv β (v n z) - deriv β (w z)) μK :=
    (hβ'vMem n).aestronglyMeasurable.sub hβ'wMem.aestronglyMeasurable
  let Lβ'nn : NNReal := ⟨Lβ', hLβ'⟩
  have hβ'wdiffBound (n : ℕ) : ∀ᵐ z ∂μK,
      ‖deriv β (v n z) - deriv β (w z)‖₊ ≤
        Lβ'nn * ‖v n z - w z‖₊ := by
    filter_upwards [hvBoundμ n, hwBoundμ] with z hzv hzw
    exact_mod_cast hβ'Lip (v n z) hzv (w z) hzw
  have hβ'wdiffL2 (n : ℕ) :
      eLpNorm (fun z => deriv β (v n z) - deriv β (w z)) 2 μK ≤
        Lβ'nn • eLpNorm (fun z => v n z - w z) 2 μK :=
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (hβ'wdiffStrong n) (hβ'wdiffBound n) 2
  have hβ'wdiffConv : Tendsto
      (fun n => eLpNorm (fun z => deriv β (v n z) - deriv β (w z)) 2 μK)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun n => Lβ'nn • eLpNorm
        (fun z => v n z - w z) 2 μK) atTop (𝓝 0) := by
      have hconst : Tendsto (fun n => (Lβ'nn : ℝ≥0∞) *
          eLpNorm (fun z => v n z - w z) 2 μK) atTop (𝓝 0) := by
        have hcont := (ENNReal.continuous_const_mul
          (a := (Lβ'nn : ℝ≥0∞)) ENNReal.coe_ne_top).continuousAt.tendsto.comp hvwμ
        simpa [Function.comp_def] using hcont
      simpa [ENNReal.smul_def] using hconst
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      hupper
      (Filter.Eventually.of_forall fun _ => bot_le)
      (Filter.Eventually.of_forall hβ'wdiffL2)
  have hβ'wdiffMem (n : ℕ) : MemLp
      (fun z => deriv β (v n z) - deriv β (w z)) 2 μK := by
    exact (hβ'vMem n).sub hβ'wMem |>.mono_exponent (by norm_num)
  have hβ'wdiffPair := comparisonConvexLimitsL2PairingTendsto μK
    (fun n z => deriv β (v n z) - deriv β (w z)) (fun _ z => r z * ψ z)
    hβ'wdiffMem hβ'wdiffConv (fun _ => hrψStrong)
    (lpNorm r ∞ μK * Cψ) (mul_nonneg (lpNorm_nonneg) (le_of_lt hCψ))
    (fun _ => hrψBound)
  have hsrK : ∀ n, MemLp (fun z => s n z - r z) 2 νK := by
    intro n
    have hr2 : MemLp r 2 νK := hrK.mono_exponent (by norm_num)
    exact ((hv n).2.2.1).sub hr2
  have hsrμmem : ∀ n, MemLp (fun z => s n z - r z) 2 μK := by
    intro n
    exact MemLp.of_measure_le_smul hc hμle (hsrK n)
  have hsrStrong : ∀ n, AEStronglyMeasurable (fun z => s n z - r z) μK :=
    fun n => (hsrμmem n).aestronglyMeasurable
  have hβ'ψPair := comparisonConvexLimitsL2PairingTendsto μK
    (fun n z => s n z - r z)
    (fun n z => deriv β (v n z) * ψ z)
    hsrμmem hsrμ (fun n => hβ'ψStrong n) Cβ'ψ hCβ'ψ hβ'ψBound
  have hβ'wψStrong : AEStronglyMeasurable
      (fun z => deriv β (w z) * ψ z) μK := hβ'wStrong.mul hψcont.aestronglyMeasurable
  have hβ'wψBound : ∀ᵐ z ∂μK,
      ‖deriv β (w z) * ψ z‖ ≤ Cβ'ψ := by
    filter_upwards [hwBoundμ, ae_restrict_mem hKmeas] with z hzw hzK
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul (hβ'bound (w z) hzw) (hψBound z hzK)
      (norm_nonneg _) (le_of_lt hCβ'pos)
  have hβ'wψMem : MemLp (fun z => deriv β (w z) * ψ z) ∞ μK :=
    memLp_top_of_bound hβ'wψStrong Cβ'ψ hβ'wψBound
  have htargetInt : Integrable
      (fun z => (r z * deriv β (w z)) * ψ z) μK := by
    have hrInt := hrμ.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞))
    simpa [mul_assoc] using hrInt.mul_bdd hβ'wψStrong hβ'wψBound
  have hsourceInt (n : ℕ) : Integrable
      (fun z => (s n z * deriv β (v n z)) * ψ z) μK := by
    have hsμ : MemLp (s n) 2 μK := MemLp.of_measure_le_smul hc hμle (hv n).2.2.1
    have hsInt := hsμ.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    simpa [mul_assoc] using hsInt.mul_bdd (hβ'ψStrong n) (hβ'ψBound n)
  have hRconv : Tendsto
      (fun n => ∫ z, (s n z * deriv β (v n z)) * ψ z ∂μK)
      atTop (𝓝 (∫ z, (r z * deriv β (w z)) * ψ z ∂μK)) := by
    have hsum : Tendsto
        (fun n =>
          (∫ z, (s n z - r z) * (deriv β (v n z) * ψ z) ∂μK) +
            ∫ z, (deriv β (v n z) - deriv β (w z)) * (r z * ψ z) ∂μK)
        atTop (𝓝 0) := by
      simpa using hβ'ψPair.2.add hβ'wdiffPair.2
    have hEq (n : ℕ) :
        (∫ z, (s n z * deriv β (v n z)) * ψ z ∂μK) -
          (∫ z, (r z * deriv β (w z)) * ψ z ∂μK) =
        (∫ z, (s n z - r z) * (deriv β (v n z) * ψ z) ∂μK) +
          ∫ z, (deriv β (v n z) - deriv β (w z)) * (r z * ψ z) ∂μK := by
      rw [← integral_sub (hsourceInt n) htargetInt]
      rw [← integral_add (hβ'ψPair.1 n) (hβ'wdiffPair.1 n)]
      congr 1
      funext z
      ring
    have hsum' : Tendsto
        (fun n =>
          (∫ z, (s n z * deriv β (v n z)) * ψ z ∂μK) -
            (∫ z, (r z * deriv β (w z)) * ψ z ∂μK)) atTop (𝓝 0) := by
      exact hsum.congr' (Filter.Eventually.of_forall fun n => (hEq n).symm)
    have hconst : Tendsto (fun _ : ℕ =>
        ∫ z, (r z * deriv β (w z)) * ψ z ∂μK) atTop
        (𝓝 (∫ z, (r z * deriv β (w z)) * ψ z ∂μK)) := tendsto_const_nhds
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hconst.add hsum'
  have hLconv : Tendsto
      (fun n => ∫ z, β (v n z) * A z ∂μK)
      atTop (𝓝 (∫ z, β (w z) * A z ∂μK)) := by
    have hdiff := hβdiffPair.2
    have hdiff' : Tendsto
        (fun n => ∫ z, (β (v n z) - β (w z)) * A z ∂μK)
        atTop (𝓝 0) := by simpa using hdiff
    have hsub (n : ℕ) :
        (∫ z, β (v n z) * A z ∂μK) - (∫ z, β (w z) * A z ∂μK) =
          ∫ z, (β (v n z) - β (w z)) * A z ∂μK := by
      have hleftMem := (hβvMem n).integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞))
      have hleftInt := hleftMem.mul_bdd hAstrongμ hAboundsμ
      have hrightMem := hβwMem.integrable (by norm_num : 1 ≤ (∞ : ℝ≥0∞))
      have hrightInt := hrightMem.mul_bdd hAstrongμ hAboundsμ
      rw [← integral_sub hleftInt hrightInt]
      congr 1
      funext z
      ring
    have hdiff'' : Tendsto
        (fun n =>
          (∫ z, β (v n z) * A z ∂μK) - (∫ z, β (w z) * A z ∂μK))
        atTop (𝓝 0) := hdiff'.congr' (Filter.Eventually.of_forall fun n => (hsub n).symm)
    have hconst : Tendsto (fun _ : ℕ => ∫ z, β (w z) * A z ∂μK) atTop
        (𝓝 (∫ z, β (w z) * A z ∂μK)) := tendsto_const_nhds
    simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hconst.add hdiff''
  have hLrestrict (n : ℕ) :
      GibbsWeightedParabolicTestPairing .forward D U γ ε
        (fun z => β (v n z)) ψ = ∫ z, β (v n z) * A z ∂μK := by
    change (∫ z in D, β (v n z) * A z ∂μ) = _
    have hsupp : ∀ z ∈ D \ K, β (v n z) * A z = 0 := by
      intro z hz
      have hAz : A z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzA
        exact hz.2 (hAsupport' hzA)
      simp [hAz]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD hsupp]
  have hwLrestrict :
      GibbsWeightedParabolicTestPairing .forward D U γ ε
        (fun z => β (w z)) ψ = ∫ z, β (w z) * A z ∂μK := by
    change (∫ z in D, β (w z) * A z ∂μ) = _
    have hsupp : ∀ z ∈ D \ K, β (w z) * A z = 0 := by
      intro z hz
      have hAz : A z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzA
        exact hz.2 (hAsupport' hzA)
      simp [hAz]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD hsupp]
  have hRrestrict (n : ℕ) :
      (∫ z in D, (s n z * deriv β (v n z)) * ψ z ∂μ) =
        ∫ z, (s n z * deriv β (v n z)) * ψ z ∂μK := by
    have hsupp : ∀ z ∈ D \ K, (s n z * deriv β (v n z)) * ψ z = 0 := by
      intro z hz
      have hψz : ψ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzψ
        exact hz.2 hzψ
      simp [hψz]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD hsupp]
  have hTargetRestrict :
      (∫ z in D, (r z * deriv β (w z)) * ψ z ∂μ) =
        ∫ z, (r z * deriv β (w z)) * ψ z ∂μK := by
    have hsupp : ∀ z ∈ D \ K, (r z * deriv β (w z)) * ψ z = 0 := by
      intro z hz
      have hψz : ψ z = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hzψ
        exact hz.2 hzψ
      simp [hψz]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet hKD hsupp]
  have hle : ∀ n,
      GibbsWeightedParabolicTestPairing .forward D U γ ε
          (fun z => β (v n z)) ψ ≤
        ∫ z in D, (s n z * deriv β (v n z)) * ψ z ∂μ := by
    intro n
    exact comparisonSmoothConvexTest U γ ε hγ hε hLip D hD (v n) (s n)
      (hv n).1 β hβ hβ' hβ'' ψ hψ hψD hψ0 (hv n).2.2.1 (hv n).2.2.2
  have hLseq : Tendsto
      (fun n => GibbsWeightedParabolicTestPairing .forward D U γ ε
        (fun z => β (v n z)) ψ) atTop
      (𝓝 (GibbsWeightedParabolicTestPairing .forward D U γ ε
        (fun z => β (w z)) ψ)) := by
    simpa only [hLrestrict, hwLrestrict] using hLconv
  have hRseq : Tendsto
      (fun n => ∫ z in D, (s n z * deriv β (v n z)) * ψ z ∂μ) atTop
      (𝓝 (∫ z in D, (r z * deriv β (w z)) * ψ z ∂μ)) := by
    simpa only [hRrestrict, hTargetRestrict] using hRconv
  exact le_of_tendsto_of_tendsto hLseq hRseq (Filter.Eventually.of_forall hle)

end GKEK.Internal.Cauchy

end
