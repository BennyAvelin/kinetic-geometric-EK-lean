/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceCommutator
import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartRegularizer
import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra
import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightIdentities
import GeometricKineticEK.Helper.Std.StdPositiveDistributionRadon
import GeometricKineticEK.Helper.Std.StdApproximateIdentity
import GeometricKineticEK.Helper.Std.StdSobolevChainRule
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.DifferenceWeighted
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.DifferenceMomentum
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.DensityTests
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ForcePairing
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ProductKernels
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SignedKernelLimit
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.KernelConvergence
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ConvolutionDerivatives
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.MollifiedLinearTest
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.MollifiedMomentum
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SmoothApproximants
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SmoothWeightedAdjoint
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ChainRule
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SmoothConvexTest
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.ConvexLimits
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.PositivePartTest
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.RegularizerSmooth
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.HamiltonianTest
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.RemoveCutoff
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.SliceEnergy
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.TimeMonotonicity
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionComparison.LinearSource

/-!
# Subsolution–supersolution comparison for the kinetic Cauchy equation
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

-- The finite-product instance below is deliberately named to avoid a generated global name.
set_option linter.style.haveILetI false

private theorem pdeKineticEvolutionComparison_phaseGaussianIntegrable
    {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem pdeKineticEvolutionComparison_gibbsDensityIntegrable
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hConf : QuadraticallyConfined U) :
    Integrable (GKEK.gibbsDensity U ε) := by
  rcases hConf with ⟨c, C, hc, _hC, hconf⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : Phase d) : a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hconf x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    pdeKineticEvolutionComparison_phaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable (GKEK.gibbsDensity U ε) := by
    have hcontinuous : Continuous (GKEK.gibbsDensity U ε) := by
      have hU : Continuous U := hLip.continuous
      have hq : Continuous (fun x : Phase d => x.q) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
        fun_prop
      have hp : Continuous (fun x : Phase d => x.p) := by
        change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
        fun_prop
      have hham : Continuous (GKEK.ham U) := by
        unfold GKEK.ham
        fun_prop
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact hcontinuous.aestronglyMeasurable
  refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
  change |Real.exp (-GKEK.ham U x / ε)| ≤ _
  rw [abs_of_nonneg (Real.exp_nonneg _)]
  have hquot := div_le_div_of_nonneg_right (hhamLower x) hε.le
  have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
    calc
      -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
      _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
  calc
    Real.exp (-GKEK.ham U x / ε) ≤
        Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
    _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]

/-- Quadratic confinement and positive temperature make the Gibbs reference measure finite (the
comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionComparisonGibbsFinite
    {d : ℕ} (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hConf : QuadraticallyConfined U) :
    IsFiniteMeasure (GKEK.gibbs U ε) := by
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    rw [show GKEK.gibbsTotalMass U ε =
      ∫⁻ x : Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) by
        simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]]
    exact (pdeKineticEvolutionComparison_gibbsDensityIntegrable U ε hε hLip hConf).lintegral_lt_top
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hmass

/-- The finite time--Gibbs measure used by the comparison pairings is finite on the Cauchy strip
(the comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionComparisonStripFinite
    {d : ℕ} (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hConf : QuadraticallyConfined U) :
    IsFiniteMeasure ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  haveI instCauchyPdeKineticEvolutionComparisonTimeFiniteMeasure :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  haveI instCauchyPdeKineticEvolutionComparisonGibbsFiniteMeasure :
      IsFiniteMeasure (GKEK.gibbs U ε) :=
    pdeKineticEvolutionComparisonGibbsFinite U ε hε hLip hConf
  infer_instance

/-- Auxiliary initial-trace step for the comparison step in the proof of Lemma
(ca:lem:pde-kinetic-evolution): ordered initial data force the positive part of the difference to
vanish at time zero. -/
theorem pdeKineticEvolutionComparisonInitialPositivePart
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySubsolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySupersolution .forward U γ ε T f₂ g₂ κ u₂)
    (hf : ∀ᵐ x ∂GKEK.gibbs U ε, f₁ x ≤ f₂ x) :
    ∀ᵐ x ∂GKEK.gibbs U ε, max (u₁ 0 x - u₂ 0 x) 0 = 0 := by
  rcases hu₁.1 with ⟨_, _, _, _, _, hinit₁⟩
  rcases hu₂.1 with ⟨_, _, _, _, _, hinit₂⟩
  filter_upwards [hinit₁, hinit₂, hf] with x h₁ h₂ h₁₂
  rw [h₁, h₂]
  exact max_eq_right (sub_nonpos.mpr h₁₂)

/-- Ordered initial traces make the initial positive-part energy vanish (the comparison step in the
proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionComparisonInitialPositivePartEnergy
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySubsolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySupersolution .forward U γ ε T f₂ g₂ κ u₂)
    (hf : ∀ᵐ x ∂GKEK.gibbs U ε, f₁ x ≤ f₂ x) :
    ∫ x, max (u₁ 0 x - u₂ 0 x) 0 ^ 2 ∂GKEK.gibbs U ε = 0 := by
  have hzero := pdeKineticEvolutionComparisonInitialPositivePart
    U γ ε T f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂ hf
  have hsq : (fun x => max (u₁ 0 x - u₂ 0 x) 0 ^ 2) =ᵐ[GKEK.gibbs U ε]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hzero] with x hx
    simp [hx]
  rw [integral_congr_ae hsq]
  simp

/-- Every slice of the difference belongs to Gibbs `L²`, as needed when passing the local
positive-part estimate to an endpoint (the comparison step in the proof of Lemma
(ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionComparisonDifferenceSliceMemLp
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySubsolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySupersolution .forward U γ ε T f₂ g₂ κ u₂)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    MemLp (fun x => u₁ t x - u₂ t x) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
  rcases hu₁.1 with ⟨_, _, _, _, hcont₁, _⟩
  rcases hu₂.1 with ⟨_, _, _, _, hcont₂, _⟩
  exact (hcont₁.1 t ht).sub (hcont₂.1 t ht)

private theorem pdeKineticEvolutionComparisonPositivePartSqBound
    (a b c d : ℝ) :
    (max (a - b) 0 - max (c - d) 0) ^ 2 ≤
      2 * (a - c) ^ 2 + 2 * (b - d) ^ 2 := by
  have hmax := abs_max_sub_max_le_abs (a - b) (c - d) 0
  have hsquare :
      (max (a - b) 0 - max (c - d) 0) ^ 2 ≤ ((a - b) - (c - d)) ^ 2 := by
    have hsqabs :
        |max (a - b) 0 - max (c - d) 0| ^ 2 ≤ |(a - b) - (c - d)| ^ 2 := by
      exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hmax
    simpa only [sq_abs] using hsqabs
  nlinarith [sq_nonneg ((a - c) + (b - d))]

/-- The positive part inherits strong slice continuity from the two admissible solutions, which
allows a local comparison estimate to pass to either endpoint (the comparison step in the proof of
Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionComparisonPositivePartL2Continuous
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySubsolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySupersolution .forward U γ ε T f₂ g₂ κ u₂)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => ∫ x,
      (max (u₁ t x - u₂ t x) 0 - max (u₁ t₀ x - u₂ t₀ x) 0) ^ 2
        ∂GKEK.gibbs U ε) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  rcases hu₁.1 with ⟨_, _, _, _, hcont₁, _⟩
  rcases hu₂.1 with ⟨_, _, _, _, hcont₂, _⟩
  let p : ℝ → Phase d → ℝ := fun t x => max (u₁ t x - u₂ t x) 0
  let F : ℝ → ℝ := fun t => ∫ x, (p t x - p t₀ x) ^ 2 ∂GKEK.gibbs U ε
  let A : ℝ → ℝ := fun t => ∫ x, (u₁ t x - u₁ t₀ x) ^ 2 ∂GKEK.gibbs U ε
  let B : ℝ → ℝ := fun t => ∫ x, (u₂ t x - u₂ t₀ x) ^ 2 ∂GKEK.gibbs U ε
  have hA_tendsto : Tendsto A (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    simpa [A] using hcont₁.2 t₀ ht₀
  have hB_tendsto : Tendsto B (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    simpa [B] using hcont₂.2 t₀ ht₀
  have hsum_tendsto : Tendsto (fun t => 2 * A t + 2 * B t)
      (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    simpa using (hA_tendsto.const_mul 2).add (hB_tendsto.const_mul 2)
  have hF_nonneg : ∀ᶠ t in 𝓝[Icc 0 T] t₀, 0 ≤ F t := by
    filter_upwards [self_mem_nhdsWithin] with t _
    exact integral_nonneg (fun x => sq_nonneg (p t x - p t₀ x))
  have hF_le : ∀ᶠ t in 𝓝[Icc 0 T] t₀, F t ≤ 2 * A t + 2 * B t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hAint : Integrable (fun x => (u₁ t x - u₁ t₀ x) ^ 2) (GKEK.gibbs U ε) :=
      ((hcont₁.1 t ht).sub (hcont₁.1 t₀ ht₀)).integrable_sq
    have hBint : Integrable (fun x => (u₂ t x - u₂ t₀ x) ^ 2) (GKEK.gibbs U ε) :=
      ((hcont₂.1 t ht).sub (hcont₂.1 t₀ ht₀)).integrable_sq
    have hmajor : Integrable (fun x =>
        2 * (u₁ t x - u₁ t₀ x) ^ 2 + 2 * (u₂ t x - u₂ t₀ x) ^ 2)
        (GKEK.gibbs U ε) := (hAint.const_mul 2).add (hBint.const_mul 2)
    have hdiff_t : MemLp (fun x => u₁ t x - u₂ t x) (2 : ℝ≥0∞)
        (GKEK.gibbs U ε) := (hcont₁.1 t ht).sub (hcont₂.1 t ht)
    have hdiff_t₀ : MemLp (fun x => u₁ t₀ x - u₂ t₀ x) (2 : ℝ≥0∞)
        (GKEK.gibbs U ε) := (hcont₁.1 t₀ ht₀).sub (hcont₂.1 t₀ ht₀)
    have hp_t : AEStronglyMeasurable (p t) (GKEK.gibbs U ε) := by
      exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
        hdiff_t.aestronglyMeasurable
    have hp_t₀ : AEStronglyMeasurable (p t₀) (GKEK.gibbs U ε) := by
      exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
        hdiff_t₀.aestronglyMeasurable
    have hFmeas : AEStronglyMeasurable (fun x => (p t x - p t₀ x) ^ 2)
        (GKEK.gibbs U ε) := (hp_t.sub hp_t₀).pow 2
    have hFint : Integrable (fun x => (p t x - p t₀ x) ^ 2) (GKEK.gibbs U ε) := by
      refine hmajor.mono' hFmeas (ae_of_all _ fun x => ?_)
      change ‖(p t x - p t₀ x) ^ 2‖ ≤
        2 * (u₁ t x - u₁ t₀ x) ^ 2 + 2 * (u₂ t x - u₂ t₀ x) ^ 2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pdeKineticEvolutionComparisonPositivePartSqBound
        (u₁ t x) (u₂ t x) (u₁ t₀ x) (u₂ t₀ x)
    have hpoint (x : Phase d) :
        (p t x - p t₀ x) ^ 2 ≤
          2 * (u₁ t x - u₁ t₀ x) ^ 2 + 2 * (u₂ t x - u₂ t₀ x) ^ 2 := by
      exact pdeKineticEvolutionComparisonPositivePartSqBound
        (u₁ t x) (u₂ t x) (u₁ t₀ x) (u₂ t₀ x)
    have hinter := integral_mono hFint hmajor hpoint
    have hsplit :
        (∫ x, 2 * (u₁ t x - u₁ t₀ x) ^ 2 + 2 * (u₂ t x - u₂ t₀ x) ^ 2
          ∂GKEK.gibbs U ε) = 2 * A t + 2 * B t := by
      rw [integral_add (hAint.const_mul 2) (hBint.const_mul 2)]
      simp [A, B, integral_const_mul]
    simpa [F, p, hsplit] using hinter
  change Tendsto F (𝓝[Icc 0 T] t₀) (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hsum_tendsto hF_nonneg hF_le

/-- Auxiliary source-order step for the comparison step in the proof of Lemma
(ca:lem:pde-kinetic-evolution): the difference of the ordered sources is nonpositive almost
everywhere on the open time strip. -/
theorem pdeKineticEvolutionComparisonSourceNonpositive
    {d : ℕ} (U : Pos d → ℝ) (ε T : ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (hg : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      g₁ z ≤ g₂ z) :
    ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      g₁ z - g₂ z ≤ 0 := by
  filter_upwards [hg] with z hz
  linarith

private theorem pdeKineticEvolutionComparisonSourcePairingNonpositive
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (g₁ g₂ ψ : α → ℝ)
    (hg : g₁ ≤ᵐ[μ] g₂) (hψ : ∀ x, 0 ≤ ψ x) :
    ∫ x, (g₁ x - g₂ x) * ψ x ∂μ ≤ 0 := by
  apply integral_nonpos_of_ae
  filter_upwards [hg] with x hx
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (hψ x)

/-- The two weak inequalities combine into the corresponding ordered inequality for their linear
pairings (the comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution)). This form keeps
the separate Bochner integrals explicit until their local integrability has been used to combine
them. -/
theorem pdeKineticEvolutionComparisonPairedWeakTest
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (f₁ f₂ : Phase d → ℝ) (g₁ g₂ : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySubsolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySupersolution .forward U γ ε T f₂ g₂ κ u₂)
    (ψ : ℝ × Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψsupport : tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))
    (hψnonneg : ∀ z, 0 ≤ ψ z) :
    (∫ t in Ioo 0 T, ∫ x,
      u₁ t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂GKEK.gibbs U ε ∂volume) -
      (∫ t in Ioo 0 T, ∫ x,
        u₂ t x * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
          ∂GKEK.gibbs U ε ∂volume) ≤
    (∫ t in Ioo 0 T, ∫ x, g₁ (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume) -
      (∫ t in Ioo 0 T, ∫ x, g₂ (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume) := by
  have h₁ := hu₁.2 ψ hψ hψsupport hψnonneg
  have h₂ := hu₂.2 ψ hψ hψsupport hψnonneg
  simp only [GKEK.gibbsAdjointTestOperator] at h₁ h₂
  linarith

/-- The comparison proof's smooth convex approximation to the positive part, obtained by
specializing the regularizer properties to `Real.smoothTransition` (the comparison step in the proof
of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionComparisonRegularizer (a : {a : ℝ // 0 < a}) :
    ContDiff ℝ 2 (positivePartRegularizer Real.smoothTransition a) ∧
      positivePartRegularizer Real.smoothTransition a 0 = 0 ∧
      deriv (positivePartRegularizer Real.smoothTransition a) 0 = 0 ∧
      (∀ r, 0 ≤ deriv (positivePartRegularizer Real.smoothTransition a) r ∧
        deriv (positivePartRegularizer Real.smoothTransition a) r ≤ max r 0) ∧
      (∀ r, 0 ≤ deriv (deriv (positivePartRegularizer Real.smoothTransition a)) r ∧
        deriv (deriv (positivePartRegularizer Real.smoothTransition a)) r ≤ 1) := by
  have h := positivePartRegularizerProperties Real.smoothTransition
    Real.smoothTransition.contDiff Real.smoothTransition.monotone
    (fun r hr => Real.smoothTransition.zero_of_nonpos hr)
    (fun r hr => Real.smoothTransition.one_of_one_le hr) a
  rcases h with ⟨hsmooth, _, hzero, hderiv0, hderiv, hsecond, _, _, _⟩
  exact ⟨hsmooth, hzero, hderiv0, hderiv, hsecond⟩

/-- Subsolution--supersolution comparison for the forward kinetic Cauchy problem (the comparison
step in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionComparison {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f₁ f₂ : Phase d → ℝ)
    (g₁ g₂ : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u₁ u₂ : ℝ → Phase d → ℝ)
    (hu₁ : GKEK.IsKineticCauchySubsolution .forward U γ ε T f₁ g₁ κ u₁)
    (hu₂ : GKEK.IsKineticCauchySupersolution .forward U γ ε T f₂ g₂ κ u₂)
    (hf : ∀ᵐ x ∂GKEK.gibbs U ε, f₁ x ≤ f₂ x)
    (hg : ∀ᵐ z ∂((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)),
      g₁ z ≤ g₂ z) :
    ∀ t ∈ Icc 0 T, u₁ t ≤ᵐ[GKEK.gibbs U ε] u₂ t := by
  have hadm₁ := hu₁.1
  have hadm₂ := hu₂.1
  rcases hadm₁ with ⟨_, hdata₁, huBound₁, hgraph₁, _, _⟩
  rcases hadm₂ with ⟨_, hdata₂, huBound₂, hgraph₂, _, _⟩
  rcases hdata₁ with ⟨_, hgBound₁, hκBound, hκnonneg⟩
  rcases hdata₂ with ⟨_, hgBound₂, _, _⟩
  rcases hgraph₁ with ⟨G₁, _, _, hgrad₁⟩
  rcases hgraph₂ with ⟨G₂, _, _, hgrad₂⟩
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  let uDiff : ℝ → Phase d → ℝ := fun t x => u₁ t x - u₂ t x
  let w : ℝ × Phase d → ℝ := fun z => uDiff z.1 z.2
  let gDiff : ℝ × Phase d → ℝ := fun z => g₁ z - g₂ z
  let r : ℝ × Phase d → ℝ := fun z => gDiff z - κ z.2 * w z
  have hpair : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) →
      (∫ t in Ioo 0 T, ∫ x, u₁ t x *
        (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂gibbs U ε ∂volume) -
      (∫ t in Ioo 0 T, ∫ x, u₂ t x *
        (-dT ψ (t, x) - adjOp U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂gibbs U ε ∂volume) ≤
      (∫ t in Ioo 0 T, ∫ x, g₁ (t, x) * ψ (t, x) ∂gibbs U ε ∂volume) -
      (∫ t in Ioo 0 T, ∫ x, g₂ (t, x) * ψ (t, x) ∂gibbs U ε ∂volume) := by
    intro ψ hψ hψD hψ0
    exact pdeKineticEvolutionComparisonPairedWeakTest U γ ε T f₁ f₂ g₁ g₂ κ
      u₁ u₂ hu₁ hu₂ ψ hψ (by simpa [D] using hψD) hψ0
  have hdiffWeighted := comparisonDifferenceWeighted U γ ε hγ hε hLip T hT
    g₁ g₂ κ u₁ u₂ huBound₁ huBound₂ hgBound₁ hgBound₂ hκBound hpair
  rcases hdiffWeighted with ⟨hw, hr, hweighted⟩
  have hD : IsOpen D := by dsimp [D]; exact isOpen_Ioo.prod isOpen_univ
  have hordinary := comparisonDensityTests U γ ε hγ hε hLip D hD w r hw hr
    (by
      intro ψ hψ hψD hψ0
      exact hweighted ψ hψ (by simpa [D] using hψD) hψ0)
  have hgrad : HasWeakMomentumGradientSpacetimeOn D w (fun z => G₁ z - G₂ z) := by
    simpa [w, uDiff, Function.uncurry, D] using
      comparisonDifferenceMomentum D (Function.uncurry u₁) (Function.uncurry u₂)
        G₁ G₂ hgrad₁ hgrad₂
  have hlinear := comparisonLinearSource U γ ε hγ hε hLip D w r
    (fun z => G₁ z - G₂ z) hr hgrad hordinary
  have hgOrderStrip := pdeKineticEvolutionComparisonSourceNonpositive U ε T g₁ g₂ hg
  haveI instCauchyComparisonGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hstripEq : (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) =
      (volume.prod (GKEK.gibbs U ε)).restrict D := by
    dsimp [D]
    exact Measure.restrict_prod_eq_prod_univ (μ := volume)
      (ν := GKEK.gibbs U ε) (Ioo 0 T)
  have hgDiffNonpos : ∀ᵐ z ∂(volume.prod (GKEK.gibbs U ε)).restrict D,
      gDiff z ≤ 0 := by
    simpa only [gDiff, hstripEq] using hgOrderStrip
  have hgDiffBound : EssentiallyBoundedOn volume D gDiff := by
    change MemLp gDiff ⊤ (volume.restrict D)
    change MemLp g₁ ⊤ (volume.restrict D) at hgBound₁
    change MemLp g₂ ⊤ (volume.restrict D) at hgBound₂
    exact hgBound₁.sub hgBound₂
  have hβineq : ∀ a : {a : ℝ // 0 < a},
      let β := positivePartRegularizer Real.smoothTransition a
      ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ → tsupport ψ ⊆ D →
        (∀ z, 0 ≤ ψ z) →
        GibbsWeightedParabolicTestPairing .forward D U γ ε
            (fun z => β (w z)) ψ ≤
          ∫ z in D, ((gDiff z - κ z.2 * w z) * deriv β (w z)) * ψ z
            ∂(volume.prod (GKEK.gibbs U ε)) := by
    intro a β ψ hψ hψD hψ0
    have hβsmooth : ContDiff ℝ ∞ β := by
      simpa [β] using comparisonRegularizerSmooth a
    rcases pdeKineticEvolutionComparisonRegularizer a with
      ⟨_, _, _, hβ', hβ''⟩
    have hβ'nonneg : ∀ x, 0 ≤ deriv β x := by
      simpa [β] using fun x => (hβ' x).1
    have hβ''nonneg : ∀ x, 0 ≤ deriv (deriv β) x := by
      simpa [β] using fun x => (hβ'' x).1
    let K : Set (ℝ × Phase d) := tsupport ψ
    have hK : IsCompact K := hψ.2
    have hKsub : K ⊆ D := by simpa [K] using hψD
    obtain ⟨v, s, M, hM, hv, hvw, hsr⟩ :=
      comparisonSmoothApproximants U γ ε hγ hε hLip D w r
        (fun z => G₁ z - G₂ z) hw hr hgrad hlinear K hK hKsub
    have hconvex := comparisonConvexLimits U γ ε hγ hε hLip D hD w r hw hr
      v s M β hβsmooth hβ'nonneg hβ''nonneg ψ hψ (by simpa [D] using hψD) hψ0 hv hvw hsr
    simpa [gDiff, r] using hconvex
  have hpositive := comparisonPositivePartTest U γ ε hγ hε hLip D hD w gDiff κ
    hw hgDiffBound hκBound hgDiffNonpos hκnonneg hβineq
  let v : ℝ × Phase d → ℝ := fun z => max (w z) 0 ^ 2
  have hv : EssentiallyBoundedOn volume D v := by
    simpa [v] using hpositive.1
  have hpositiveWeak : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ D → (∀ z, 0 ≤ ψ z) →
      GibbsWeightedParabolicTestPairing .forward D U γ ε v ψ ≤ 0 := by
    simpa [v] using hpositive.2
  let E : ℝ → ℝ := fun t => ∫ x, max (uDiff t x) 0 ^ 2 ∂GKEK.gibbs U ε
  have hEcont : ContinuousOn E (Icc 0 T) := by
    have h := comparisonSliceEnergy (GKEK.gibbs U ε) T uDiff
      (by
        intro t ht
        exact pdeKineticEvolutionComparisonDifferenceSliceMemLp U γ ε T
          f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂ t ht)
      (by
        intro t ht
        exact pdeKineticEvolutionComparisonPositivePartL2Continuous U γ ε T
          f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂ t ht)
    simpa [E] using h
  have hweakTime : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Ioo 0 T →
      (∀ t, 0 ≤ η t) → 0 ≤ ∫ t, deriv η t * E t := by
    intro η hη hηT hη0
    have hremove := comparisonRemoveCutoff hd U γ ε T hγ hε hT hLip hU0 hConf
      (pdeKineticEvolutionComparisonGibbsFinite U ε hε hLip hConf) v hv η hη hηT
      (fun R hR => by
        simpa using comparisonHamiltonianTest hd U γ ε T hγ hε hT hLip hU0 hConf
          v hv hpositiveWeak η hη hηT hη0 R (by linarith))
    simpa [E, v, w, uDiff, D] using hremove
  have hmono := comparisonTimeMonotonicity T hT E hEcont hweakTime
  have hE0 : E 0 = 0 := by
    simpa [E, uDiff] using
      pdeKineticEvolutionComparisonInitialPositivePartEnergy U γ ε T
        f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂ hf
  intro t ht
  have hEtle : E t ≤ E 0 := by
    have h0 : (0 : ℝ) ∈ Icc 0 T := by simp [Icc, le_of_lt hT]
    have horder := hmono h0 ht ht.1
    linarith
  have hEtNonneg : 0 ≤ E t := integral_nonneg fun x => sq_nonneg (max (uDiff t x) 0)
  have hEt : E t = 0 := by linarith
  have hdiff : MemLp (uDiff t) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    pdeKineticEvolutionComparisonDifferenceSliceMemLp U γ ε T
      f₁ f₂ g₁ g₂ κ u₁ u₂ hu₁ hu₂ t ht
  have hpmeas : AEStronglyMeasurable (fun x => max (uDiff t x) 0)
      (GKEK.gibbs U ε) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hdiff.aestronglyMeasurable
  have hp : MemLp (fun x => max (uDiff t x) 0) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := by
    apply hdiff.of_le hpmeas
    filter_upwards [] with x
    change ‖max (uDiff t x) 0‖ ≤ ‖uDiff t x‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : 0 ≤ uDiff t x
    · rw [max_eq_left hx]
    · rw [max_eq_right (le_of_not_ge hx)]
      simp
  have hpsqInt : Integrable (fun x => max (uDiff t x) 0 ^ 2) (GKEK.gibbs U ε) :=
    hp.integrable_sq
  have hpsqNonneg : 0 ≤ᵐ[GKEK.gibbs U ε] fun x => max (uDiff t x) 0 ^ 2 :=
    ae_of_all _ fun x => sq_nonneg _
  have hpsqZero : (fun x => max (uDiff t x) 0 ^ 2) =ᵐ[GKEK.gibbs U ε] 0 := by
    apply (integral_eq_zero_iff_of_nonneg_ae hpsqNonneg hpsqInt).mp
    simpa [E, uDiff] using hEt
  filter_upwards [hpsqZero] with x hx
  have hx0 : max (uDiff t x) 0 ^ 2 = 0 := by simpa using hx
  have hmax : max (uDiff t x) 0 = 0 := by
    have hpnonneg : 0 ≤ max (uDiff t x) 0 := le_max_right _ _
    nlinarith [sq_nonneg (max (uDiff t x) 0)]
  have hle : uDiff t x ≤ 0 := (max_eq_right_iff).mp hmax
  exact sub_nonpos.mp (by simpa [uDiff] using hle)

end GKEK.Internal.Cauchy
