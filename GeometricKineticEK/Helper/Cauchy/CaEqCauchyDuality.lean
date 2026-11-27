/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBoundsAdmissibleTest
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Forward-adjoint evolution duality -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private def cauchyDualityCutoffProfile (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (s - 1)

private theorem cauchyDualityCutoffProfileData :
    ContDiff ℝ ∞ cauchyDualityCutoffProfile ∧
      Antitone cauchyDualityCutoffProfile ∧
      (∀ s, 0 ≤ s → 0 ≤ cauchyDualityCutoffProfile s ∧
        cauchyDualityCutoffProfile s ≤ 1) ∧
      (∀ s, s ∈ Icc (0 : ℝ) 1 → cauchyDualityCutoffProfile s = 1) ∧
      (∀ s, 2 ≤ s → cauchyDualityCutoffProfile s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  · intro a b hab
    dsimp [cauchyDualityCutoffProfile]
    have h := Real.smoothTransition.monotone (sub_le_sub_right hab 1)
    linarith
  · intro s hs
    dsimp [cauchyDualityCutoffProfile]
    constructor <;> linarith [Real.smoothTransition.le_one (s - 1),
      Real.smoothTransition.nonneg (s - 1)]
  · intro s hs
    dsimp [cauchyDualityCutoffProfile]
    rw [Real.smoothTransition.zero_of_nonpos]
    · ring
    · linarith [hs.2]
  · intro s hs
    dsimp [cauchyDualityCutoffProfile]
    rw [Real.smoothTransition.one_of_one_le]
    · ring
    · linarith

/-- For equation (ca:eq:cauchy-duality), choose a smooth, compactly supported, symmetric probability
density on phase space. -/
theorem cauchyDualityConfigurationMollifier {d : ℕ} :
    ∃ ϑ : Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1 := by
  let b : ContDiffBump (0 : Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : Pos d → ℝ := b.normed volume
  have hts : tsupport ϑ = Metric.closedBall (0 : Pos d) 1 := by
    rw [show ϑ = b.normed volume by rfl, ContDiffBump.tsupport_normed_eq]
  refine ⟨ϑ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffBump.contDiff_normed b
  · exact ContDiffBump.hasCompactSupport_normed b
  · intro q
    exact ContDiffBump.nonneg_normed b q
  · intro q
    exact ContDiffBump.normed_neg b q
  · rw [hts]
  · exact ContDiffBump.integral_normed b

private def cauchyDualityLpPath {d : ℕ} (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ)
    (hL2 : ∀ t, t ∈ Icc 0 T → MemLp (u t) (2 : ℝ≥0∞) (GKEK.gibbs U ε)) :
    ℝ → Lp ℝ (2 : ℝ≥0∞) (GKEK.gibbs U ε) := fun t =>
  if ht : t ∈ Icc 0 T then (hL2 t ht).toLp (u t) else 0

private theorem cauchyDuality_lpNormSq
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : MemLp f (2 : ℝ≥0∞) μ) :
    (eLpNorm f (2 : ℝ≥0∞) μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

private theorem cauchyDuality_lpPathContinuousAt {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (u : ℝ → Phase d → ℝ)
    (hL2 : ∀ t, t ∈ Icc 0 T → MemLp (u t) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hcont : ∀ t₀, t₀ ∈ Icc 0 T →
      Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Icc 0 T] t₀) (𝓝 0))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    ContinuousWithinAt (cauchyDualityLpPath U ε T u hL2) (Icc 0 T) t₀ := by
  let V := cauchyDualityLpPath U ε T u hL2
  have hroot := (Real.continuous_sqrt.tendsto 0).comp (hcont t₀ ht₀)
  have hnorm : Tendsto
      (fun t => (eLpNorm (u t - u t₀) (2 : ℝ≥0∞)
        (GKEK.gibbs U ε)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
    have hae : ∀ t, t ∈ Icc 0 T →
        (eLpNorm (u t - u t₀) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal =
          Real.sqrt (∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε) := by
      intro t ht
      exact cauchyDuality_lpNormSq _ _ ((hL2 t ht).sub (hL2 t₀ ht₀))
    have hEq : (fun t => (eLpNorm (u t - u t₀) (2 : ℝ≥0∞)
        (GKEK.gibbs U ε)).toReal) =ᶠ[𝓝[Icc 0 T] t₀]
        (fun t => Real.sqrt (∫ x, (u t x - u t₀ x) ^ 2
          ∂GKEK.gibbs U ε)) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hae t ht
    have hroot' : Tendsto
        (fun t => Real.sqrt (∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε))
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using hroot
    exact Filter.Tendsto.congr' hEq.symm hroot'
  change Tendsto V (𝓝[Icc 0 T] t₀) (𝓝 (V t₀))
  rw [tendsto_iff_dist_tendsto_zero]
  have hdist : ∀ t, t ∈ Icc 0 T →
      dist (V t) (V t₀) =
        (eLpNorm (u t - u t₀) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal := by
    intro t ht
    simp only [V, cauchyDualityLpPath, dite_eq_left ht, dite_eq_left ht₀, Lp.dist_def]
    have hcoe : (fun x => ((hL2 t ht).toLp (u t) x -
        (hL2 t₀ ht₀).toLp (u t₀) x)) =ᵐ[GKEK.gibbs U ε]
        (fun x => u t x - u t₀ x) := by
      filter_upwards [(hL2 t ht).coeFn_toLp, (hL2 t₀ ht₀).coeFn_toLp] with x hx hx₀
      rw [hx, hx₀]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae hcoe)
  apply Filter.Tendsto.congr' ?_ hnorm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (hdist t ht).symm

private theorem cauchyDuality_lpPairing_eq {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ)
    (u v : ℝ → Phase d → ℝ)
    (hL2u : ∀ t, t ∈ Icc 0 T → MemLp (u t) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hL2v : ∀ t, t ∈ Icc 0 T → MemLp (v t) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (t₁ t₂ : ℝ) (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) :
    ∫ x, u t₁ x * v t₂ x ∂GKEK.gibbs U ε =
      inner ℝ (cauchyDualityLpPath U ε T u hL2u t₁)
        (cauchyDualityLpPath U ε T v hL2v t₂) := by
  simp only [cauchyDualityLpPath, dite_eq_left ht₁, dite_eq_left ht₂]
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hL2u t₁ ht₁).coeFn_toLp, (hL2v t₂ ht₂).coeFn_toLp] with x hx hy
  rw [hx, hy]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private theorem cauchyDualityEndpointProducts {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u uStar : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (t : ℝ) (ht : 0 < t) (htT : t ≤ T) :
    Tendsto (fun s => ∫ x, u (t - s) x * uStar s x ∂GKEK.gibbs U ε)
      (𝓝[Icc 0 (t / 2)] 0)
      (𝓝 (∫ x, u t x * fStar x ∂GKEK.gibbs U ε)) ∧
    Tendsto (fun s => ∫ x, u s x * uStar (t - s) x ∂GKEK.gibbs U ε)
      (𝓝[Icc 0 (t / 2)] 0)
      (𝓝 (∫ x, f x * uStar t x ∂GKEK.gibbs U ε)) := by
  let hL2u : ∀ r, r ∈ Icc 0 T → MemLp (u r) (2 : ℝ≥0∞) (GKEK.gibbs U ε) :=
    hu.slice_L2
  let hL2Star : ∀ r, r ∈ Icc 0 T →
      MemLp (uStar r) (2 : ℝ≥0∞) (GKEK.gibbs U ε) := huStar.slice_L2
  let V := cauchyDualityLpPath U ε T u hL2u
  let VStar := cauchyDualityLpPath U ε T uStar hL2Star
  have hV (r : ℝ) (hr : r ∈ Icc 0 T) :=
    cauchyDuality_lpPathContinuousAt U ε T u hL2u hu.cont_L2 (t₀ := r) hr
  have hVStar (r : ℝ) (hr : r ∈ Icc 0 T) :=
    cauchyDuality_lpPathContinuousAt U ε T uStar hL2Star huStar.cont_L2 (t₀ := r) hr
  have htime : Tendsto (fun s : ℝ => t - s) (𝓝 0) (𝓝 t) := by
    have hcont : ContinuousAt (fun s : ℝ => t - s) 0 := by fun_prop
    simpa using hcont.tendsto
  have htime' : Tendsto (fun s : ℝ => t - s)
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 t) := by
    exact htime.mono_left nhdsWithin_le_nhds
  have htimeWithin : ∀ s ∈ Icc 0 (t / 2), t - s ∈ Icc 0 T := by
    intro s hs
    rcases hs with ⟨hs0, hsUpper⟩
    exact ⟨by nlinarith, (sub_le_self t hs0).trans htT⟩
  have htimeEventually : ∀ᶠ s in 𝓝[Icc 0 (t / 2)] 0, t - s ∈ Icc 0 T := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact htimeWithin s hs
  have htimeTarget : Tendsto (fun s : ℝ => t - s)
      (𝓝[Icc 0 (t / 2)] 0) (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.2 ⟨htime', htimeEventually⟩
  have hself : Tendsto (fun s : ℝ => s)
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 0) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hselfWithin : ∀ s ∈ Icc 0 (t / 2), s ∈ Icc 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans (by linarith [htT])⟩
  have hselfEventually : ∀ᶠ s in 𝓝[Icc 0 (t / 2)] 0, s ∈ Icc 0 T := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hselfWithin s hs
  have hselfTarget : Tendsto (fun s : ℝ => s)
      (𝓝[Icc 0 (t / 2)] 0) (𝓝[Icc 0 T] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hself, hselfEventually⟩
  have hfirstLp : Tendsto (fun s => V (t - s))
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (V t)) :=
    (hV t ⟨le_of_lt ht, htT⟩).tendsto.comp htimeTarget
  have hsecondLp : Tendsto (fun s => VStar s)
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (VStar 0)) :=
    (hVStar 0 ⟨le_rfl, le_of_lt (lt_of_lt_of_le ht htT)⟩).tendsto.comp hselfTarget
  have hinnerCont : Continuous (fun p :
      Lp ℝ (2 : ℝ≥0∞) (GKEK.gibbs U ε) × Lp ℝ (2 : ℝ≥0∞) (GKEK.gibbs U ε) =>
        inner ℝ p.1 p.2) := continuous_inner
  have hfirstInner : Tendsto (fun s => inner ℝ (V (t-s)) (VStar s))
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (inner ℝ (V t) (VStar 0))) := by
    have hp := hfirstLp.prodMk_nhds hsecondLp
    have h := (hinnerCont.tendsto (V t, VStar 0)).comp hp
    change Tendsto (fun s => inner ℝ (V (t-s)) (VStar s))
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (inner ℝ (V t) (VStar 0))) at h
    exact h
  have hsecondLpLeft : Tendsto (fun s => V s)
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (V 0)) :=
    (hV 0 ⟨le_rfl, le_of_lt (lt_of_lt_of_le ht htT)⟩).tendsto.comp hselfTarget
  have hsecondLpRight : Tendsto (fun s => VStar (t-s))
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (VStar t)) :=
    (hVStar t ⟨le_of_lt ht, htT⟩).tendsto.comp htimeTarget
  have hsecondInner : Tendsto (fun s => inner ℝ (V s) (VStar (t-s)))
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (inner ℝ (V 0) (VStar t))) := by
    have hp := hsecondLpLeft.prodMk_nhds hsecondLpRight
    have h := (hinnerCont.tendsto (V 0, VStar t)).comp hp
    change Tendsto (fun s => inner ℝ (V s) (VStar (t-s)))
      (𝓝[Icc 0 (t / 2)] 0) (𝓝 (inner ℝ (V 0) (VStar t))) at h
    exact h
  have hfirstEq : (fun s => ∫ x, u (t-s) x * uStar s x ∂GKEK.gibbs U ε) =ᶠ[
      𝓝[Icc 0 (t / 2)] 0] (fun s => inner ℝ (V (t-s)) (VStar s)) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : t - s ∈ Icc 0 T := htimeWithin s hs
    have hs2 : s ∈ Icc 0 T := hselfWithin s hs
    exact cauchyDuality_lpPairing_eq U ε T u uStar hL2u hL2Star
      (t-s) s hs1 hs2
  have hsecondEq : (fun s => ∫ x, u s x * uStar (t-s) x ∂GKEK.gibbs U ε) =ᶠ[
      𝓝[Icc 0 (t / 2)] 0] (fun s => inner ℝ (V s) (VStar (t-s))) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s ∈ Icc 0 T := hselfWithin s hs
    have hs2 : t - s ∈ Icc 0 T := htimeWithin s hs
    exact cauchyDuality_lpPairing_eq U ε T u uStar hL2u hL2Star s (t-s) hs1 hs2
  have hfirstAt : inner ℝ (V t) (VStar 0) =
      ∫ x, u t x * fStar x ∂GKEK.gibbs U ε := by
    rw [(cauchyDuality_lpPairing_eq U ε T u uStar hL2u hL2Star t 0
      ⟨le_of_lt ht, htT⟩ ⟨le_rfl, by linarith [htT]⟩).symm]
    apply integral_congr_ae
    filter_upwards [huStar.initial] with x hx
    rw [hx]
  have hsecondAt : inner ℝ (V 0) (VStar t) =
      ∫ x, f x * uStar t x ∂GKEK.gibbs U ε := by
    rw [(cauchyDuality_lpPairing_eq U ε T u uStar hL2u hL2Star 0 t
      ⟨le_rfl, by linarith [htT]⟩ ⟨le_of_lt ht, htT⟩).symm]
    apply integral_congr_ae
    filter_upwards [hu.initial] with x hx
    rw [hx]
  constructor
  · have h := Filter.Tendsto.congr' hfirstEq.symm hfirstInner
    simpa only [hfirstAt] using h
  · have h := Filter.Tendsto.congr' hsecondEq.symm hsecondInner
    simpa only [hsecondAt] using h

private theorem cauchyDualityUniformWeightedIntegralLimit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a : α → ℝ) (ha : Integrable a μ)
    (v : ℕ → α → ℝ) (w : α → ℝ)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hwb : ∀ᵐ x ∂μ, |w x| ≤ 1)
    (huniform : UniformlyConverges v w) :
    Tendsto (fun n => ∫ x, a x * v n x ∂μ) atTop
      (𝓝 (∫ x, a x * w x ∂μ)) := by
  have hmeas : ∀ n, AEStronglyMeasurable (fun x => a x * v n x) μ :=
    fun n => ha.aestronglyMeasurable.mul (hv n)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖a x * v n x‖ ≤ 2 * |a x| := by
    filter_upwards [huniform 1 (by norm_num : (0 : ℝ) < 1)] with n hn
    filter_upwards [hwb] with x hx
    have hvx : |v n x| ≤ 2 := by
      have htriangle := abs_add_le (v n x - w x) (w x)
      have heq : v n x = (v n x - w x) + w x := by ring
      rw [heq]
      calc
        |(v n x - w x) + w x| ≤ |v n x - w x| + |w x| := htriangle
        _ ≤ 1 + 1 := add_le_add (le_of_lt (hn x)) hx
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |a x| * |v n x| ≤ |a x| * 2 := mul_le_mul_of_nonneg_left hvx (abs_nonneg _)
      _ = 2 * |a x| := by ring
  have hpoint : ∀ᵐ x ∂μ,
      Tendsto (fun n => a x * v n x) atTop (𝓝 (a x * w x)) := by
    filter_upwards [] with x
    have hvx : Tendsto (fun n => v n x) atTop (𝓝 (w x)) := by
      apply Metric.tendsto_nhds.2
      intro δ hδ
      filter_upwards [huniform δ hδ] with n hn
      simpa [Real.dist_eq] using hn x
    exact tendsto_const_nhds.mul hvx
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => 2 * |a x|)
    (Filter.Eventually.of_forall hmeas) hbound (ha.norm.const_mul 2) hpoint

private theorem cauchyDualityGibbsLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ volume := by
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

private theorem cauchyDualityCutoffMomentumGradientFormula {d : ℕ}
    (χ₀ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ₀)
    (U : Pos d → ℝ) (R : ℝ) (hR : 0 < R) (x : Phase d) :
    GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0, x) =
      (deriv χ₀ (GKEK.ham U x / R) / R) • x.p := by
  change gradient (fun p : Pos d =>
    χ₀ ((U x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
  let g : Pos d → ℝ := fun p => (U x.q + ‖p‖ ^ 2 / 2) / R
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

private def cauchyDualityPhasePDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

private theorem cauchyDualityMomentumPartialLineDeriv {d : ℕ}
    (ψ : Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial ψ i x =
      lineDeriv ℝ ψ x (cauchyDualityPhasePDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => ψ (Phase.mk x.q p)
  have hp : ContDiff ℝ ∞ pslice := by
    let L : Pos d →ₗ[ℝ] Phase d :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (Pos d) (Pos d))
    let f : Pos d → Phase d := fun p => Phase.mk x.q p
    have hmap (p : Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) =
        WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    have hcont : Continuous (A : Pos d → Phase d) :=
      A.continuous_of_finiteDimensional
    let Ac : Pos d →ᴬ[ℝ] Phase d := ⟨A, hcont⟩
    have hA : ContDiff ℝ ∞ (A : Pos d → Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hψ.comp hA
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hp.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseCoord (t : ℝ) :
      Phase.mk x.q (x.p + t • e) = x + t • cauchyDualityPhasePDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [e, cauchyDualityPhasePDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      (fun t : ℝ => ψ (x + t • cauchyDualityPhasePDirection i)) := by
    funext t
    exact congrArg ψ (hphaseCoord t)
  rw [GKEK.phaseMomentumPartial]
  change fderiv ℝ pslice x.p e = lineDeriv ℝ ψ x (cauchyDualityPhasePDirection i)
  rw [lineDeriv, ← hfun]
  exact hcoord.deriv.symm

private theorem cauchyDualityGradPCoordFDeriv {d : ℕ} (ψ : Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) (i : Fin d) (x : Phase d) :
    GKEK.gradP (fun z => ψ z.2) (0,x) i =
      fderiv ℝ ψ x (cauchyDualityPhasePDirection i) := by
  change gradient (fun p : Pos d => ψ (Phase.mk x.q p)) x.p i = _
  calc
    gradient (fun p : Pos d => ψ (Phase.mk x.q p)) x.p i =
        inner ℝ (gradient (fun p : Pos d => ψ (Phase.mk x.q p)) x.p)
          (EuclideanSpace.single i 1) := by
          rw [EuclideanSpace.inner_single_right]
          simp
    _ = fderiv ℝ (fun p : Pos d => ψ (Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) := inner_gradient_left
    _ = GKEK.phaseMomentumPartial ψ i x := rfl
    _ = lineDeriv ℝ ψ x (cauchyDualityPhasePDirection i) :=
      cauchyDualityMomentumPartialLineDeriv ψ hψ.1 i x
    _ = fderiv ℝ ψ x (cauchyDualityPhasePDirection i) :=
      (hψ.1.differentiable (by norm_num)).differentiableAt.lineDeriv_eq_fderiv

private theorem cauchyDualityGradPContinuous {d : ℕ} (ψ : Phase d → ℝ)
    (hψ : GKEK.IsPhaseTest ψ) :
    Continuous (fun x : Phase d => GKEK.gradP (fun z => ψ z.2) (0,x)) := by
  have hc (i : Fin d) : Continuous (fun x : Phase d =>
      GKEK.gradP (fun z => ψ z.2) (0,x) i) := by
    have heq : (fun x : Phase d => GKEK.gradP (fun z => ψ z.2) (0,x) i) =
        fun x => fderiv ℝ ψ x (cauchyDualityPhasePDirection i) := by
      funext x
      exact cauchyDualityGradPCoordFDeriv ψ hψ i x
    rw [heq]
    exact (hψ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hpi : Continuous (fun x : Phase d =>
      fun i : Fin d => GKEK.gradP (fun z => ψ z.2) (0,x) i) := continuous_pi hc
  have heq : (fun x : Phase d => GKEK.gradP (fun z => ψ z.2) (0,x)) =
      fun x => WithLp.toLp 2 (fun i : Fin d =>
        GKEK.gradP (fun z => ψ z.2) (0,x) i) := by
    funext x
    apply WithLp.ofLp_injective
    rfl
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp hpi

private theorem cauchyDualityUniformInnerIntegralLimit
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure α} (F : α → E)
    (hFmeas : AEStronglyMeasurable F μ)
    (hFnorm : Integrable (fun x => ‖F x‖) μ)
    (v : ℕ → α → E) (w : α → E)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (C : ℝ) (hwb : ∀ᵐ x ∂μ, ‖w x‖ ≤ C)
    (huniform : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ x, ‖v n x - w x‖ < η) :
    Tendsto (fun n => ∫ x, inner ℝ (F x) (v n x) ∂μ) atTop
      (𝓝 (∫ x, inner ℝ (F x) (w x) ∂μ)) := by
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun x => inner ℝ (F x) (v n x)) μ := by
    intro n
    exact hFmeas.inner (hv n)
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ,
      ‖inner ℝ (F x) (v n x)‖ ≤ (C + 1) * ‖F x‖ := by
    filter_upwards [huniform 1 (by norm_num : (0 : ℝ) < 1)] with n hn
    filter_upwards [hwb] with x hx
    have hvx : ‖v n x‖ ≤ C + 1 := by
      calc
        ‖v n x‖ = ‖(v n x - w x) + w x‖ := by congr 1; abel
        _ ≤ ‖v n x - w x‖ + ‖w x‖ := norm_add_le _ _
        _ ≤ 1 + C := add_le_add (le_of_lt (hn x)) hx
        _ = C + 1 := by ring
    calc
      ‖inner ℝ (F x) (v n x)‖ ≤ ‖F x‖ * ‖v n x‖ := norm_inner_le_norm _ _
      _ ≤ ‖F x‖ * (C + 1) := mul_le_mul_of_nonneg_left hvx (norm_nonneg _)
      _ = (C + 1) * ‖F x‖ := by ring
  have hpoint : ∀ᵐ x ∂μ, Tendsto
      (fun n => inner ℝ (F x) (v n x)) atTop (𝓝 (inner ℝ (F x) (w x))) := by
    filter_upwards [] with x
    have hvx : Tendsto (fun n => v n x) atTop (𝓝 (w x)) := by
      apply Metric.tendsto_nhds.2
      intro η hη
      filter_upwards [huniform η hη] with n hn
      simpa [dist_eq_norm] using hn x
    have hp : Tendsto (fun n => (F x, v n x)) atTop (𝓝 (F x, w x)) :=
      tendsto_const_nhds.prodMk_nhds hvx
    exact (continuous_inner.tendsto (F x, w x)).comp hp
  exact tendsto_integral_filter_of_dominated_convergence
    (bound := fun x => (C + 1) * ‖F x‖)
    (Filter.Eventually.of_forall hmeas) hbound (hFnorm.const_mul (C + 1)) hpoint

private theorem cauchyDualityProductSndLpNorm
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace E] [ContinuousENorm E]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (f : β → E) (hf : AEStronglyMeasurable f ν) :
    eLpNorm (fun z : α × β => f z.2) 2 (μ.prod ν) =
      (μ Set.univ) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 ν := by
  have hp : MeasurePreserving Prod.snd (μ.prod ν) ((μ Set.univ) • ν) := by
    refine ⟨measurable_snd, ?_⟩
    rw [Measure.map_snd_prod]
  have hf' : AEStronglyMeasurable f ((μ Set.univ) • ν) := hf.smul_measure _
  change eLpNorm (f ∘ Prod.snd) 2 (μ.prod ν) = _
  rw [eLpNorm_comp_measurePreserving hf' hp,
    eLpNorm_smul_measure_of_ne_zero_of_ne_top
      (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]
  rfl

private theorem cauchyDualityL2PairingLimit
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (a : α → ℝ) (ha : MemLp a 2 μ)
    (v : ℕ → α → ℝ) (hv : ∀ᶠ n in atTop, MemLp (v n) 2 μ)
    (hnorm : Tendsto (fun n => (eLpNorm (v n) 2 μ).toReal) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, a x * v n x ∂μ) atTop (𝓝 0) := by
  have hprodNorm : Tendsto (fun n =>
      (eLpNorm a 2 μ).toReal * (eLpNorm (v n) 2 μ).toReal) atTop (𝓝 0) :=
    by simpa using (tendsto_const_nhds.mul hnorm)
  apply Metric.tendsto_nhds.2
  intro δ hδ
  filter_upwards [hprodNorm.eventually (Iio_mem_nhds hδ), hv] with n hn hnmem
  have hmul : MemLp (fun x => a x * v n x) 1 μ := by
    exact MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) ha hnmem
  have hint : Integrable (fun x => a x * v n x) μ :=
    memLp_one_iff_integrable.mp hmul
  have hholder : ∫ x, ‖a x‖ * ‖v n x‖ ∂μ ≤
      (eLpNorm a 2 μ).toReal * (eLpNorm (v n) 2 μ).toReal := by
    have ha' : MemLp a (ENNReal.ofReal (2 : ℝ)) μ := by simpa using ha
    have hv' : MemLp (v n) (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hnmem
    have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha' hv'
    have haEq : (∫ x, ‖a x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        (eLpNorm a 2 μ).toReal := by
      simpa [Real.norm_eq_abs, Real.sqrt_eq_rpow] using
        (cauchyDuality_lpNormSq μ a ha).symm
    have hvEq : (∫ x, ‖v n x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) =
        (eLpNorm (v n) 2 μ).toReal := by
      simpa [Real.norm_eq_abs, Real.sqrt_eq_rpow] using
        (cauchyDuality_lpNormSq μ (v n) hnmem).symm
    rw [haEq, hvEq] at h
    exact h
  have hnormInt : ‖∫ x, a x * v n x ∂μ‖ ≤
      (eLpNorm a 2 μ).toReal * (eLpNorm (v n) 2 μ).toReal := by
    calc
      _ ≤ ∫ x, ‖a x * v n x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖a x‖ * ‖v n x‖ ∂μ := by
        congr 1
        funext x
        rw [norm_mul]
      _ ≤ _ := hholder
  have habs : |∫ x, a x * v n x ∂μ| ≤
      (eLpNorm a 2 μ).toReal * (eLpNorm (v n) 2 μ).toReal := by
    simpa [Real.norm_eq_abs] using hnormInt
  calc
    dist (∫ x, a x * v n x ∂μ) 0 =
        |∫ x, a x * v n x ∂μ| := by simp
    _ ≤ _ := habs
    _ < δ := hn

set_option maxHeartbeats 400000 in
-- The fixed-cutoff argument combines several product-measure L² constructions;
-- 400000 heartbeats lets Lean elaborate that combined integrability argument.
private theorem cauchyDualityFixedCutoffIdentity {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u uStar : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (R : ℝ) (hR : 1 ≤ R) (s t : ℝ) (hs : 0 < s) (hst : 2 * s < t)
    (ht : t ≤ T) :
    ∫ x, GKEK.hamiltonianCutoff cauchyDualityCutoffProfile U R x *
      (u (t-s) x * uStar s x - u s x * uStar (t-s) x) ∂GKEK.gibbs U ε =
      ∫ τ in Ioo s (t-s), ∫ x,
        GKEK.hamiltonianCutoff cauchyDualityCutoffProfile U R x *
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume -
      γ * ε * ∫ τ in Ioo s (t-s), ∫ x,
        inner ℝ (uStar (t-τ) x • (Classical.choose hu.graph) (τ,x) -
          u τ x • (Classical.choose huStar.graph) (t-τ,x))
          (GKEK.gradP (fun z =>
            GKEK.hamiltonianCutoff cauchyDualityCutoffProfile U R z.2) (0,x))
          ∂GKEK.gibbs U ε ∂volume := by
  classical
  rcases cauchyDualityCutoffProfileData with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  obtain ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, _hϑsupport, hϑmass⟩ :=
    cauchyDualityConfigurationMollifier (d := d)
  let χ₀ := cauchyDualityCutoffProfile
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χR : Phase d → ℝ := fun x => GKEK.hamiltonianCutoff χ₀ U R x
  let χRj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  have hApprox := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf
    χ₀ hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R (lt_of_lt_of_le zero_lt_one hR)
  dsimp only [χR, χRj, Uj] at hApprox
  rcases hApprox with ⟨K, hK, hKU, hKj, _hvalue, hχuniform, hgraduniform,
    htransportZero, _htransportFormula, htransportL2, _htransportPair,
    _hprofileMono, _hprofileLimit⟩
  let G : ℝ × Phase d → Pos d := Classical.choose hu.graph
  let GStar : ℝ × Phase d → Pos d := Classical.choose huStar.graph
  have hGdata := Classical.choose_spec hu.graph
  have hGStarData := Classical.choose_spec huStar.graph
  rcases hGdata with ⟨_huMem, hGmem, hGweak⟩
  rcases hGStarData with ⟨_huStarMem, hGStarMem, hGStarweak⟩
  have hlocalized (j : ℕ) := dualityReversedTimeCutoff hd U γ ε T hγ hε hT
    hLip hU0 hConf f fStar g gStar κ u uStar G GStar hGweak hGStarweak
    hu huStar (χRj j) (hKj j).2 s t hs hst ht
  letI cauchyDualityWindowGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hwindowOpen : Ioo s (t-s) ⊆ Ioo (0 : ℝ) T := by
    intro τ hτ
    rcases dualityReversedTimeCutoff_intervalBounds hs hst ht with
      ⟨_, hrStrip, _⟩
    exact ⟨lt_trans hs hτ.1, lt_trans hτ.2 hrStrip.2⟩
  have hνWindow : volume.restrict (Ioo s (t-s)) ≤ volume.restrict (Ioo (0 : ℝ) T) :=
    Measure.restrict_mono_set (μ := volume) hwindowOpen
  have hGmemWindow : MemLp G 2
      ((volume.restrict (Ioo s (t-s))).prod (GKEK.gibbs U ε)) := by
    exact hGmem.mono_measure (Measure.prod_mono hνWindow le_rfl)
  have hGStarMemWindow : MemLp GStar 2
      ((volume.restrict (Ioo s (t-s))).prod (GKEK.gibbs U ε)) := by
    exact hGStarMem.mono_measure (Measure.prod_mono hνWindow le_rfl)
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  letI cauchyDualityWindowGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hmass
  letI cauchyDualityWindowTimeFinite : IsFiniteMeasure (volume.restrict (Ioo s (t-s))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  let μW : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo s (t-s))).prod (GKEK.gibbs U ε)
  have hprodIcc : (volume.restrict (Icc 0 T)).prod volume =
      volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d))) (Icc 0 T) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (Phase d)] using h
  have hprodIoo : (volume.restrict (Ioo (0:ℝ) T)).prod volume =
      volume.restrict (Ioo (0:ℝ) T ×ˢ (Set.univ : Set (Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d))) (Ioo (0:ℝ) T) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (Phase d)] using h
  have hUmem : MemLp (Function.uncurry u) ⊤ μW := by
    have hbase : MemLp (Function.uncurry u) ⊤
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have h' := hu.bounded
      change MemLp (Function.uncurry u) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIcc] using h'
    have hνIcc : volume.restrict (Ioo s (t-s)) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono_set (μ := volume) (by
        rintro τ ⟨hτs, hτr⟩
        have hsr : s < t-s := by linarith [hst]
        exact ⟨le_trans (le_of_lt hs) (le_of_lt hτs), by
          linarith [hτr, ht, hst, hs]⟩)
    exact hbase.mono_measure (Measure.prod_mono hνIcc
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hUStarMem : MemLp (Function.uncurry uStar) ⊤ μW := by
    have hbase : MemLp (Function.uncurry uStar) ⊤
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have h' := huStar.bounded
      change MemLp (Function.uncurry uStar) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIcc] using h'
    have hνIcc : volume.restrict (Ioo s (t-s)) ≤ volume.restrict (Icc 0 T) :=
      Measure.restrict_mono_set (μ := volume) (by
        rintro τ ⟨hτs, hτr⟩
        have hsr : s < t-s := by linarith [hst]
        exact ⟨le_trans (le_of_lt hs) (le_of_lt hτs),
          by linarith [hτr, ht, hst, hs]⟩)
    exact hbase.mono_measure (Measure.prod_mono hνIcc
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hreflect : MeasurePreserving (fun z : ℝ × Phase d => (t-z.1,z.2)) μW μW := by
    change MeasurePreserving (Prod.map (fun τ : ℝ => t-τ) id) μW μW
    exact MeasurePreserving.prod (dualityCutoffTimeReflection s t)
      (MeasurePreserving.id (GKEK.gibbs U ε))
  have hGStarRefMem : MemLp (fun z : ℝ × Phase d => GStar (t-z.1,z.2)) 2 μW := by
    have h := hGStarMemWindow.comp_measurePreserving hreflect
    simpa only [Function.comp_def] using h
  have hUStarRefMem : MemLp (fun z : ℝ × Phase d => uStar (t-z.1) z.2) ⊤ μW := by
    have h := hUStarMem.comp_measurePreserving hreflect
    simpa only [Function.comp_def, Function.uncurry] using h
  have hdataG : MemLp g ⊤
      ((volume.restrict (Ioo (0:ℝ) T)).prod (GKEK.gibbs U ε)) := by
    have hbase : MemLp g ⊤
        ((volume.restrict (Ioo (0:ℝ) T)).prod volume) := by
      have h' : GKEK.EssentiallyBoundedOn volume
          (Ioo (0:ℝ) T ×ˢ Set.univ) g := hu.data.2.2.1
      change MemLp g ⊤
        (volume.restrict (Ioo (0:ℝ) T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIoo] using h'
    exact hbase.mono_measure (Measure.prod_mono le_rfl
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataGStar : MemLp gStar ⊤
      ((volume.restrict (Ioo (0:ℝ) T)).prod (GKEK.gibbs U ε)) := by
    have hbase : MemLp gStar ⊤
        ((volume.restrict (Ioo (0:ℝ) T)).prod volume) := by
      have h' : GKEK.EssentiallyBoundedOn volume
          (Ioo (0:ℝ) T ×ˢ Set.univ) gStar := huStar.data.2.2.1
      change MemLp gStar ⊤
        (volume.restrict (Ioo (0:ℝ) T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIoo] using h'
    exact hbase.mono_measure (Measure.prod_mono le_rfl
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataGWindow : MemLp g ⊤ μW := by
    exact hdataG.mono_measure (Measure.prod_mono hνWindow le_rfl)
  have hdataGStarWindow : MemLp gStar ⊤ μW := by
    exact hdataGStar.mono_measure (Measure.prod_mono hνWindow le_rfl)
  have hdataGStarRef : MemLp (fun z : ℝ × Phase d => gStar (t-z.1,z.2)) ⊤ μW := by
    have h := hdataGStarWindow.comp_measurePreserving hreflect
    simpa only [Function.comp_def] using h
  let sourceCoeff : ℝ × Phase d → ℝ := fun z =>
    g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2)
  let transportCoeff : ℝ × Phase d → ℝ := fun z =>
    u z.1 z.2 * uStar (t-z.1) z.2
  have hsourceCoeffMem : MemLp sourceCoeff ⊤ μW := by
    exact (MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤)
      hdataGWindow hUStarRefMem).sub
      (MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤)
        hUmem hdataGStarRef)
  have htransportCoeffMem : MemLp transportCoeff ⊤ μW := by
    exact MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤)
      hUmem hUStarRefMem
  have hsourceCoeffInt : Integrable sourceCoeff μW :=
    memLp_one_iff_integrable.mp (hsourceCoeffMem.mono_exponent (by norm_num))
  have htransportCoeffInt : Integrable transportCoeff μW :=
    memLp_one_iff_integrable.mp (htransportCoeffMem.mono_exponent (by norm_num))
  have hchiLimitBound (x : Phase d) : |χR x| ≤ 1 := by
    have hH : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hχ := hχrange (GKEK.ham U x / R)
      (div_nonneg hH (le_trans zero_le_one hR))
    change |χ₀ (GKEK.ham U x / R)| ≤ 1
    rw [abs_of_nonneg hχ.1]
    exact hχ.2
  have hchiSeqBound (j : ℕ) : ∀ x, |χRj j x| ≤ 1 := by
    intro x
    have hUj0 : ∀ q, 0 ≤ Uj j q := by
      intro q
      change 0 ≤ smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q
      rw [smoothedPotential]
      exact integral_nonneg fun y =>
        mul_nonneg (mul_nonneg (hU0 (q-y)) (by positivity)) (hϑnonneg _)
    have hvalue : χRj j x = χ₀ (GKEK.ham (Uj j) x / R) := by
      simpa [χRj, Uj] using _hvalue j x
    have hH : 0 ≤ GKEK.ham (Uj j) x := by
      rw [GKEK.ham]
      exact add_nonneg (hUj0 x.q) (by positivity)
    rw [hvalue, abs_of_nonneg (hχrange _ (div_nonneg hH (le_trans zero_le_one hR))).1]
    exact (hχrange _ (div_nonneg hH (le_trans zero_le_one hR))).2
  let sourceWeightedSeq : ℕ → ℝ × Phase d → ℝ := fun j z =>
    sourceCoeff z * χRj j z.2
  let sourceWeighted : ℝ × Phase d → ℝ := fun z => sourceCoeff z * χR z.2
  have hsourceWeightedLimit : Tendsto
      (fun j => ∫ z, sourceWeightedSeq j z ∂μW) atTop
      (𝓝 (∫ z, sourceWeighted z ∂μW)) := by
    apply cauchyDualityUniformWeightedIntegralLimit sourceCoeff hsourceCoeffInt
      (fun j z => χRj j z.2) (fun z => χR z.2)
    · intro j
      exact (hKj j).2.1.continuous.measurable.comp measurable_snd
        |>.aestronglyMeasurable
    · filter_upwards [] with z
      exact hchiLimitBound z.2
    · intro η hη
      filter_upwards [hχuniform η hη] with j hj z
      exact hj z.2
  have hGFieldMem : MemLp
      (fun z : ℝ × Phase d => uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
      2 μW := by
    exact (MemLp.smul hUStarRefMem hGmemWindow).sub
      (MemLp.smul hUmem hGStarRefMem)
  have hGFieldInt : Integrable
      (fun z : ℝ × Phase d => uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
      μW := by
    exact memLp_one_iff_integrable.mp (hGFieldMem.mono_exponent (by norm_num))
  obtain ⟨C, hC, hBounds⟩ := kineticCutoffBounds hd γ ε hγ hε χ₀
    hχsmooth hχmono hχrange hχone hχzero
  let gradLimit : ℝ × Phase d → Pos d := fun z =>
    GKEK.gradP (fun w => χR w.2) (0,z.2)
  have hgradLimitBound (z : ℝ × Phase d) :
      ‖gradLimit z‖ ≤ C * R ^ (-(1 / 2 : ℝ)) := by
    exact (hBounds U hLip hU0 hConf R hR).1 z.2
  have hlocalizedFluxLimit : Tendsto (fun j =>
      ∫ z, inner ℝ
        (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
        (GKEK.gradP (fun w => χRj j w.2) (0,z.2)) ∂μW) atTop
      (𝓝 (∫ z, inner ℝ
        (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
        (GKEK.gradP (fun w => χR w.2) (0,z.2)) ∂μW)) := by
    refine cauchyDualityUniformInnerIntegralLimit
      (fun z : ℝ × Phase d => uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
      hGFieldMem.aestronglyMeasurable hGFieldInt.norm
      (fun j z => GKEK.gradP (fun w => χRj j w.2) (0,z.2))
      (fun z => GKEK.gradP (fun w => χR w.2) (0,z.2))
      (fun j => (cauchyDualityGradPContinuous (χRj j) (hKj j).2).measurable.comp
        measurable_snd |>.aestronglyMeasurable)
      (C * R ^ (-(1 / 2 : ℝ))) ?_ ?_
    · filter_upwards [] with z
      have hgrad := hBounds U hLip hU0 hConf R hR |>.1 z.2
      exact hgrad
    · intro η hη
      simpa [χRj, Uj, χR] using hgraduniform η hη
  rcases dualityReversedTimeCutoff_intervalBounds hs hst ht with
    ⟨hsStrip, hrStrip, _⟩
  let endpointCoeff : Phase d → ℝ := fun x =>
    u (t-s) x * uStar s x - u s x * uStar (t-s) x
  have hu_tsmem := hu.slice_L2 (t-s) ⟨le_of_lt hrStrip.1, le_of_lt hrStrip.2⟩
  have hu_smem := hu.slice_L2 s ⟨le_of_lt hsStrip.1, le_of_lt hsStrip.2⟩
  have huStar_tsmem := huStar.slice_L2 (t-s)
    ⟨le_of_lt hrStrip.1, le_of_lt hrStrip.2⟩
  have huStar_smem := huStar.slice_L2 s
    ⟨le_of_lt hsStrip.1, le_of_lt hsStrip.2⟩
  have hendpointCoeffMem : MemLp endpointCoeff 1 (GKEK.gibbs U ε) := by
    exact (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
      hu_tsmem huStar_smem).sub
      (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
        hu_smem huStar_tsmem)
  have hendpointCoeffInt : Integrable endpointCoeff (GKEK.gibbs U ε) :=
    memLp_one_iff_integrable.mp hendpointCoeffMem
  have hEndpointCutoffLimit : Tendsto
      (fun j => ∫ x, χRj j x * endpointCoeff x ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χR x * endpointCoeff x ∂GKEK.gibbs U ε)) := by
    have h := cauchyDualityUniformWeightedIntegralLimit endpointCoeff hendpointCoeffInt
      χRj χR
      (fun j => ((hKj j).2.1.continuous.measurable).aestronglyMeasurable)
      (Filter.Eventually.of_forall hchiLimitBound)
      (by
        intro η hη
        simpa [χRj, Uj, χR] using hχuniform η hη)
    simpa [mul_comm] using h
  have hqcontinuous : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcontinuous : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hhamcontinuous : Continuous (GKEK.ham U) := by
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hLip.continuous.comp hqcontinuous).add
      ((continuous_norm.comp hpcontinuous).pow 2 |>.div_const 2)
  have hgradLimitFormula (x : Phase d) : gradLimit (0,x) =
      (deriv χ₀ (GKEK.ham U x / R) / R) • x.p := by
    change GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0,x) = _
    change gradient (fun p : Pos d => χ₀ ((U x.q + ‖p‖ ^ 2 / 2) / R)) x.p = _
    let g : Pos d → ℝ := fun p => (U x.q + ‖p‖ ^ 2 / 2) / R
    have hg : HasGradientAt g ((R⁻¹) • x.p) x.p := by
      have h := TauCeti.hasGradientAt_mul_norm_sq_add (R⁻¹) (U x.q / R) x.p
      convert h using 1
      · ext p
        dsimp [g]
        field_simp [ne_of_gt (lt_of_lt_of_le zero_lt_one hR)]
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
  have hgradPhaseContinuous : Continuous (fun x : Phase d => gradLimit (0,x)) := by
    have hderivχcont : Continuous (deriv χ₀) :=
      hχsmooth.continuous_deriv (n := ∞) (by norm_num)
    have hcoef : Continuous (fun x : Phase d =>
        deriv χ₀ (GKEK.ham U x / R) / R) :=
      (hderivχcont.comp (hhamcontinuous.div_const R)).div_const R
    have hEq : (fun x : Phase d => gradLimit (0,x)) = fun x =>
        (deriv χ₀ (GKEK.ham U x / R) / R) • x.p := by
      funext x
      exact hgradLimitFormula x
    rw [hEq]
    exact hcoef.smul hpcontinuous
  have hchiRcontinuous : Continuous χR := by
    change Continuous (fun x => χ₀ (GKEK.ham U x / R))
    exact hχsmooth.continuous.comp (hhamcontinuous.div_const R)
  have hsourceWeightedSeqInt (j : ℕ) : Integrable (sourceWeightedSeq j) μW := by
    have hmeas : AEStronglyMeasurable (fun z : ℝ × Phase d => χRj j z.2) μW :=
      ((hKj j).2.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    have hbound : ∀ᵐ z ∂μW, ‖χRj j z.2‖ ≤ 1 := by
      filter_upwards [] with z
      rw [Real.norm_eq_abs]
      exact hchiSeqBound j z.2
    simpa [sourceWeightedSeq] using hsourceCoeffInt.mul_bdd hmeas hbound
  have hsourceWeightedInt : Integrable sourceWeighted μW := by
    have hmeas : AEStronglyMeasurable (fun z : ℝ × Phase d => χR z.2) μW :=
      (hchiRcontinuous.measurable.comp measurable_snd).aestronglyMeasurable
    have hbound : ∀ᵐ z ∂μW, ‖χR z.2‖ ≤ 1 := by
      filter_upwards [] with z
      rw [Real.norm_eq_abs]
      exact hchiLimitBound z.2
    simpa [sourceWeighted] using hsourceCoeffInt.mul_bdd hmeas hbound
  have hsourceSeqFubini (j : ℕ) :
      (∫ τ in Ioo s (t-s), ∫ x,
        χRj j x * (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) = ∫ z, sourceWeightedSeq j z ∂μW := by
    have hInt : Integrable (Function.uncurry
        (fun τ x => sourceWeightedSeq j (τ,x))) μW := by
      change Integrable (sourceWeightedSeq j) μW
      exact hsourceWeightedSeqInt j
    have h := integral_integral (f := fun τ x => sourceWeightedSeq j (τ,x)) hInt
    simpa [sourceWeightedSeq, sourceCoeff, mul_comm, mul_left_comm, mul_assoc] using h
  have hsourceLimitFubini :
      (∫ τ in Ioo s (t-s), ∫ x,
        χR x * (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) = ∫ z, sourceWeighted z ∂μW := by
    have hInt : Integrable (Function.uncurry
        (fun τ x => sourceWeighted (τ,x))) μW := by
      change Integrable sourceWeighted μW
      exact hsourceWeightedInt
    have h := integral_integral (f := fun τ x => sourceWeighted (τ,x)) hInt
    simpa [sourceWeighted, sourceCoeff, mul_comm, mul_left_comm, mul_assoc] using h
  have hfluxSeqFubini : ∀ᶠ j in atTop, ∃ hmem : MemLp
      (fun z : ℝ × Phase d => GKEK.gradP (fun w => χRj j w.2) (0,z.2)) 2 μW,
      (∫ τ in Ioo s (t-s), ∫ x,
        inner ℝ (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun z => χRj j z.2) (0,x))
          ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, inner ℝ
          (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
          (GKEK.gradP (fun w => χRj j w.2) (0,z.2)) ∂μW := by
    filter_upwards [hgraduniform 1 (by norm_num)] with j hclose
    let gradJ : ℝ × Phase d → Pos d := fun z =>
      GKEK.gradP (fun w => χRj j w.2) (0,z.2)
    have hgradJMeas : AEStronglyMeasurable gradJ μW :=
      ((cauchyDualityGradPContinuous (χRj j) (hKj j).2).measurable.comp
        measurable_snd).aestronglyMeasurable
    have hgradJBound (z : ℝ × Phase d) :
        ‖gradJ z‖ ≤ 1 + C * R ^ (-(1 / 2 : ℝ)) := by
      have hdiff := hclose z.2
      have hlimit := hgradLimitBound z
      have hdiff' : ‖GKEK.gradP (fun w => χRj j w.2) (0,z.2) -
          GKEK.gradP (fun w => χR w.2) (0,z.2)‖ < 1 := by
        simpa using hdiff
      dsimp [gradJ, gradLimit] at ⊢
      have heq : GKEK.gradP (fun w => χRj j w.2) (0,z.2) =
          (GKEK.gradP (fun w => χRj j w.2) (0,z.2) -
            GKEK.gradP (fun w => χR w.2) (0,z.2)) +
            GKEK.gradP (fun w => χR w.2) (0,z.2) := by abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add (le_of_lt hdiff') hlimit)
    have hgradJMem : MemLp gradJ 2 μW := by
      have htop : MemLp gradJ ⊤ μW :=
        memLp_top_of_bound hgradJMeas (1 + C * R ^ (-(1 / 2 : ℝ)))
          (Filter.Eventually.of_forall hgradJBound)
      exact htop.mono_exponent (by norm_num)
    refine ⟨hgradJMem, ?_⟩
    have hfluxInt : Integrable
        (fun z => inner ℝ
          (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2)) (gradJ z)) μW := by
      exact (MeasureTheory.L2.integrable_inner (hGFieldMem.toLp _)
        (hgradJMem.toLp gradJ)).congr (by
          filter_upwards [hGFieldMem.coeFn_toLp, hgradJMem.coeFn_toLp] with z hF hV
          exact congrArg₂ (inner ℝ) hF hV)
    let fluxTest : ℝ → Phase d → ℝ := fun τ x => inner ℝ
      (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x)) (gradJ (τ,x))
    have hEq : (fun z : ℝ × Phase d => inner ℝ
        (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2)) (gradJ z)) =ᵐ[μW]
        Function.uncurry fluxTest := by
      filter_upwards [] with z
      cases z
      rfl
    have hInt : Integrable (Function.uncurry fluxTest) μW := hfluxInt.congr hEq
    have h := integral_integral (f := fluxTest) hInt
    simpa [μW, gradJ, fluxTest, Function.uncurry, Prod.eta] using h
  have hfluxLimitFubini :
      (∫ τ in Ioo s (t-s), ∫ x,
        inner ℝ (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun z => χR z.2) (0,x))
          ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, inner ℝ
          (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2)) (gradLimit z) ∂μW := by
    let gradJ : ℝ × Phase d → Pos d := fun z =>
      GKEK.gradP (fun w => χR w.2) (0,z.2)
    have hgradJMeas : AEStronglyMeasurable gradJ μW :=
      (hgradPhaseContinuous.measurable.comp measurable_snd).aestronglyMeasurable
    have hgradJBound (z : ℝ × Phase d) :
        ‖gradJ z‖ ≤ C * R ^ (-(1 / 2 : ℝ)) := hgradLimitBound z
    have hgradJMem : MemLp gradJ 2 μW := by
      have htop : MemLp gradJ ⊤ μW :=
        memLp_top_of_bound hgradJMeas (C * R ^ (-(1 / 2 : ℝ)))
          (Filter.Eventually.of_forall hgradJBound)
      exact htop.mono_exponent (by norm_num)
    have hfluxInt : Integrable
        (fun z => inner ℝ
          (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2)) (gradJ z)) μW := by
      exact (MeasureTheory.L2.integrable_inner (hGFieldMem.toLp _)
        (hgradJMem.toLp gradJ)).congr (by
          filter_upwards [hGFieldMem.coeFn_toLp, hgradJMem.coeFn_toLp] with z hF hV
          exact congrArg₂ (inner ℝ) hF hV)
    let fluxTest : ℝ → Phase d → ℝ := fun τ x => inner ℝ
      (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x)) (gradJ (τ,x))
    have hEq : (fun z : ℝ × Phase d => inner ℝ
        (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2)) (gradJ z)) =ᵐ[μW]
        Function.uncurry fluxTest := by
      filter_upwards [] with z
      cases z
      rfl
    have hInt : Integrable (Function.uncurry fluxTest) μW := hfluxInt.congr hEq
    have h := integral_integral (f := fluxTest) hInt
    simpa [μW, gradJ, gradLimit, fluxTest, Function.uncurry, Prod.eta] using h
  let transportPhaseSeq : ℕ → Phase d → ℝ := fun j x =>
    GKEK.Internal.Cauchy.hamiltonianTransport U
      (fun w => χRj j w.2) (0,x)
  let transportSeq : ℕ → ℝ × Phase d → ℝ := fun j z => transportPhaseSeq j z.2
  have htransportVolumeNorm : Tendsto
      (fun j => eLpNorm (transportPhaseSeq j) 2 volume) atTop (𝓝 0) := by
    simpa [transportPhaseSeq, χRj, Uj] using htransportL2
  have htransportVolumeFinite : ∀ᶠ j in atTop,
      eLpNorm (transportPhaseSeq j) 2 volume < 1 :=
    htransportVolumeNorm.eventually (Iio_mem_nhds (by norm_num))
  have htransportGibbsMeas : ∀ᶠ j in atTop,
      AEStronglyMeasurable (transportPhaseSeq j) (GKEK.gibbs U ε) := by
    filter_upwards [htransportVolumeFinite] with j hj
    have hlt : eLpNorm (transportPhaseSeq j) 2 volume < 1 := by
      simpa using hj
    have hmeas : AEStronglyMeasurable (transportPhaseSeq j) volume :=
      aestronglyMeasurable_of_eLpNorm_ne_top
        (ne_of_lt (lt_trans hlt (by norm_num)))
    exact hmeas.mono_measure (cauchyDualityGibbsLeVolume U ε hε hU0)
  have htransportGibbsNorm : Tendsto
      (fun j => eLpNorm (transportPhaseSeq j) 2 (GKEK.gibbs U ε)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds htransportVolumeNorm
    · exact Filter.Eventually.of_forall fun _ => bot_le
    · exact Filter.Eventually.of_forall fun j =>
        eLpNorm_mono_measure (transportPhaseSeq j)
          (cauchyDualityGibbsLeVolume U ε hε hU0)
  have htransportProductMeas : ∀ᶠ j in atTop,
      AEStronglyMeasurable (transportSeq j) μW := by
    have hproj : MeasurePreserving Prod.snd μW
        ((volume.restrict (Ioo s (t-s)) Set.univ) • GKEK.gibbs U ε) := by
      refine ⟨measurable_snd, ?_⟩
      rw [Measure.map_snd_prod]
    filter_upwards [htransportGibbsMeas] with j hj
    have hscaled := hj.smul_measure (volume.restrict (Ioo s (t-s)) Set.univ)
    have hcomp := hscaled.comp_measurePreserving hproj
    simpa [transportSeq, Function.comp_def] using hcomp
  have htransportProductNormEq : ∀ᶠ j in atTop,
      eLpNorm (transportSeq j) 2 μW =
        ((volume.restrict (Ioo s (t-s))) Set.univ) ^
          (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (transportPhaseSeq j) 2 (GKEK.gibbs U ε) := by
    filter_upwards [htransportGibbsMeas] with j hj
    simpa [μW, transportSeq] using
      cauchyDualityProductSndLpNorm (volume.restrict (Ioo s (t-s)))
        (GKEK.gibbs U ε) (transportPhaseSeq j) hj
  have htransportProductNorm : Tendsto
      (fun j => eLpNorm (transportSeq j) 2 μW) atTop (𝓝 0) := by
    have hfactor : ((volume.restrict (Ioo s (t-s))) Set.univ) ^
        (1 / (2 : ℝ≥0∞)).toReal ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num)
        (ne_of_lt cauchyDualityWindowTimeFinite.measure_univ_lt_top)
    have hmul := ENNReal.Tendsto.mul_const htransportGibbsNorm (Or.inr hfactor)
    have hmul' : Tendsto (fun j =>
        ((volume.restrict (Ioo s (t-s))) Set.univ) ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (transportPhaseSeq j) 2 (GKEK.gibbs U ε)) atTop (𝓝 0) := by
      simpa [mul_comm] using hmul
    have heq : (fun j =>
        ((volume.restrict (Ioo s (t-s))) Set.univ) ^ (1 / (2 : ℝ≥0∞)).toReal *
          eLpNorm (transportPhaseSeq j) 2 (GKEK.gibbs U ε)) =ᶠ[atTop]
        (fun j => eLpNorm (transportSeq j) 2 μW) := by
      filter_upwards [htransportProductNormEq] with j hj
      exact hj.symm
    have h := hmul'.congr' heq
    simpa using h
  have htransportProductNormReal : Tendsto
      (fun j => (eLpNorm (transportSeq j) 2 μW).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htransportProductNorm
  have htransportProductMem : ∀ᶠ j in atTop, MemLp (transportSeq j) 2 μW := by
    filter_upwards [htransportProductMeas,
      htransportProductNorm.eventually
        (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))] with j hj hn
    exact lt_trans hn (by norm_num : (1 : ℝ≥0∞) < ⊤)
  have htransportCoeffMem2 : MemLp transportCoeff 2 μW :=
    htransportCoeffMem.mono_exponent (by norm_num)
  have htransportProductPairing : Tendsto
      (fun j => ∫ z, transportCoeff z * transportSeq j z ∂μW) atTop (𝓝 0) :=
    cauchyDualityL2PairingLimit transportCoeff htransportCoeffMem2
      transportSeq htransportProductMem htransportProductNormReal
  have htransportFubini (j : ℕ) (hj : MemLp (transportSeq j) 2 μW) :
      (∫ τ in Ioo s (t-s), ∫ x,
        u τ x * uStar (t-τ) x *
          GKEK.Internal.Cauchy.hamiltonianTransport U
            (fun w => χRj j w.2) (0,x) ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, transportCoeff z * transportSeq j z ∂μW := by
    have hmul : MemLp (fun z => transportCoeff z * transportSeq j z) 1 μW :=
      MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
        htransportCoeffMem2 hj
    have hInt : Integrable (Function.uncurry (fun τ x =>
        (u τ x * uStar (t-τ) x) *
          GKEK.Internal.Cauchy.hamiltonianTransport U
            (fun w => χRj j w.2) (0,x))) μW := by
      change Integrable (fun z => transportCoeff z * transportSeq j z) μW
      exact memLp_one_iff_integrable.mp (by simpa [transportCoeff, transportSeq] using hmul)
    have h := integral_integral (f := fun τ x =>
      (u τ x * uStar (t-τ) x) *
        GKEK.Internal.Cauchy.hamiltonianTransport U
          (fun w => χRj j w.2) (0,x)) hInt
    simpa [transportCoeff, transportSeq, Function.uncurry] using h
  have htransportIntegralLimit : Tendsto
      (fun j => ∫ τ in Ioo s (t-s), ∫ x,
        u τ x * uStar (t-τ) x *
          GKEK.Internal.Cauchy.hamiltonianTransport U
            (fun w => χRj j w.2) (0,x) ∂GKEK.gibbs U ε ∂volume)
      atTop (𝓝 0) := by
    exact htransportProductPairing.congr' (htransportProductMem.mono fun j hj =>
      (htransportFubini j hj).symm)
  have hEndpointSeqEq (j : ℕ) :
      ∫ x, χRj j x * endpointCoeff x ∂GKEK.gibbs U ε =
        (∫ x, χRj j x * (u (t-s) x * uStar s x -
          u s x * uStar (t-s) x) ∂GKEK.gibbs U ε) := by
    rfl
  have hSourceSeqEq (j : ℕ) :
      ∫ z, sourceWeightedSeq j z ∂μW =
        (∫ τ in Ioo s (t-s), ∫ x,
          χRj j x * (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume) := (hsourceSeqFubini j).symm
  have hSourceDoubleLimit : Tendsto
      (fun j => ∫ τ in Ioo s (t-s), ∫ x,
        χRj j x * (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) atTop
      (𝓝 (∫ z, sourceWeighted z ∂μW)) := by
    exact hsourceWeightedLimit.congr' (Filter.Eventually.of_forall fun j =>
      hSourceSeqEq j)
  have hFluxDoubleLimit : Tendsto
      (fun j => ∫ τ in Ioo s (t-s), ∫ x,
        inner ℝ (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun z => χRj j z.2) (0,x))
          ∂GKEK.gibbs U ε ∂volume) atTop
      (𝓝 (∫ z, inner ℝ
        (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
        (gradLimit z) ∂μW)) := by
    exact hlocalizedFluxLimit.congr' (hfluxSeqFubini.mono fun j hj => by
      rcases hj with ⟨_, heq⟩
      exact heq.symm)
  have hlocalizedSeq (j : ℕ) :
      (∫ x, χRj j x * endpointCoeff x ∂GKEK.gibbs U ε) =
        (∫ τ in Ioo s (t-s), ∫ x,
          χRj j x * (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume) -
        (∫ τ in Ioo s (t-s), ∫ x,
          u τ x * uStar (t-τ) x *
            GKEK.Internal.Cauchy.hamiltonianTransport U
              (fun z => χRj j z.2) (0,x) ∂GKEK.gibbs U ε ∂volume) -
        γ * ε *
          (∫ τ in Ioo s (t-s), ∫ x,
            inner ℝ (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
              (GKEK.gradP (fun z => χRj j z.2) (0,x))
              ∂GKEK.gibbs U ε ∂volume) := by
    simpa only [endpointCoeff, G, GStar] using hlocalized j
  have hEndpointLimit : Tendsto
      (fun j => ∫ x, χRj j x * endpointCoeff x ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χR x * endpointCoeff x ∂GKEK.gibbs U ε)) := hEndpointCutoffLimit
  have hFluxCoefficientLimit : Tendsto
      (fun j => γ * ε *
        (∫ τ in Ioo s (t-s), ∫ x,
          inner ℝ (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
            (GKEK.gradP (fun z => χRj j z.2) (0,x))
            ∂GKEK.gibbs U ε ∂volume)) atTop
      (𝓝 (γ * ε * (∫ z, inner ℝ
        (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
        (gradLimit z) ∂μW))) := by
    simpa [mul_assoc] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε))).mul
        hFluxDoubleLimit)
  have hRhsLimit : Tendsto (fun j =>
      (∫ τ in Ioo s (t-s), ∫ x,
        χRj j x * (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) -
        (∫ τ in Ioo s (t-s), ∫ x,
          u τ x * uStar (t-τ) x *
            GKEK.Internal.Cauchy.hamiltonianTransport U
              (fun z => χRj j z.2) (0,x) ∂GKEK.gibbs U ε ∂volume) -
        γ * ε *
          (∫ τ in Ioo s (t-s), ∫ x,
            inner ℝ (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
              (GKEK.gradP (fun z => χRj j z.2) (0,x))
              ∂GKEK.gibbs U ε ∂volume)) atTop
      (𝓝 ((∫ z, sourceWeighted z ∂μW) - 0 -
        γ * ε * (∫ z, inner ℝ
          (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
          (gradLimit z) ∂μW))) := by
    exact (hSourceDoubleLimit.sub htransportIntegralLimit).sub hFluxCoefficientLimit
  have hlimitEq := tendsto_nhds_unique hEndpointLimit
    (hRhsLimit.congr' (Filter.Eventually.of_forall fun j => (hlocalizedSeq j).symm))
  calc
    ∫ x, χR x * endpointCoeff x ∂GKEK.gibbs U ε =
        (∫ z, sourceWeighted z ∂μW) - 0 - γ * ε *
          (∫ z, inner ℝ
            (uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2))
            (gradLimit z) ∂μW) := hlimitEq
    _ = (∫ τ in Ioo s (t-s), ∫ x,
          χR x * (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume) - γ * ε *
          (∫ τ in Ioo s (t-s), ∫ x,
            inner ℝ (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
              (GKEK.gradP (fun z => χR z.2) (0,x))
              ∂GKEK.gibbs U ε ∂volume) := by
      rw [← hsourceLimitFubini, ← hfluxLimitFubini]
      ring
    _ = (∫ τ in Ioo s (t-s), ∫ x,
          GKEK.hamiltonianCutoff χ₀ U R x *
            (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume) - γ * ε *
          (∫ τ in Ioo s (t-s), ∫ x,
            inner ℝ (uStar (t-τ) x • Classical.choose hu.graph (τ,x) -
              u τ x • Classical.choose huStar.graph (t-τ,x))
              (GKEK.gradP (fun z => GKEK.hamiltonianCutoff χ₀ U R z.2) (0,x))
              ∂GKEK.gibbs U ε ∂volume) := by
      rfl

private theorem cauchyDualityInteriorIdentity {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u uStar : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (s t : ℝ) (hs : 0 < s) (hst : 2 * s < t) (ht : t ≤ T) :
    (∫ x, u (t-s) x * uStar s x - u s x * uStar (t-s) x ∂GKEK.gibbs U ε) =
      ∫ τ in Ioo s (t-s), ∫ x,
        (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume := by
  classical
  rcases cauchyDualityCutoffProfileData with
    ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  let χ₀ := cauchyDualityCutoffProfile
  let Rseq : ℕ → ℝ := fun n => (n : ℝ) + 1
  let χseq : ℕ → Phase d → ℝ := fun n x =>
    GKEK.hamiltonianCutoff χ₀ U (Rseq n) x
  let μW : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo s (t-s))).prod (GKEK.gibbs U ε)
  let G : ℝ × Phase d → Pos d := Classical.choose hu.graph
  let GStar : ℝ × Phase d → Pos d := Classical.choose huStar.graph
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  letI cauchyDualityInteriorGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hmass
  letI cauchyDualityInteriorTimeFinite : IsFiniteMeasure (volume.restrict (Ioo s (t-s))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI cauchyDualityInteriorGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have hwindow : Ioo s (t-s) ⊆ Ioo (0 : ℝ) T := by
    intro τ hτ
    rcases dualityReversedTimeCutoff_intervalBounds hs hst ht with
      ⟨_, hright, _⟩
    exact ⟨lt_trans hs hτ.1, lt_trans hτ.2 hright.2⟩
  have hνwindow : volume.restrict (Ioo s (t-s)) ≤ volume.restrict (Ioo (0 : ℝ) T) :=
    Measure.restrict_mono_set (μ := volume) hwindow
  have hprodIcc : (volume.restrict (Icc 0 T)).prod volume =
      volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d))) (Icc 0 T) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (Phase d)] using h
  have hprodIoo : (volume.restrict (Ioo (0 : ℝ) T)).prod volume =
      volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d))) (Ioo (0 : ℝ) T) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (Phase d)] using h
  have htimeIcc : volume.restrict (Ioo s (t-s)) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono_set (μ := volume) (by
      rintro τ ⟨hτs, hτr⟩
      have hsr : s < t-s := by linarith [hst]
      exact ⟨le_trans (le_of_lt hs) (le_of_lt hτs), by
        linarith [hτr, ht, hst, hs]⟩)
  have hUmem : MemLp (Function.uncurry u) ⊤ μW := by
    have hbase : MemLp (Function.uncurry u) ⊤
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have h' := hu.bounded
      change MemLp (Function.uncurry u) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIcc] using h'
    exact hbase.mono_measure (Measure.prod_mono htimeIcc
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hUStarMem : MemLp (Function.uncurry uStar) ⊤ μW := by
    have hbase : MemLp (Function.uncurry uStar) ⊤
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have h' := huStar.bounded
      change MemLp (Function.uncurry uStar) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIcc] using h'
    exact hbase.mono_measure (Measure.prod_mono htimeIcc
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataG : MemLp g ⊤
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
    have hbase : MemLp g ⊤ ((volume.restrict (Ioo (0 : ℝ) T)).prod volume) := by
      have h' : GKEK.EssentiallyBoundedOn volume
          (Ioo (0 : ℝ) T ×ˢ Set.univ) g := hu.data.2.2.1
      change MemLp g ⊤
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIoo] using h'
    exact hbase.mono_measure (Measure.prod_mono le_rfl
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataGStar : MemLp gStar ⊤
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
    have hbase : MemLp gStar ⊤ ((volume.restrict (Ioo (0 : ℝ) T)).prod volume) := by
      have h' : GKEK.EssentiallyBoundedOn volume
          (Ioo (0 : ℝ) T ×ˢ Set.univ) gStar := huStar.data.2.2.1
      change MemLp gStar ⊤
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIoo] using h'
    exact hbase.mono_measure (Measure.prod_mono le_rfl
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataGWindow : MemLp g ⊤ μW :=
    hdataG.mono_measure (Measure.prod_mono hνwindow le_rfl)
  have hdataGStarWindow : MemLp gStar ⊤ μW :=
    hdataGStar.mono_measure (Measure.prod_mono hνwindow le_rfl)
  have hreflect : MeasurePreserving (fun z : ℝ × Phase d => (t-z.1,z.2)) μW μW := by
    change MeasurePreserving (Prod.map (fun τ : ℝ => t-τ) id) μW μW
    exact MeasurePreserving.prod (dualityCutoffTimeReflection s t)
      (MeasurePreserving.id (GKEK.gibbs U ε))
  have hUStarRefMem : MemLp (fun z : ℝ × Phase d => uStar (t-z.1) z.2) ⊤ μW := by
    have h := hUStarMem.comp_measurePreserving hreflect
    simpa only [Function.comp_def, Function.uncurry] using h
  have hGdata := Classical.choose_spec hu.graph
  have hGStarData := Classical.choose_spec huStar.graph
  rcases hGdata with ⟨_huMem, hGmem, hGweak⟩
  rcases hGStarData with ⟨_huStarMem, hGStarMem, hGStarweak⟩
  have hGmemWindow : MemLp G 2 μW :=
    hGmem.mono_measure (Measure.prod_mono hνwindow le_rfl)
  have hGStarMemWindow : MemLp GStar 2 μW :=
    hGStarMem.mono_measure (Measure.prod_mono hνwindow le_rfl)
  have hGStarRefMem : MemLp (fun z : ℝ × Phase d => GStar (t-z.1,z.2)) 2 μW := by
    have h := hGStarMemWindow.comp_measurePreserving hreflect
    simpa only [Function.comp_def] using h
  let sourceCoeff : ℝ × Phase d → ℝ := fun z =>
    g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2)
  let field : ℝ × Phase d → Pos d := fun z =>
    uStar (t-z.1) z.2 • G z - u z.1 z.2 • GStar (t-z.1,z.2)
  have hsourceMem : MemLp sourceCoeff ⊤ μW := by
    exact (MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤)
      hdataGWindow hUStarRefMem).sub
      (MemLp.mul (p := (⊤ : ℝ≥0∞)) (q := ⊤) (r := ⊤)
        hUmem (by
          have h := hdataGStarWindow.comp_measurePreserving hreflect
          simpa only [Function.comp_def] using h))
  have hsourceInt : Integrable sourceCoeff μW :=
    memLp_one_iff_integrable.mp (hsourceMem.mono_exponent (by norm_num))
  have hfieldMem : MemLp field 2 μW := by
    exact (MemLp.smul hUStarRefMem hGmemWindow).sub
      (MemLp.smul hUmem hGStarRefMem)
  have hfieldMeas : AEStronglyMeasurable field μW := hfieldMem.aestronglyMeasurable
  have hfieldInt : Integrable field μW :=
    memLp_one_iff_integrable.mp (hfieldMem.mono_exponent (by norm_num))
  have hfieldNormInt : Integrable (fun z => ‖field z‖) μW := hfieldInt.norm
  let endpointCoeff : Phase d → ℝ := fun x =>
    u (t-s) x * uStar s x - u s x * uStar (t-s) x
  have hendpointInt : Integrable endpointCoeff (GKEK.gibbs U ε) := by
    have hu_tsmem := hu.slice_L2 (t-s)
      ⟨le_of_lt (by linarith [hst]), le_of_lt (by linarith [hst, hs])⟩
    have hu_smem := hu.slice_L2 s
      ⟨le_of_lt hs, le_of_lt (by linarith [hs, hst, ht])⟩
    have huStar_tsmem := huStar.slice_L2 (t-s)
      ⟨le_of_lt (by linarith [hst]), le_of_lt (by linarith [hst, hs])⟩
    have huStar_smem := huStar.slice_L2 s
      ⟨le_of_lt hs, le_of_lt (by linarith [hs, hst, ht])⟩
    exact memLp_one_iff_integrable.mp <| (MemLp.mul
      (hpqr := ENNReal.HolderConjugate.instTwoTwo) hu_tsmem huStar_smem).sub
      (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo)
        hu_smem huStar_tsmem)
  have hRtop : Tendsto Rseq atTop atTop := by
    simpa [Rseq, Nat.cast_add, Nat.cast_one, add_comm] using
      (tendsto_atTop_add_const_right atTop (1 : ℝ)
        (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hprofile := kineticCutoffApproximationProfileLimits U hU0 χ₀ hχmono hχone
  have hcutBound (n : ℕ) (x : Phase d) : |χseq n x| ≤ 1 := by
    have hH : 0 ≤ GKEK.ham U x := by
      rw [GKEK.ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    have hχ := hχrange (GKEK.ham U x / Rseq n)
      (div_nonneg hH (by positivity))
    change |χ₀ (GKEK.ham U x / Rseq n)| ≤ 1
    rw [abs_of_nonneg hχ.1]
    exact hχ.2
  have hcutPoint (x : Phase d) : Tendsto (fun n => χseq n x) atTop (𝓝 1) := by
    exact (hprofile.2 x).comp hRtop
  have hendpointLimit : Tendsto
      (fun n => ∫ x, χseq n x * endpointCoeff x ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, endpointCoeff x ∂GKEK.gibbs U ε)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun x => |endpointCoeff x|)
    · exact Filter.Eventually.of_forall fun n =>
        (by
          have hqcontinuous : Continuous (Phase.q : Phase d → Pos d) := by
            change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
            exact continuous_fst.comp
              (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
          have hpcontinuous : Continuous (Phase.p : Phase d → Pos d) := by
            change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
            exact continuous_snd.comp
              (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
          have hham : Continuous (GKEK.ham U) := by
            change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
            exact (hLip.continuous.comp hqcontinuous).add
              ((continuous_norm.comp hpcontinuous).pow 2 |>.div_const 2)
          have hc : Continuous (χseq n) := by
            change Continuous (fun x => χ₀ (GKEK.ham U x / Rseq n))
            exact hχsmooth.continuous.comp (hham.div_const _)
          exact (hc.measurable.aestronglyMeasurable.mul
            hendpointInt.aestronglyMeasurable))
    · exact Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (hcutBound n x)
    · exact hendpointInt.norm
    · filter_upwards [] with x
      simpa using (hcutPoint x).mul_const (endpointCoeff x)
  have hsourceSeqInt (n : ℕ) : Integrable (fun z => sourceCoeff z * χseq n z.2) μW := by
    have hm : AEStronglyMeasurable (fun z : ℝ × Phase d => χseq n z.2) μW := by
      have hqcontinuous : Continuous (Phase.q : Phase d → Pos d) := by
        change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
        exact continuous_fst.comp
          (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
      have hpcontinuous : Continuous (Phase.p : Phase d → Pos d) := by
        change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
        exact continuous_snd.comp
          (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
      have hham : Continuous (GKEK.ham U) := by
        change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
        exact (hLip.continuous.comp hqcontinuous).add
          ((continuous_norm.comp hpcontinuous).pow 2 |>.div_const 2)
      have hc : Continuous (χseq n) := by
        change Continuous (fun x => χ₀ (GKEK.ham U x / Rseq n))
        exact hχsmooth.continuous.comp (hham.div_const _)
      exact (hc.measurable.comp measurable_snd).aestronglyMeasurable
    have hb : ∀ᵐ z ∂μW, ‖χseq n z.2‖ ≤ 1 := by
      filter_upwards [] with z
      rw [Real.norm_eq_abs]
      exact hcutBound n z.2
    exact hsourceInt.mul_bdd hm hb
  have hsourceLimit : Tendsto
      (fun n => ∫ z, sourceCoeff z * χseq n z.2 ∂μW) atTop
      (𝓝 (∫ z, sourceCoeff z ∂μW)) := by
    apply tendsto_integral_filter_of_dominated_convergence
      (bound := fun z => |sourceCoeff z|)
    · exact Filter.Eventually.of_forall fun n =>
        (hsourceSeqInt n).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun n =>
        Filter.Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (hcutBound n z.2)
    · exact hsourceInt.norm
    · filter_upwards [] with z
      simpa using ((tendsto_const_nhds : Tendsto
        (fun _ : ℕ => sourceCoeff z) atTop (𝓝 (sourceCoeff z))).mul
          (hcutPoint z.2))
  have hsourceFubini (n : ℕ) :
      (∫ z, sourceCoeff z * χseq n z.2 ∂μW) =
        ∫ τ in Ioo s (t-s), ∫ x, χseq n x *
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume := by
    let fsrc : ℝ → Phase d → ℝ := fun τ x => χseq n x *
      (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
    have heq : (Function.uncurry fsrc) =ᵐ[μW]
        (fun z => sourceCoeff z * χseq n z.2) := by
      filter_upwards [] with z
      cases z
      simp [fsrc, sourceCoeff, mul_comm]
    have hint : Integrable (Function.uncurry fsrc) μW :=
      (hsourceSeqInt n).congr heq.symm
    have h := integral_integral (f := fsrc) hint
    simpa [μW, fsrc, Function.uncurry, sourceCoeff, mul_comm, mul_left_comm,
      mul_assoc] using h.symm
  let gradSeq : ℕ → ℝ × Phase d → Pos d := fun n z =>
    GKEK.gradP (fun w => χseq n w.2) (0,z.2)
  have hbounds := kineticCutoffBounds hd γ ε hγ hε χ₀ hχsmooth hχmono hχrange hχone hχzero
  obtain ⟨C, hC, hCutBounds⟩ := hbounds
  have hgradBound (n : ℕ) (z : ℝ × Phase d) :
      ‖gradSeq n z‖ ≤ C * Rseq n ^ (-(1 / 2 : ℝ)) := by
    have hn : 1 ≤ Rseq n := by
      dsimp [Rseq]
      norm_num
    exact (hCutBounds U hLip hU0 hConf (Rseq n) hn).1 z.2
  have hpower : Tendsto (fun n => Rseq n ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    exact (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hRtop
  have hgradUniform : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop,
      ∀ z, ‖gradSeq n z - (0 : Pos d)‖ < η := by
    intro η hη
    have hscalar : Tendsto (fun n => C * Rseq n ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C)).mul hpower
    have hs := hscalar.eventually (Iio_mem_nhds hη)
    filter_upwards [hs] with n hn z
    simpa only [sub_zero] using lt_of_le_of_lt (hgradBound n z) hn
  have hgradMeas (n : ℕ) : AEStronglyMeasurable (gradSeq n) μW := by
    have hqcontinuous : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hpcontinuous : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
    have hham : Continuous (GKEK.ham U) := by
      change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
      exact (hLip.continuous.comp hqcontinuous).add
        ((continuous_norm.comp hpcontinuous).pow 2 |>.div_const 2)
    have hderiv : Continuous (deriv χ₀) :=
      hχsmooth.continuous_deriv (n := ∞) (by norm_num)
    have hformula (x : Phase d) :
        GKEK.gradP (fun w => χseq n w.2) (0,x) =
          (deriv χ₀ (GKEK.ham U x / Rseq n) / Rseq n) • x.p := by
      simpa [χseq, χ₀] using cauchyDualityCutoffMomentumGradientFormula
        χ₀ hχsmooth U (Rseq n) (by positivity) x
    have hc : Continuous (fun x : Phase d =>
        GKEK.gradP (fun w => χseq n w.2) (0,x)) := by
      have heq : (fun x : Phase d => GKEK.gradP (fun w => χseq n w.2) (0,x)) =
          fun x => (deriv χ₀ (GKEK.ham U x / Rseq n) / Rseq n) • x.p := by
        funext x
        exact hformula x
      rw [heq]
      exact ((hderiv.comp (hham.div_const (Rseq n))).div_const (Rseq n)).smul hpcontinuous
    exact (hc.measurable.comp measurable_snd).aestronglyMeasurable
  have hfluxLimit : Tendsto (fun n => ∫ z, inner ℝ (field z) (gradSeq n z) ∂μW)
      atTop (𝓝 0) := by
    have h := cauchyDualityUniformInnerIntegralLimit field hfieldMeas hfieldNormInt
      gradSeq (fun _ => 0) hgradMeas 0
      (Filter.Eventually.of_forall fun z => by norm_num) hgradUniform
    simpa using h
  have hfluxSeqInt (n : ℕ) : Integrable
      (fun z => inner ℝ (field z) (gradSeq n z)) μW := by
    have hgradBound' (z : ℝ × Phase d) :
        ‖gradSeq n z‖ ≤ C * Rseq n ^ (-(1 / 2 : ℝ)) := hgradBound n z
    have hgradTop : MemLp (gradSeq n) ⊤ μW :=
      memLp_top_of_bound (hgradMeas n) (C * Rseq n ^ (-(1 / 2 : ℝ)))
        (Filter.Eventually.of_forall hgradBound')
    have hgrad2 := hgradTop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ ⊤)
    exact (MeasureTheory.L2.integrable_inner (hfieldMem.toLp _) (hgrad2.toLp _)).congr (by
      filter_upwards [hfieldMem.coeFn_toLp, hgrad2.coeFn_toLp] with z hF hV
      exact congrArg₂ (inner ℝ) hF hV)
  have hfluxFubini (n : ℕ) :
      (∫ τ in Ioo s (t-s), ∫ x, inner ℝ
        (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
        (GKEK.gradP (fun w => χseq n w.2) (0,x)) ∂GKEK.gibbs U ε ∂volume) =
        ∫ z, inner ℝ (field z) (gradSeq n z) ∂μW := by
    let fflux : ℝ → Phase d → ℝ := fun τ x => inner ℝ
      (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
      (GKEK.gradP (fun w => χseq n w.2) (0,x))
    have heq : (Function.uncurry fflux) =ᵐ[μW]
        (fun z => inner ℝ (field z) (gradSeq n z)) := by
      filter_upwards [] with z
      cases z
      rfl
    have hint : Integrable (Function.uncurry fflux) μW :=
      (hfluxSeqInt n).congr heq.symm
    have h := integral_integral (f := fflux) hint
    simpa [μW, fflux, Function.uncurry, field, gradSeq] using h
  have hIdSeq (n : ℕ) := cauchyDualityFixedCutoffIdentity hd U γ ε T hγ hε hT
    hLip hU0 hConf f fStar g gStar κ u uStar hu huStar (Rseq n)
    (by dsimp [Rseq]; norm_num) s t hs hst ht
  have hEqSeq (n : ℕ) :
      (∫ x, χseq n x * endpointCoeff x ∂GKEK.gibbs U ε) =
        (∫ τ in Ioo s (t-s), ∫ x, χseq n x *
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume) -
        γ * ε * (∫ τ in Ioo s (t-s), ∫ x, inner ℝ
          (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun w => χseq n w.2) (0,x))
          ∂GKEK.gibbs U ε ∂volume) := by
    simpa only [χseq, χ₀, endpointCoeff, G, GStar] using hIdSeq n
  have hsourceIterLimit : Tendsto
      (fun n => ∫ τ in Ioo s (t-s), ∫ x, χseq n x *
        (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) atTop
      (𝓝 (∫ z, sourceCoeff z ∂μW)) :=
    hsourceLimit.congr' (Filter.Eventually.of_forall fun n => hsourceFubini n)
  have hfluxIterLimit : Tendsto
      (fun n => ∫ τ in Ioo s (t-s), ∫ x, inner ℝ
        (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
        (GKEK.gradP (fun w => χseq n w.2) (0,x))
        ∂GKEK.gibbs U ε ∂volume) atTop (𝓝 0) :=
    hfluxLimit.congr' (Filter.Eventually.of_forall fun n => (hfluxFubini n).symm)
  have hcoeffFlux : Tendsto (fun n => γ * ε *
      (∫ τ in Ioo s (t-s), ∫ x, inner ℝ
        (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
        (GKEK.gradP (fun w => χseq n w.2) (0,x))
        ∂GKEK.gibbs U ε ∂volume)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => γ * ε) atTop (𝓝 (γ * ε))).mul
        hfluxIterLimit)
  have hRhsLimit : Tendsto (fun n =>
      (∫ τ in Ioo s (t-s), ∫ x, χseq n x *
        (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) - γ * ε *
        (∫ τ in Ioo s (t-s), ∫ x, inner ℝ
          (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun w => χseq n w.2) (0,x))
          ∂GKEK.gibbs U ε ∂volume)) atTop
      (𝓝 ((∫ z, sourceCoeff z ∂μW) - 0)) :=
    hsourceIterLimit.sub hcoeffFlux
  have hlim := tendsto_nhds_unique hendpointLimit
    (hRhsLimit.congr' (Filter.Eventually.of_forall fun n => (hEqSeq n).symm))
  have hsourceFubiniLimit :
      (∫ z, sourceCoeff z ∂μW) =
        ∫ τ in Ioo s (t-s), ∫ x,
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume := by
    let fsrc : ℝ → Phase d → ℝ := fun τ x =>
      g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x)
    have heq : (Function.uncurry fsrc) =ᵐ[μW] sourceCoeff := by
      filter_upwards [] with z
      cases z
      rfl
    have hint : Integrable (Function.uncurry fsrc) μW := hsourceInt.congr heq.symm
    have h := integral_integral (f := fsrc) hint
    simpa [μW, fsrc, Function.uncurry, sourceCoeff] using h.symm
  calc
    (∫ x, u (t-s) x * uStar s x - u s x * uStar (t-s) x ∂GKEK.gibbs U ε) =
        ∫ x, endpointCoeff x ∂GKEK.gibbs U ε := rfl
    _ = (∫ z, sourceCoeff z ∂μW) - 0 := by rw [hlim]
    _ = ∫ τ in Ioo s (t-s), ∫ x,
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume := by rw [hsourceFubiniLimit]; ring

private theorem cauchyDualityFullSourceIntegrable {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (_hγ : 0 < γ) (hε : 0 < ε) (_hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u uStar : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (t : ℝ) (_ht : 0 < t) (htT : t ≤ T) :
    Integrable (fun z : ℝ × Phase d =>
      g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2))
      ((volume.restrict (Ioo (0 : ℝ) t)).prod (GKEK.gibbs U ε)) := by
  classical
  let μ0 : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) t)).prod (GKEK.gibbs U ε)
  letI cauchyDualityFullTimeFinite : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) t)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  have hmass := (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).1
  letI cauchyDualityFullGibbsFinite : IsFiniteMeasure (GKEK.gibbs U ε) := by
    refine ⟨?_⟩
    simpa [GKEK.gibbsTotalMass] using hmass
  letI cauchyDualityFullGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  have htimeIcc : volume.restrict (Ioo (0 : ℝ) t) ≤ volume.restrict (Icc 0 T) :=
    Measure.restrict_mono_set (μ := volume) (by
      rintro τ ⟨hτ, hτt⟩
      exact ⟨le_of_lt hτ, le_trans hτt.le htT⟩)
  have hprodIcc : (volume.restrict (Icc 0 T)).prod volume =
      volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d))) (Icc 0 T) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (Phase d)] using h
  have hprodIoo : (volume.restrict (Ioo (0 : ℝ) T)).prod volume =
      volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))) := by
    have h := Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Phase d))) (Ioo (0 : ℝ) T) Set.univ
    simpa only [Measure.restrict_univ,
      ← Measure.volume_eq_prod ℝ (Phase d)] using h
  have hUmem : MemLp (Function.uncurry u) ⊤ μ0 := by
    have hbase : MemLp (Function.uncurry u) ⊤
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have h' := hu.bounded
      change MemLp (Function.uncurry u) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIcc] using h'
    exact hbase.mono_measure (Measure.prod_mono htimeIcc
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hUStarMem : MemLp (Function.uncurry uStar) ⊤ μ0 := by
    have hbase : MemLp (Function.uncurry uStar) ⊤
        ((volume.restrict (Icc 0 T)).prod volume) := by
      have h' := huStar.bounded
      change MemLp (Function.uncurry uStar) ⊤
        (volume.restrict (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIcc] using h'
    exact hbase.mono_measure (Measure.prod_mono htimeIcc
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataG : MemLp g ⊤
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
    have hbase : MemLp g ⊤ ((volume.restrict (Ioo (0 : ℝ) T)).prod volume) := by
      have h' : GKEK.EssentiallyBoundedOn volume
          (Ioo (0 : ℝ) T ×ˢ Set.univ) g := hu.data.2.2.1
      change MemLp g ⊤
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIoo] using h'
    exact hbase.mono_measure (Measure.prod_mono le_rfl
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataGStar : MemLp gStar ⊤
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
    have hbase : MemLp gStar ⊤ ((volume.restrict (Ioo (0 : ℝ) T)).prod volume) := by
      have h' : GKEK.EssentiallyBoundedOn volume
          (Ioo (0 : ℝ) T ×ˢ Set.univ) gStar := huStar.data.2.2.1
      change MemLp gStar ⊤
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d)))) at h'
      simpa only [← hprodIoo] using h'
    exact hbase.mono_measure (Measure.prod_mono le_rfl
      (cauchyDualityGibbsLeVolume U ε hε hU0))
  have hdataG0 : MemLp g ⊤ μ0 := by
    exact hdataG.mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set (μ := volume) (by
        rintro τ ⟨hτ, hτt⟩
        exact ⟨hτ, lt_of_lt_of_le hτt htT⟩)) le_rfl)
  have hdataGStar0 : MemLp gStar ⊤ μ0 := by
    exact hdataGStar.mono_measure (Measure.prod_mono
      (Measure.restrict_mono_set (μ := volume) (by
        rintro τ ⟨hτ, hτt⟩
        exact ⟨hτ, lt_of_lt_of_le hτt htT⟩)) le_rfl)
  have hreflect : MeasurePreserving (fun z : ℝ × Phase d => (t-z.1,z.2)) μ0 μ0 := by
    change MeasurePreserving (Prod.map (fun τ : ℝ => t-τ) id) μ0 μ0
    simpa [μ0, sub_zero] using
      MeasurePreserving.prod (dualityCutoffTimeReflection 0 t)
        (MeasurePreserving.id (GKEK.gibbs U ε))
  have hUStarRef : MemLp (fun z : ℝ × Phase d => uStar (t-z.1) z.2) ⊤ μ0 := by
    have h := hUStarMem.comp_measurePreserving hreflect
    simpa only [Function.comp_def, Function.uncurry] using h
  have hGStarRef : MemLp (fun z : ℝ × Phase d => gStar (t-z.1,z.2)) ⊤ μ0 := by
    have h := hdataGStar0.comp_measurePreserving hreflect
    simpa only [Function.comp_def] using h
  have hsourceMem : MemLp (fun z : ℝ × Phase d =>
      g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2)) ⊤ μ0 := by
    exact (MemLp.mul hdataG0 hUStarRef).sub (MemLp.mul hUmem hGStarRef)
  exact memLp_one_iff_integrable.mp (hsourceMem.mono_exponent (by norm_num))

/-- Forward-adjoint duality for the bounded finite-strip Cauchy solutions, equation
(ca:eq:cauchy-duality). -/
theorem cauchyDuality {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u uStar : ℝ → Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (t : ℝ) (ht : 0 < t) (htT : t ≤ T) :
    (∫ x, u t x * fStar x ∂GKEK.gibbs U ε) -
      (∫ x, f x * uStar t x ∂GKEK.gibbs U ε) =
    ∫ τ in Ioo 0 t, ∫ x,
      (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
        ∂GKEK.gibbs U ε ∂volume := by
  classical
  let sseq : ℕ → ℝ := fun n => t / ((n : ℝ) + 3)
  let μ0 : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) t)).prod (GKEK.gibbs U ε)
  letI cauchyDualityMainGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  let fullSet : Set (ℝ × Phase d) := Ioo (0 : ℝ) t ×ˢ Set.univ
  have hμ0 : μ0 = (volume.prod (GKEK.gibbs U ε)).restrict fullSet := by
    exact Measure.restrict_prod_eq_prod_univ (μ := volume)
      (ν := GKEK.gibbs U ε) (Ioo (0 : ℝ) t)
  have hfullMeas : MeasurableSet fullSet := measurableSet_Ioo.prod MeasurableSet.univ
  have hsupport : ∀ᵐ z ∂μ0, z ∈ fullSet := by
    rw [hμ0]
    exact ae_restrict_mem hfullMeas
  have hdenTop : Tendsto (fun n : ℕ => (n : ℝ) + 3) atTop atTop := by
    exact tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop
  have hsseq : Tendsto sseq atTop (𝓝 0) := by
    simpa [sseq] using (tendsto_const_nhds.div_atTop hdenTop)
  have hseqBounds (n : ℕ) : 0 < sseq n ∧ 2 * sseq n < t ∧ sseq n ≤ t / 2 := by
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hn : 3 ≤ (n : ℝ) + 3 := by linarith
    have hden : 0 < (n : ℝ) + 3 := by linarith
    have hspos : 0 < t / ((n : ℝ) + 3) := div_pos ht hden
    have hfrac : 2 / ((n : ℝ) + 3) < 1 :=
      (div_lt_one hden).2 (by linarith)
    have hss : 2 * (t / ((n : ℝ) + 3)) < t := by
      calc
        _ = t * (2 / ((n : ℝ) + 3)) := by ring
        _ < t * 1 := mul_lt_mul_of_pos_left hfrac ht
        _ = t := by ring
    have hhalf : t / ((n : ℝ) + 3) ≤ t / 2 := by
      linarith
    exact ⟨hspos, hss, hhalf⟩
  have hsseqWithin : Tendsto sseq atTop (𝓝[Icc (0 : ℝ) (t / 2)] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hsseq, ?_⟩
    filter_upwards [] with n
    exact ⟨le_of_lt (hseqBounds n).1, (hseqBounds n).2.2⟩
  have hsourceInt := cauchyDualityFullSourceIntegrable hd U γ ε T hγ hε hT
    hLip hU0 hConf f fStar g gStar κ u uStar hu huStar t ht htT
  have hsourceFubini :
      (∫ z, (g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2)) ∂μ0) =
        ∫ τ in Ioo (0 : ℝ) t, ∫ x,
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume := by
    let src : ℝ × Phase d → ℝ := fun z =>
      g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2)
    let fs : ℝ → Phase d → ℝ := fun τ x =>
      g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x)
    have hint : Integrable (Function.uncurry fs) μ0 := by
      change Integrable (fun z : ℝ × Phase d =>
        g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2)) μ0
      simpa [μ0, fs, Function.uncurry] using hsourceInt
    have h := integral_integral (f := fs) hint
    simpa [μ0, fs, src, Function.uncurry] using h.symm
  let src : ℝ × Phase d → ℝ := fun z =>
    g z * uStar (t-z.1) z.2 - u z.1 z.2 * gStar (t-z.1,z.2)
  let A : ℕ → Set (ℝ × Phase d) := fun n => Ioo (sseq n) (t-sseq n) ×ˢ Set.univ
  let srcCut : ℕ → ℝ × Phase d → ℝ := fun n z => (A n).indicator (fun _ => 1) z * src z
  have hsourceSeqInt (n : ℕ) : Integrable (srcCut n) μ0 := by
    have hmeas : AEStronglyMeasurable ((A n).indicator (fun _ => (1 : ℝ))) μ0 :=
      (measurable_const.indicator (measurableSet_Ioo.prod MeasurableSet.univ)).aestronglyMeasurable
    have hbound : ∀ᵐ z ∂μ0,
        ‖(A n).indicator (fun _ => (1 : ℝ)) z‖ ≤ 1 := by
      filter_upwards [] with z
      by_cases hz : z ∈ A n <;> simp [Set.indicator, hz]
    simpa [srcCut, mul_comm] using hsourceInt.mul_bdd hmeas hbound
  have hsourceSeqLimit : Tendsto (fun n => ∫ z, srcCut n z ∂μ0) atTop
      (𝓝 (∫ z, src z ∂μ0)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound := fun z => |src z|)
    · exact Filter.Eventually.of_forall fun n => (hsourceSeqInt n).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun n => Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        have hI : |(A n).indicator (fun _ => (1 : ℝ)) z| ≤ 1 := by
          by_cases hz : z ∈ A n <;> simp [Set.indicator, hz]
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hI
    · exact hsourceInt.norm
    · filter_upwards [hsupport] with z hz
      rcases hz with ⟨hz0, hzt, _⟩
      have hsmall1 := hsseq.eventually (Iio_mem_nhds hz0.1)
      have hsmall2 := hsseq.eventually
        (Iio_mem_nhds (show (0 : ℝ) < t-z.1 by linarith [hz0.2]))
      have heq : (fun n => srcCut n z) =ᶠ[atTop] fun _ => src z := by
        filter_upwards [hsmall1, hsmall2] with n hn1 hn2
        have hzwin : z ∈ A n := by
          simp only [A, Set.mem_prod, Set.mem_Ioo, Set.mem_univ, and_true]
          exact ⟨hn1, by dsimp [sseq] at *; linarith [hn2]⟩
        simp [srcCut, hzwin, Set.indicator]
      exact Filter.Tendsto.congr' heq.symm (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => src z) atTop (𝓝 (src z)))
  have hwindowProduct (n : ℕ) :
      (∫ z, srcCut n z ∂μ0) =
        ∫ τ in Ioo (sseq n) (t-sseq n), ∫ x,
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume := by
    let μn : Measure (ℝ × Phase d) :=
      (volume.restrict (Ioo (sseq n) (t-sseq n))).prod (GKEK.gibbs U ε)
    let fs : ℝ → Phase d → ℝ := fun τ x =>
      g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x)
    have hAset : Ioo (sseq n) (t-sseq n) ⊆ Ioo (0 : ℝ) t := by
      rintro τ ⟨hτ1, hτ2⟩
      have hts : t - sseq n < t := by linarith [(hseqBounds n).1]
      exact ⟨lt_trans (hseqBounds n).1 hτ1, lt_trans hτ2 hts⟩
    have hμeq : μn = μ0.restrict (A n) := by
      have hfull : μ0 = (volume.prod (GKEK.gibbs U ε)).restrict fullSet := hμ0
      rw [hfull, Measure.restrict_restrict_of_subset]
      · exact Measure.restrict_prod_eq_prod_univ (μ := volume)
          (ν := GKEK.gibbs U ε) (Ioo (sseq n) (t-sseq n))
      · exact Set.prod_mono hAset (Set.Subset.rfl)
    have hsrcA :
        (∫ z, srcCut n z ∂μ0) = ∫ z, src z ∂μn := by
      have hcutEq : srcCut n =ᵐ[μ0] (A n).indicator src := by
        filter_upwards [] with z
        unfold srcCut
        by_cases hz : z ∈ A n <;> simp [Set.indicator, hz]
      calc
        _ = ∫ z in A n, src z ∂μ0 := by
          rw [← integral_indicator (measurableSet_Ioo.prod MeasurableSet.univ)]
          exact integral_congr_ae hcutEq
        _ = ∫ z, src z ∂μ0.restrict (A n) := rfl
        _ = ∫ z, src z ∂μn := by rw [← hμeq]
    have hInt : Integrable src μn := by
      rw [hμeq]
      exact hsourceInt.mono_measure Measure.restrict_le_self
    have hInt' : Integrable (Function.uncurry fs) μn := by
      change Integrable src μn
      exact hInt
    have h := integral_integral (f := fs) hInt'
    have hEq : (∫ z, src z ∂μn) =
        ∫ τ in Ioo (sseq n) (t-sseq n), ∫ x,
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε := by
      simpa [μn, fs, Function.uncurry, src] using h.symm
    rw [hsrcA, hEq]
  have hsourceIterLimit : Tendsto
      (fun n => ∫ τ in Ioo (sseq n) (t-sseq n), ∫ x,
        (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) atTop
      (𝓝 (∫ τ in Ioo (0 : ℝ) t, ∫ x,
        (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume)) := by
    have hseq : Tendsto (fun n =>
        ∫ τ in Ioo (sseq n) (t-sseq n), ∫ x,
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
            ∂GKEK.gibbs U ε ∂volume) atTop (𝓝 (∫ z, src z ∂μ0)) := by
      apply hsourceSeqLimit.congr'
      exact Filter.Eventually.of_forall fun n => hwindowProduct n
    simpa only [← hsourceFubini] using hseq
  have hendpoint := cauchyDualityEndpointProducts U γ ε T f fStar g gStar κ u uStar
    hu huStar t ht htT
  have hleftLimit : Tendsto (fun n =>
      (∫ x, u (t-sseq n) x * uStar (sseq n) x ∂GKEK.gibbs U ε) -
        (∫ x, u (sseq n) x * uStar (t-sseq n) x ∂GKEK.gibbs U ε)) atTop
      (𝓝 ((∫ x, u t x * fStar x ∂GKEK.gibbs U ε) -
        (∫ x, f x * uStar t x ∂GKEK.gibbs U ε))) := by
    exact (hendpoint.1.comp hsseqWithin).sub (hendpoint.2.comp hsseqWithin)
  have hinterior (n : ℕ) := cauchyDualityInteriorIdentity hd U γ ε T hγ hε hT
    hLip hU0 hConf f fStar g gStar κ u uStar hu huStar
    (sseq n) t (hseqBounds n).1 (hseqBounds n).2.1 htT
  have htsIcc (n : ℕ) : t-sseq n ∈ Icc (0 : ℝ) T := by
    constructor <;> linarith [ht, htT, (hseqBounds n).1, (hseqBounds n).2.1]
  have hsIcc (n : ℕ) : sseq n ∈ Icc (0 : ℝ) T := by
    constructor <;> linarith [ht, htT, (hseqBounds n).1, (hseqBounds n).2.1]
  have hEqSeq (n : ℕ) :
      (∫ x, u (t-sseq n) x * uStar (sseq n) x ∂GKEK.gibbs U ε) -
        (∫ x, u (sseq n) x * uStar (t-sseq n) x ∂GKEK.gibbs U ε) =
      ∫ τ in Ioo (sseq n) (t-sseq n), ∫ x,
        (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume := by
    have hu1 : Integrable (fun x => u (t-sseq n) x * uStar (sseq n) x)
        (GKEK.gibbs U ε) :=
      memLp_one_iff_integrable.mp (MemLp.mul
        (hpqr := ENNReal.HolderConjugate.instTwoTwo)
        (hu.slice_L2 (t-sseq n) (htsIcc n))
        (huStar.slice_L2 (sseq n) (hsIcc n)))
    have hu2 : Integrable (fun x => u (sseq n) x * uStar (t-sseq n) x)
        (GKEK.gibbs U ε) :=
      memLp_one_iff_integrable.mp (MemLp.mul
        (hpqr := ENNReal.HolderConjugate.instTwoTwo)
        (hu.slice_L2 (sseq n) (hsIcc n))
        (huStar.slice_L2 (t-sseq n) (htsIcc n)))
    calc
      (∫ x, u (t-sseq n) x * uStar (sseq n) x ∂GKEK.gibbs U ε) -
          (∫ x, u (sseq n) x * uStar (t-sseq n) x ∂GKEK.gibbs U ε) =
        ∫ x, (u (t-sseq n) x * uStar (sseq n) x -
          u (sseq n) x * uStar (t-sseq n) x) ∂GKEK.gibbs U ε :=
            (integral_sub hu1 hu2).symm
      _ = _ := hinterior n
  have hlim := tendsto_nhds_unique hleftLimit
    (hsourceIterLimit.congr' (Filter.Eventually.of_forall fun n => (hEqSeq n).symm))
  exact hlim


end GKEK.Internal.Cauchy

end
