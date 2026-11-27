/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
import Mathlib.MeasureTheory.Function.L2Space
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolution
import GeometricKineticEK.Helper.Cauchy.CaEqPdeK1CoreEnergyWeightedIbp
import GeometricKineticEK.Helper.Cauchy.CaLemCommutator
import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.AbsorbedSourceLp
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.MollifiedStateLp
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.MollifiedErrorsLp
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.TimeReflection
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.MollifiedDerivativeEquation
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.ForceSlicePairing
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.MollifiedSlicePairing
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.BulkLimit
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.ForceLimit
public import GeometricKineticEK.Helper.Cauchy.CaLemDualityReversedTimeCutoff.ProductDifference

/-! # Localized duality for the reversed-time Cauchy product -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private theorem dualityReversedTimeCutoff_existsPhaseMollifier (d : ℕ) :
    ∃ φ : Phase d → ℝ, IsPhaseMollifier φ := by
  let β : ContDiffBump (0 : Phase d) := ⟨(1 / 2 : ℝ), 1, by norm_num, by norm_num⟩
  let φ : Phase d → ℝ := β.normed volume
  refine ⟨φ, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simpa [φ] using β.contDiff_normed,
      by simpa [φ] using β.hasCompactSupport_normed⟩
  · intro x
    simpa [φ] using β.nonneg_normed (μ := volume) x
  · intro x
    simpa [φ] using β.normed_neg (μ := volume) x
  · simpa [φ, β] using (β.tsupport_normed_eq (μ := volume)).subset
  · simpa [φ] using β.integral_normed (μ := volume)

private theorem dualityReversedTimeCutoff_lpNormSq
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

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- The L² bilinear continuity estimate has several nested measure and norm coercions.
private theorem dualityReversedTimeCutoff_bilinearLimit
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [SFinite μ]
    (χ : α → ℝ) (hχ : AEStronglyMeasurable χ μ) (C : ℝ)
    (hχbound : ∀ᵐ x ∂μ, ‖χ x‖ ≤ C)
    (aSeq : ℕ → α → ℝ) (a : α → ℝ)
    (ha : (∀ n, MemLp (aSeq n) 2 μ) ∧ MemLp a 2 μ ∧
      Tendsto (fun n => eLpNorm (aSeq n - a) 2 μ) atTop (𝓝 0))
    (bSeq : ℕ → α → ℝ) (b : α → ℝ)
    (hb : (∀ n, MemLp (bSeq n) 2 μ) ∧ MemLp b 2 μ ∧
      Tendsto (fun n => eLpNorm (bSeq n - b) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, χ x * (aSeq n x * bSeq n x) ∂μ) atTop
      (𝓝 (∫ x, χ x * (a x * b x) ∂μ)) := by
  letI dualityReversedTimeCutoffBilinearFactTwoL2 :
      Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hχa (f : α → ℝ) (hf : MemLp f 2 μ) : MemLp (fun x => χ x * f x) 2 μ := by
    refine hf.of_le_mul (c := C) (hχ.mul hf.aestronglyMeasurable) ?_
    filter_upwards [hχbound] with x hx
    change ‖χ x * f x‖ ≤ C * ‖f x‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have haχ : (∀ n, MemLp (fun x => χ x * aSeq n x) 2 μ) ∧
      MemLp (fun x => χ x * a x) 2 μ ∧
      Tendsto (fun n => eLpNorm (fun x => χ x * aSeq n x - χ x * a x) 2 μ)
        atTop (𝓝 0) := by
    refine ⟨fun n => hχa (aSeq n) (ha.1 n), hχa a ha.2.1, ?_⟩
    have hbound : ∀ n, eLpNorm (fun x => χ x * aSeq n x - χ x * a x) 2 μ ≤
        ENNReal.ofReal C * eLpNorm (aSeq n - a) 2 μ := by
      intro n
      have hstrong : AEStronglyMeasurable (fun x => χ x * aSeq n x - χ x * a x) μ :=
        hχ.mul (ha.1 n).aestronglyMeasurable |>.sub (hχ.mul ha.2.1.aestronglyMeasurable)
      have hpoint : ∀ᵐ x ∂μ,
          ‖χ x * aSeq n x - χ x * a x‖ ≤ C * ‖(aSeq n - a) x‖ := by
        filter_upwards [hχbound] with x hx
        rw [show χ x * aSeq n x - χ x * a x = χ x * (aSeq n x - a x) by ring, norm_mul]
        exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
      calc
        _ = eLpNorm (fun x => χ x * aSeq n x - χ x * a x) 2 μ := rfl
        _ ≤ ENNReal.ofReal C * eLpNorm (aSeq n - a) 2 μ :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul hstrong hpoint 2
    have hupper : Tendsto
        (fun n => ENNReal.ofReal C * eLpNorm (aSeq n - a) 2 μ) atTop (𝓝 0) := by
      have hupper' := (ENNReal.continuous_const_mul
        (by simp : ENNReal.ofReal C ≠ (∞ : ℝ≥0∞))).tendsto 0 |>.comp ha.2.2
      have hfun : (fun n => ENNReal.ofReal C * eLpNorm (aSeq n - a) 2 μ) =
          (fun x => ENNReal.ofReal C * x) ∘
            (fun n => eLpNorm (aSeq n - a) 2 μ) := by
        funext n
        rfl
      rw [hfun]
      simpa only [mul_zero] using hupper'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds hupper
    · intro n
      exact bot_le
    · exact hbound
  have haχConv :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (fun n x => χ x * aSeq n x)
      haχ.1 (fun x => χ x * a x) haχ.2.1).2 haχ.2.2
  have hbConv :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' bSeq hb.1 b hb.2.1).2 hb.2.2
  have hinnerConv : Tendsto
      (fun n => inner ℝ ((haχ.1 n).toLp (fun x => χ x * aSeq n x))
        ((hb.1 n).toLp (bSeq n))) atTop
      (𝓝 (inner ℝ (haχ.2.1.toLp (fun x => χ x * a x)) (hb.2.1.toLp b))) := by
    exact (continuous_inner.tendsto _).comp (haχConv.prodMk_nhds hbConv)
  have hpair (n : ℕ) :
      ∫ x, χ x * (aSeq n x * bSeq n x) ∂μ =
        inner ℝ ((haχ.1 n).toLp (fun x => χ x * aSeq n x))
          ((hb.1 n).toLp (bSeq n)) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(haχ.1 n).coeFn_toLp, (hb.1 n).coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial]
    ring
  have hpair0 :
      ∫ x, χ x * (a x * b x) ∂μ =
        inner ℝ (haχ.2.1.toLp (fun x => χ x * a x)) (hb.2.1.toLp b) := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [haχ.2.1.coeFn_toLp, hb.2.1.coeFn_toLp] with x hx hy
    rw [hx, hy]
    simp only [RCLike.inner_apply', starRingEnd_apply, star_trivial]
    ring
  have hseq : (fun n => ∫ x, χ x * (aSeq n x * bSeq n x) ∂μ) =ᶠ[atTop]
      (fun n => inner ℝ ((haχ.1 n).toLp (fun x => χ x * aSeq n x))
        ((hb.1 n).toLp (bSeq n))) := Filter.Eventually.of_forall hpair
  rw [hpair0]
  exact hinnerConv.congr' hseq.symm

private theorem dualityReversedTimeCutoff_weaklyContinuous
    {d : ℕ} (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ)
    (hu : ∀ t, t ∈ Icc 0 T → MemLp (u t) (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hcont : ∀ t₀, t₀ ∈ Icc 0 T →
      Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε)
        (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    GKEK.Internal.Cauchy.WeaklyContinuousL2OnStrip U ε T u := by
  refine ⟨hu, ?_⟩
  intro v
  let V : ℝ → Lp ℝ (2 : ℝ≥0∞) (GKEK.gibbs U ε) := fun t =>
    if ht : t ∈ Icc 0 T then (hu t ht).toLp (u t) else 0
  have hVcont : ∀ t₀, t₀ ∈ Icc 0 T → ContinuousWithinAt V (Icc 0 T) t₀ := by
    intro t₀ ht₀
    have hroot := (Real.continuous_sqrt.tendsto 0).comp (hcont t₀ ht₀)
    have hnorm :
        Tendsto (fun t => (eLpNorm (u t - u t₀) (2 : ℝ≥0∞)
          (GKEK.gibbs U ε)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
      have hae : ∀ t, t ∈ Icc 0 T →
          (eLpNorm (u t - u t₀) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal =
            Real.sqrt (∫ x, (u t x - u t₀ x) ^ 2 ∂GKEK.gibbs U ε) := by
        intro t ht
        exact dualityReversedTimeCutoff_lpNormSq _ _
          ((hu t ht).sub (hu t₀ ht₀))
      have hEq :
          (fun t => (eLpNorm (u t - u t₀) (2 : ℝ≥0∞)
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
    have hdist : ∀ t, t ∈ Icc 0 T → dist (V t) (V t₀) =
        (eLpNorm (u t - u t₀) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal := by
      intro t ht
      simp only [V, dite_eq_left ht, dite_eq_left ht₀, Lp.dist_def]
      have hcoe : (fun x => ((hu t ht).toLp (u t) x -
          (hu t₀ ht₀).toLp (u t₀) x)) =ᵐ[GKEK.gibbs U ε]
          (fun x => u t x - u t₀ x) := by
        filter_upwards [(hu t ht).coeFn_toLp, (hu t₀ ht₀).coeFn_toLp] with x hx hx₀
        rw [hx, hx₀]
      change (eLpNorm (fun x => ((hu t ht).toLp (u t)) x -
        ((hu t₀ ht₀).toLp (u t₀)) x) (2 : ℝ≥0∞) (GKEK.gibbs U ε)).toReal = _
      exact congrArg ENNReal.toReal (eLpNorm_congr_ae hcoe)
    apply Filter.Tendsto.congr' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hdist t ht).symm
  intro t₀ ht₀
  have hinner : ContinuousWithinAt (fun t => inner ℝ v (V t)) (Icc 0 T) t₀ := by
    exact ContinuousWithinAt.inner continuousWithinAt_const (hVcont t₀ ht₀)
  have hpair : ∀ᶠ t in 𝓝[Icc 0 T] t₀,
      (∫ x, v x * u t x ∂GKEK.gibbs U ε) = inner ℝ v (V t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [V, dite_eq_left ht]
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hu t ht).coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
    rw [hx]
    ring
  exact hinner.congr_of_eventuallyEq_of_mem hpair ht₀

private theorem dualityReversedTimeCutoff_mollifiedEndpoints
    {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (direction : GKEK.KineticOperatorDirection)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u : ℝ → Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ uδ Dδ : ℝ × Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ K)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      Measurable Dδ ∧
      MemLp Dδ 2 (volume.restrict (Ioo 0 T ×ˢ K)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        HasDerivAt (fun s => uδ (s, x)) (Dδ (t, x)) t) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ x,
        Dδ (t, x) =
          ∫ y, u t y * phaseLebesgueAdjointFor direction U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume +
          phaseMollify φ δ (fun y : Phase d => g (t, y) - κ y * u t y) x) ∧
      (∀ ψ : ℝ × Phase d → ℝ, GKEK.IsSmoothCompactTimePhaseTest ψ →
        tsupport ψ ⊆ Ioo 0 T ×ˢ K →
        ∫ z in Ioo 0 T ×ˢ K, Dδ z * ψ z ∂(volume.prod volume) =
          ∫ z in Ioo 0 T ×ˢ K,
            (if direction = .forward then GKEK.generator U γ ε uδ z
             else GKEK.adjOp U γ ε uδ z) * ψ z ∂(volume.prod volume) +
          ∫ z in Ioo 0 T ×ˢ K,
            (phaseMollify φ δ
                (fun y : Phase d => g (z.1,y) - κ y * u z.1 y) z.2 -
              commutator (Function.uncurry u) direction γ φ δ z.1 z.2) * ψ z
              ∂(volume.prod volume) -
          (if direction = .forward then 1 else -1) *
            ∫ z in Ioo 0 T ×ˢ K,
              inner ℝ (forceCommutator U φ δ (Function.uncurry u) z.1 z.2)
                (gradP ψ z) ∂(volume.prod volume)) ∧
      (∀ t, t ∈ Icc 0 T → ∀ x,
        uδ (t, x) = phaseMollify φ δ (u t) x) ∧
      (∀ x, uδ (0,x) = phaseMollify φ δ f x) ∧
      (∀ x, ContinuousOn (fun t => uδ (t, x)) (Icc 0 T) ∧
        IntervalIntegrable (fun s => Dδ (s, x)) volume 0 T ∧
        ∀ t ∈ Icc 0 T,
          uδ (t, x) = phaseMollify φ δ f x +
            ∫ s in Icc 0 t, Dδ (s, x) ∂volume) ∧
      (∀ t, t ∈ Icc 0 T → ∀ η : ℝ≥0∞, 0 < η →
        ∃ δ₀ : ℝ, 0 < δ₀ ∧
          ∀ δsmall : {δ : ℝ // 0 < δ}, δsmall.1 < δ₀ →
            eLpNorm (fun x => phaseMollify φ δsmall (u t) x - u t x)
              2 (volume.restrict K) < η) := by
  obtain ⟨G₀, _huMem, hG₀mem, hG₀weak⟩ := hsol.graph
  have hrep := dualityReversedTimeCutoff_weaklyContinuous U ε T u
    hsol.slice_L2 hsol.cont_L2
  exact pdeKineticEvolutionMollifiedEndpoints hd U γ ε T hγ hε hT hLip hU0
    hConf direction u f g κ hsol.data.2 hsol.weak hrep hsol.bounded
    G₀ hG₀weak hG₀mem φ hφ δ K hK

private theorem dualityReversedTimeCutoff_mollifiedSliceL2Tendsto
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (direction : GKEK.KineticOperatorDirection)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K : Set (Phase d)) (hK : IsCompact K)
    (δseq : ℕ → {δ : ℝ // 0 < δ})
    (hδseq : Tendsto (fun n => (δseq n).1) atTop (𝓝 0))
    (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
    Tendsto (fun n => eLpNorm
      (fun x => phaseMollify φ (δseq n) (u τ) x - u τ x)
      2 (volume.restrict K)) atTop (𝓝 0) := by
  have hrep := dualityReversedTimeCutoff_weaklyContinuous U ε T u
    hsol.slice_L2 hsol.cont_L2
  have hsmall := pdeKineticEvolutionMollifiedEndpoints_fixedTimeLocalL2Convergence
    U ε T hε hLip hU0 u hrep φ hφ K hK τ hτ
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ₀, hδ₀, hδsmall⟩ := hsmall η hη
  filter_upwards [hδseq.eventually (Iio_mem_nhds hδ₀)] with n hn
  exact (hδsmall (δseq n) hn).le

private theorem dualityReversedTimeCutoff_gibbsLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity (fun x =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        dsimp [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

set_option linter.style.haveILetI false in
private theorem dualityReversedTimeCutoff_mollifiedSliceGibbsMemLp
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (direction : GKEK.KineticOperatorDirection)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K : Set (Phase d)) (hK : IsCompact K)
    (δ : {δ : ℝ // 0 < δ}) (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
    MemLp (phaseMollify φ δ (u τ)) 2 ((GKEK.gibbs U ε).restrict K) := by
  let μ : Measure (Phase d) := (GKEK.gibbs U ε).restrict K
  have hGibbsLe := dualityReversedTimeCutoff_gibbsLeVolume U ε hε hU0
  have hμle : μ ≤ volume.restrict K := by
    exact Measure.restrict_mono Set.Subset.rfl hGibbsLe
  have hμfinite : μ Set.univ < ⊤ := by
    exact lt_of_le_of_lt (Measure.le_iff'.1 hμle Set.univ) (by
      simpa using hK.measure_lt_top)
  letI instCauchyReversedTimeCutoffLocalGibbsFinite : IsFiniteMeasure μ := ⟨hμfinite⟩
  have hrep := dualityReversedTimeCutoff_weaklyContinuous U ε T u
    hsol.slice_L2 hsol.cont_L2
  have hsmooth := pdeKineticEvolutionMollifiedEndpoints_sliceSmooth
    U ε T hε hLip hU0 u hrep φ hφ δ τ hτ
  have hcont : Continuous (phaseMollify φ δ (u τ)) := hsmooth.continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  let C : ℝ := max B 0
  have hbound : ∀ᵐ x ∂μ, ‖phaseMollify φ δ (u τ) x‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact (hB x hx).trans (le_max_left _ _)
  have hmemTop : MemLp (phaseMollify φ δ (u τ)) ⊤ μ :=
    memLp_top_of_bound hcont.aestronglyMeasurable C hbound
  exact hmemTop.mono_exponent (by norm_num)

private theorem dualityReversedTimeCutoff_mollifiedSliceGibbsL2Tendsto
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (direction : GKEK.KineticOperatorDirection)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u : ℝ → Phase d → ℝ)
    (hsol : GKEK.IsKineticCauchySolution direction U γ ε T f g κ u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (K : Set (Phase d)) (hK : IsCompact K)
    (δseq : ℕ → {δ : ℝ // 0 < δ})
    (hδseq : Tendsto (fun n => (δseq n).1) atTop (𝓝 0))
    (τ : ℝ) (hτ : τ ∈ Icc 0 T) :
    Tendsto (fun n => eLpNorm
      (fun x => phaseMollify φ (δseq n) (u τ) x - u τ x)
      2 ((GKEK.gibbs U ε).restrict K)) atTop (𝓝 0) := by
  have hvol := dualityReversedTimeCutoff_mollifiedSliceL2Tendsto
    U γ ε T direction f g κ hε hLip hU0 u hsol φ hφ K hK δseq hδseq τ hτ
  have hGibbsLe := dualityReversedTimeCutoff_gibbsLeVolume U ε hε hU0
  have hμle : (GKEK.gibbs U ε).restrict K ≤ volume.restrict K :=
    Measure.restrict_mono Set.Subset.rfl hGibbsLe
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  filter_upwards [ENNReal.tendsto_nhds_zero.mp hvol η hη] with n hn
  exact (eLpNorm_mono_measure _ hμle).trans hn

set_option linter.style.haveILetI false in
private theorem dualityReversedTimeCutoff_endpointBilinearLimit
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u uStar : ℝ → Phase d → ℝ)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ)
    (K : Set (Phase d)) (hK : IsCompact K)
    (δseq : ℕ → {δ : ℝ // 0 < δ})
    (hδseq : Tendsto (fun n => (δseq n).1) atTop (𝓝 0))
    (r τ : ℝ) (hr : r ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) :
    Tendsto (fun n => ∫ x,
      χ x * (phaseMollify φ (δseq n) (u r) x *
        phaseMollify φ (δseq n) (uStar τ) x)
        ∂((GKEK.gibbs U ε).restrict K)) atTop
      (𝓝 (∫ x, χ x * (u r x * uStar τ x)
        ∂((GKEK.gibbs U ε).restrict K))) := by
  let μ : Measure (Phase d) := (GKEK.gibbs U ε).restrict K
  letI instCauchyReversedTimeCutoffLocalGibbsSFinite : SFinite μ := by
    dsimp [μ, GKEK.gibbs]
    infer_instance
  have huLimit : MemLp (u r) 2 μ :=
    (hu.slice_L2 r hr).mono_measure Measure.restrict_le_self
  have huStarLimit : MemLp (uStar τ) 2 μ :=
    (huStar.slice_L2 τ hτ).mono_measure Measure.restrict_le_self
  have huSeq : ∀ n, MemLp
      (phaseMollify φ (δseq n) (u r)) 2 μ := by
    intro n
    exact dualityReversedTimeCutoff_mollifiedSliceGibbsMemLp U γ ε T
      .forward f g κ hε hLip hU0 u hu φ hφ K hK (δseq n) r hr
  have huStarSeq : ∀ n, MemLp
      (phaseMollify φ (δseq n) (uStar τ)) 2 μ := by
    intro n
    exact dualityReversedTimeCutoff_mollifiedSliceGibbsMemLp U γ ε T
      .adjoint fStar gStar κ hε hLip hU0 uStar huStar φ hφ K hK (δseq n) τ hτ
  have huConv := dualityReversedTimeCutoff_mollifiedSliceGibbsL2Tendsto
    U γ ε T .forward f g κ hε hLip hU0 u hu φ hφ K hK δseq hδseq r hr
  have huStarConv := dualityReversedTimeCutoff_mollifiedSliceGibbsL2Tendsto
    U γ ε T .adjoint fStar gStar κ hε hLip hU0 uStar huStar φ hφ K hK δseq hδseq τ hτ
  obtain ⟨Bχ, hBχ⟩ := hχ.2.exists_bound_of_continuousOn hχ.1.continuous.continuousOn
  let Cχ : ℝ := max Bχ 0
  have hχbound : ∀ᵐ x ∂μ, ‖χ x‖ ≤ Cχ := by
    filter_upwards with x
    by_cases hx : x ∈ tsupport χ
    · exact (hBχ x hx).trans (le_max_left _ _)
    · have hzero : χ x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact hx
      simp [hzero, Cχ]
  exact dualityReversedTimeCutoff_bilinearLimit μ χ hχ.1.continuous.aestronglyMeasurable
    Cχ hχbound
    (fun n x => phaseMollify φ (δseq n) (u r) x) (u r)
    ⟨huSeq, huLimit, huConv⟩
    (fun n x => phaseMollify φ (δseq n) (uStar τ) x) (uStar τ)
    ⟨huStarSeq, huStarLimit, huStarConv⟩

private theorem dualityReversedTimeCutoff_fullIntegral_eq_restrict_of_zeroOutside
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {K : Set α}
    (hK : MeasurableSet K) (F : α → ℝ)
    (hF : ∀ x, x ∉ K → F x = 0) :
    ∫ x, F x ∂μ = ∫ x, F x ∂(μ.restrict K) := by
  have hset : ∫ x in K, F x ∂μ = ∫ x, F x ∂μ := by
    rw [← integral_indicator hK]
    congr 1
    funext x
    by_cases hx : x ∈ K <;> simp [hx, hF]
  calc
    ∫ x, F x ∂μ = ∫ x in K, F x ∂μ := hset.symm
    _ = ∫ x, F x ∂(μ.restrict K) := rfl

private theorem dualityReversedTimeCutoff_endpointBilinearLimitFull
    {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (u uStar : ℝ → Phase d → ℝ)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (χ : Phase d → ℝ) (hχ : IsPhaseTest χ)
    (δseq : ℕ → {δ : ℝ // 0 < δ})
    (hδseq : Tendsto (fun n => (δseq n).1) atTop (𝓝 0))
    (r τ : ℝ) (hr : r ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) :
    Tendsto (fun n => ∫ x,
      χ x * (phaseMollify φ (δseq n) (u r) x *
        phaseMollify φ (δseq n) (uStar τ) x) ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χ x * (u r x * uStar τ x) ∂GKEK.gibbs U ε)) := by
  let K : Set (Phase d) := tsupport χ
  have hK : IsCompact K := hχ.2
  have hzero (a b : Phase d → ℝ) :
      ∀ x, x ∉ K → χ x * (a x * b x) = 0 := by
    intro x hx
    have hχzero : χ x = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      exact hx
    simp [hχzero]
  have hlocal := dualityReversedTimeCutoff_endpointBilinearLimit U γ ε T hε
    hLip hU0 u uStar f fStar g gStar κ hu huStar φ hφ χ hχ K hK
    δseq hδseq r τ hr hτ
  have heqSeq (n : ℕ) :
      (∫ x, χ x * (phaseMollify φ (δseq n) (u r) x *
        phaseMollify φ (δseq n) (uStar τ) x) ∂GKEK.gibbs U ε) =
      ∫ x, χ x * (phaseMollify φ (δseq n) (u r) x *
        phaseMollify φ (δseq n) (uStar τ) x)
          ∂((GKEK.gibbs U ε).restrict K) := by
    exact dualityReversedTimeCutoff_fullIntegral_eq_restrict_of_zeroOutside
      hK.measurableSet _ (hzero (fun x => phaseMollify φ (δseq n) (u r) x)
        (fun x => phaseMollify φ (δseq n) (uStar τ) x))
  have heqLimit :
      (∫ x, χ x * (u r x * uStar τ x) ∂GKEK.gibbs U ε) =
      ∫ x, χ x * (u r x * uStar τ x)
        ∂((GKEK.gibbs U ε).restrict K) := by
    exact dualityReversedTimeCutoff_fullIntegral_eq_restrict_of_zeroOutside
      hK.measurableSet _ (hzero (u r) (uStar τ))
  rw [heqLimit]
  exact hlocal.congr' (Filter.Eventually.of_forall fun n => (heqSeq n).symm)

private theorem dualityReversedTimeCutoff_innerGradientMul
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f g : E → ℝ)
    (hf : ∀ x, DifferentiableAt ℝ f x) (hg : ∀ x, DifferentiableAt ℝ g x)
    (x v : E) :
    inner ℝ v (gradient (fun y => f y * g y) x) =
      f x * inner ℝ v (gradient g x) + g x * inner ℝ v (gradient f x) := by
  rw [real_inner_comm, inner_gradient_left, fderiv_fun_mul (hf x) (hg x)]
  simp only [add_apply]
  change f x * fderiv ℝ g x v + g x * fderiv ℝ f x v = _
  simp [inner_gradient_right]

private theorem dualityReversedTimeCutoff_phaseQSliceContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (p : Pos d) :
    ContDiff ℝ ∞ (fun q : Pos d => a (Phase.mk q p)) := by
  have hmap : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q p) := by
    have hpair : ContDiff ℝ ∞ (fun q : Pos d => (q, p)) :=
      contDiff_id.prodMk contDiff_const
    simpa only [Phase.mk, Function.comp_def] using
      (WithLp.contDiff_toLp.comp hpair)
  exact ha.comp hmap

private theorem dualityReversedTimeCutoff_phasePSliceContDiff {d : ℕ}
    (a : Phase d → ℝ) (ha : ContDiff ℝ ∞ a) (q : Pos d) :
    ContDiff ℝ ∞ (fun p : Pos d => a (Phase.mk q p)) := by
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk q p) := by
    have hpair : ContDiff ℝ ∞ (fun p : Pos d => (q, p)) :=
      contDiff_const.prodMk contDiff_id
    simpa only [Phase.mk, Function.comp_def] using
      (WithLp.contDiff_toLp.comp hpair)
  exact ha.comp hmap

private theorem dualityReversedTimeCutoff_hamiltonianTransportMul {d : ℕ}
    (U : Pos d → ℝ) (a b : Phase d → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : Phase d) :
    hamiltonianTransport U (fun z => a z.2 * b z.2) (0, x) =
      a x * hamiltonianTransport U (fun z => b z.2) (0, x) +
        b x * hamiltonianTransport U (fun z => a z.2) (0, x) := by
  have hqa := dualityReversedTimeCutoff_phaseQSliceContDiff a ha x.p
  have hqb := dualityReversedTimeCutoff_phaseQSliceContDiff b hb x.p
  have hpa := dualityReversedTimeCutoff_phasePSliceContDiff a ha x.q
  have hpb := dualityReversedTimeCutoff_phasePSliceContDiff b hb x.q
  have hqad (q : Pos d) : DifferentiableAt ℝ (fun y => a (Phase.mk y x.p)) q :=
    (hqa.differentiable (by norm_num)).differentiableAt
  have hqbd (q : Pos d) : DifferentiableAt ℝ (fun y => b (Phase.mk y x.p)) q :=
    (hqb.differentiable (by norm_num)).differentiableAt
  have hpad (p : Pos d) : DifferentiableAt ℝ (fun y => a (Phase.mk x.q y)) p :=
    (hpa.differentiable (by norm_num)).differentiableAt
  have hpbd (p : Pos d) : DifferentiableAt ℝ (fun y => b (Phase.mk x.q y)) p :=
    (hpb.differentiable (by norm_num)).differentiableAt
  unfold hamiltonianTransport
  change inner ℝ x.p (gradient
      (fun q => a (Phase.mk q x.p) * b (Phase.mk q x.p)) x.q) -
    inner ℝ (gradient U x.q) (gradient
      (fun p => a (Phase.mk x.q p) * b (Phase.mk x.q p)) x.p) = _
  rw [dualityReversedTimeCutoff_innerGradientMul _ _ hqad hqbd x.q x.p,
    dualityReversedTimeCutoff_innerGradientMul _ _ hpad hpbd x.p (gradient U x.q)]
  simp only [GKEK.gradQ, GKEK.gradP]
  have hx : Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  rw [hx]
  ring

private theorem dualityReversedTimeCutoff_operatorDecomposition {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (a b : Phase d → ℝ) (x : Phase d) :
    generator U γ ε (fun z => a z.2) (0, x) =
        hamiltonianTransport U (fun z => a z.2) (0, x) +
          γ * ε * GKEK.lapP (fun z => a z.2) (0, x) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => a z.2) (0, x)) ∧
      adjOp U γ ε (fun z => b z.2) (0, x) =
        -hamiltonianTransport U (fun z => b z.2) (0, x) +
          γ * ε * GKEK.lapP (fun z => b z.2) (0, x) -
            γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0, x)) := by
  constructor <;>
    simp [GKEK.generator, GKEK.adjOp, hamiltonianTransport,
      inner_add_left, inner_sub_left, inner_smul_left] <;> ring

private theorem dualityReversedTimeCutoff_operatorProduct {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (a b : Phase d → ℝ)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (x : Phase d) :
    b x * generator U γ ε (fun z => a z.2) (0, x) -
        a x * adjOp U γ ε (fun z => b z.2) (0, x) =
      hamiltonianTransport U (fun z => a z.2 * b z.2) (0, x) +
        b x * (γ * ε * GKEK.lapP (fun z => a z.2) (0, x) -
          γ * inner ℝ x.p (GKEK.gradP (fun z => a z.2) (0, x))) -
        a x * (γ * ε * GKEK.lapP (fun z => b z.2) (0, x) -
          γ * inner ℝ x.p (GKEK.gradP (fun z => b z.2) (0, x))) := by
  have hparts := dualityReversedTimeCutoff_operatorDecomposition U γ ε a b x
  rw [hparts.1, hparts.2,
    dualityReversedTimeCutoff_hamiltonianTransportMul U a b ha hb x]
  ring

private theorem dualityReversedTimeCutoff_acProductRule
    {s r : ℝ} (hsr : s ≤ r) (a b da db : ℝ → ℝ)
    (ha : AbsolutelyContinuousOnInterval a s r)
    (hb : AbsolutelyContinuousOnInterval b s r)
    (hda : ∀ᵐ τ ∂(volume.restrict (Ioo s r)), HasDerivAt a (da τ) τ)
    (hdb : ∀ᵐ τ ∂(volume.restrict (Ioo s r)), HasDerivAt b (db τ) τ) :
    ∫ τ in Ioo s r, da τ * b τ + a τ * db τ ∂volume =
      a r * b r - a s * b s := by
  have hprod := AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub ha hb
  have hprod' :
      ∫ τ in Ioo s r, deriv a τ * b τ + a τ * deriv b τ ∂volume =
        a r * b r - a s * b s := by
    simpa only [intervalIntegral.integral_of_le hsr, integral_Ioc_eq_integral_Ioo]
      using hprod
  have hderiv :
      (fun τ => deriv a τ * b τ + a τ * deriv b τ) =ᵐ[volume.restrict (Ioo s r)]
        (fun τ => da τ * b τ + a τ * db τ) := by
    filter_upwards [hda, hdb] with τ hdaτ hdbτ
    rw [hdaτ.deriv, hdbτ.deriv]
  rw [← integral_congr_ae hderiv]
  exact hprod'

private theorem dualityReversedTimeCutoff_prefixPrimitiveAbsolutelyContinuous
    {s r T : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrT : r ≤ T)
    (D : ℝ → ℝ) (f : ℝ) (u : ℝ → ℝ)
    (hD : IntervalIntegrable D volume 0 T)
    (hprim : ∀ τ, τ ∈ Icc 0 T →
      u τ = f + ∫ y in Icc 0 τ, D y ∂volume) :
    AbsolutelyContinuousOnInterval u s r := by
  have hprimitive : AbsolutelyContinuousOnInterval
      (fun τ => ∫ y in (0 : ℝ)..τ, D y ∂volume) 0 T :=
    hD.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => f) 0 T := by
    rw [absolutelyContinuousOnInterval_iff]
    intro η hη
    refine ⟨η, hη, ?_⟩
    intro E _hE _hlen
    simpa using hη
  have hmodel : AbsolutelyContinuousOnInterval
      (fun τ => f + ∫ y in (0 : ℝ)..τ, D y ∂volume) 0 T := by
    have hsum := hconst.add hprimitive
    convert hsum using 1
  have hTnonneg : 0 ≤ T := le_trans hs (le_trans hsr hrT)
  have hsub : uIcc s r ⊆ uIcc 0 T := by
    rw [uIcc_of_le hsr, uIcc_of_le hTnonneg]
    rintro τ ⟨hsτ, hτr⟩
    exact ⟨le_trans hs hsτ, le_trans hτr hrT⟩
  have hmodelLocal : AbsolutelyContinuousOnInterval
      (fun τ => f + ∫ y in (0 : ℝ)..τ, D y ∂volume) s r := hmodel.mono hsub
  apply hmodelLocal.congr
  intro τ hτ
  rw [uIcc_of_le hsr] at hτ
  have hτ0 : 0 ≤ τ := le_trans hs hτ.1
  have hτT : τ ≤ T := le_trans hτ.2 hrT
  have hIntEq : (∫ y in Icc 0 τ, D y ∂volume) =
      ∫ y in (0 : ℝ)..τ, D y ∂volume := by
    rw [intervalIntegral.integral_of_le hτ0, ← integral_Icc_eq_integral_Ioc]
  rw [hprim τ ⟨hτ0,hτT⟩, hIntEq]

private theorem dualityReversedTimeCutoff_primitiveAbsolutelyContinuous
    {s r : ℝ} (hsr : s ≤ r) (D : ℝ → ℝ) (f : ℝ) (u : ℝ → ℝ)
    (hD : IntervalIntegrable D volume s r)
    (hprim : ∀ τ, τ ∈ Icc s r →
      u τ = f + ∫ y in Icc s τ, D y ∂volume) :
    AbsolutelyContinuousOnInterval u s r := by
  have hprimitive : AbsolutelyContinuousOnInterval
      (fun τ => ∫ y in s..τ, D y ∂volume) s r :=
    hD.absolutelyContinuousOnInterval_intervalIntegral (c := s) (by
      rw [uIcc_of_le hsr]
      exact ⟨le_rfl, hsr⟩)
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ => f) s r := by
    rw [absolutelyContinuousOnInterval_iff]
    intro η hη
    refine ⟨η, hη, ?_⟩
    intro E _hE _hlen
    simpa using hη
  have hmodel : AbsolutelyContinuousOnInterval
      (fun τ => f + ∫ y in s..τ, D y ∂volume) s r := by
    have hsum := hconst.add hprimitive
    convert hsum using 1
  apply hmodel.congr
  intro τ hτ
  rw [uIcc_of_le hsr] at hτ
  have hsτ : s ≤ τ := hτ.1
  have hIntEq : (∫ y in Icc s τ, D y ∂volume) = ∫ y in s..τ, D y ∂volume := by
    rw [intervalIntegral.integral_of_le hsτ, ← integral_Icc_eq_integral_Ioc]
  rw [hprim τ hτ, hIntEq]

private theorem dualityReversedTimeCutoff_reversedPrimitiveAbsolutelyContinuous
    {s r T t : ℝ} (hsr : s ≤ r) (ht0 : 0 ≤ t - r) (htT : t - s ≤ T)
    (D : ℝ → ℝ) (f : ℝ) (u : ℝ → ℝ)
    (hD : IntervalIntegrable D volume 0 T)
    (hprim : ∀ τ, τ ∈ Icc 0 T →
      u τ = f + ∫ y in Icc 0 τ, D y ∂volume) :
    AbsolutelyContinuousOnInterval (fun τ => u (t - τ)) s r := by
  have hts : t - r ≤ t - s := sub_le_sub_left hsr t
  have hTnonneg : 0 ≤ T := le_trans (le_trans ht0 hts) htT
  have hwindow : uIcc (t - r) (t - s) ⊆ uIcc 0 T := by
    rw [uIcc_of_le hts, uIcc_of_le hTnonneg]
    rintro y ⟨hyr, hys⟩
    exact ⟨le_trans ht0 hyr, le_trans hys htT⟩
  have hDwindow : IntervalIntegrable D volume (t - r) (t - s) :=
    hD.mono_set hwindow
  have hDrev : IntervalIntegrable (fun y => -D (t - y)) volume s r := by
    have hcomp := hDwindow.comp_sub_left t
    have hsymm := hcomp.symm.neg
    change IntervalIntegrable (fun y => -(D (t - y))) volume (t - (t - s)) (t - (t - r))
      at hsymm
    simpa only [sub_sub_cancel] using hsymm
  have hprimRev : ∀ τ, τ ∈ Icc s r →
      u (t - τ) = u (t - s) + ∫ y in Icc s τ, -D (t - y) ∂volume := by
    intro τ hτ
    have hA : 0 ≤ t - τ := le_trans ht0 (sub_le_sub_left hτ.2 t)
    have hB : t - τ ≤ t - s := sub_le_sub_left hτ.1 t
    have hAT : t - τ ≤ T := le_trans hB htT
    have hB0 : 0 ≤ t - s := le_trans ht0 (sub_le_sub_left hsr t)
    have hAeq := hprim (t - τ) ⟨hA,hAT⟩
    have hBeq := hprim (t - s) ⟨hB0,htT⟩
    have hTnonneg : 0 ≤ T := le_trans hB0 htT
    have hD0A : IntervalIntegrable D volume 0 (t - τ) :=
      hD.mono_set (by
        rw [uIcc_of_le hA, uIcc_of_le hTnonneg]
        rintro y ⟨hy0, hyA⟩
        exact ⟨hy0, le_trans hyA hAT⟩)
    have hDAB : IntervalIntegrable D volume (t - τ) (t - s) :=
      hDwindow.mono_set (by
        rw [uIcc_of_le hB, uIcc_of_le hts]
        rintro y ⟨hyA, hyB⟩
        exact ⟨le_trans (sub_le_sub_left hτ.2 t) hyA,
          hyB⟩)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hD0A hDAB
    have hcomp := intervalIntegral.integral_comp_sub_left (a := s) (b := τ) D t
    have hseg : (∫ y in Icc (t - τ) (t - s), D y ∂volume) =
        ∫ y in Icc s τ, D (t - y) ∂volume := by
      calc
        (∫ y in Icc (t - τ) (t - s), D y ∂volume) =
          ∫ y in (t - τ)..(t - s), D y ∂volume := by
          rw [intervalIntegral.integral_of_le hB, ← integral_Icc_eq_integral_Ioc]
        _ = ∫ y in s..τ, D (t - y) ∂volume := hcomp.symm
        _ = ∫ y in Icc s τ, D (t - y) ∂volume := by
          rw [intervalIntegral.integral_of_le hτ.1, ← integral_Icc_eq_integral_Ioc]
    have hIA : (∫ y in Icc 0 (t - τ), D y ∂volume) =
        ∫ y in (0:ℝ)..(t - τ), D y ∂volume := by
      rw [intervalIntegral.integral_of_le hA, ← integral_Icc_eq_integral_Ioc]
    have hIAB : (∫ y in Icc (t - τ) (t - s), D y ∂volume) =
        ∫ y in (t - τ)..(t - s), D y ∂volume := by
      rw [intervalIntegral.integral_of_le hB, ← integral_Icc_eq_integral_Ioc]
    have hIB : (∫ y in Icc 0 (t - s), D y ∂volume) =
        ∫ y in (0:ℝ)..(t - s), D y ∂volume := by
      rw [intervalIntegral.integral_of_le hB0, ← integral_Icc_eq_integral_Ioc]
    have hadd' : (∫ y in Icc 0 (t - τ), D y ∂volume) +
        ∫ y in Icc (t - τ) (t - s), D y ∂volume =
        ∫ y in Icc 0 (t - s), D y ∂volume := by
      calc
        _ = (∫ y in (0:ℝ)..(t - τ), D y ∂volume) +
            ∫ y in (t - τ)..(t - s), D y ∂volume := by rw [hIA, hIAB]
        _ = ∫ y in (0:ℝ)..(t - s), D y ∂volume := hadd
        _ = _ := hIB.symm
    rw [hAeq, hBeq]
    have hnegseg := congrArg Neg.neg hseg
    rw [integral_neg, ← hnegseg]
    linear_combination hadd'
  exact dualityReversedTimeCutoff_primitiveAbsolutelyContinuous hsr
    (fun y => -D (t - y)) (u (t - s)) (fun τ => u (t - τ)) hDrev hprimRev

private theorem dualityReversedTimeCutoff_reversedDerivative
    {s r T t : ℝ} (ht0 : 0 ≤ t - r) (htT : t - s ≤ T)
    (D : ℝ → ℝ) (u : ℝ → ℝ)
    (hderiv : ∀ᵐ y ∂(volume.restrict (Ioo 0 T)), HasDerivAt u (D y) y) :
    ∀ᵐ τ ∂(volume.restrict (Ioo s r)),
      HasDerivAt (fun y => u (t - y)) (-D (t - τ)) τ := by
  have hderivVol : ∀ᵐ y ∂volume, y ∈ Ioo 0 T → HasDerivAt u (D y) y := by
    rw [← ae_restrict_iff' measurableSet_Ioo]
    exact hderiv
  have hpull := (volume.measurePreserving_sub_left t).quasiMeasurePreserving.ae hderivVol
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hpull] with τ hτ hτrange
  have htτ : t - τ ∈ Ioo 0 T := by
    rcases mem_Ioo.mp hτrange with ⟨hsτ, hτr⟩
    rw [mem_Ioo]
    constructor <;> linarith
  exact (hτ htτ).comp_const_sub t τ

private theorem dualityReversedTimeCutoff_reversedScalarProductBalance
    {s r T t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrT : r ≤ T)
    (ht0 : 0 ≤ t - r) (htT : t - s ≤ T)
    (D DStar : ℝ → ℝ) (f fStar : ℝ) (u v : ℝ → ℝ)
    (hD : IntervalIntegrable D volume 0 T)
    (hDStar : IntervalIntegrable DStar volume 0 T)
    (hprim : ∀ τ, τ ∈ Icc 0 T →
      u τ = f + ∫ y in Icc 0 τ, D y ∂volume)
    (hprimStar : ∀ τ, τ ∈ Icc 0 T →
      v τ = fStar + ∫ y in Icc 0 τ, DStar y ∂volume)
    (hderiv : ∀ᵐ τ ∂(volume.restrict (Ioo s r)),
      HasDerivAt u (D τ) τ)
    (hderivStar : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt v (DStar τ) τ) :
    ∫ τ in Ioo s r, D τ * v (t - τ) - u τ * DStar (t - τ) ∂volume =
      u r * v (t - r) - u s * v (t - s) := by
  have hAC : AbsolutelyContinuousOnInterval u s r :=
    dualityReversedTimeCutoff_prefixPrimitiveAbsolutelyContinuous
      hs hsr hrT D f u hD hprim
  have hACStar : AbsolutelyContinuousOnInterval (fun τ => v (t - τ)) s r :=
    dualityReversedTimeCutoff_reversedPrimitiveAbsolutelyContinuous
      hsr ht0 htT DStar fStar v hDStar hprimStar
  have hderivStarRev := dualityReversedTimeCutoff_reversedDerivative
    ht0 htT DStar v hderivStar
  have hprod := dualityReversedTimeCutoff_acProductRule hsr
    u (fun τ => v (t - τ)) D (fun τ => -DStar (t - τ)) hAC hACStar
    hderiv hderivStarRev
  have hint : (fun τ => D τ * v (t - τ) - u τ * DStar (t - τ)) =ᵐ[volume.restrict (Ioo s r)]
      (fun τ => D τ * v (t - τ) + u τ * (-DStar (t - τ))) := by
    filter_upwards [] with τ
    ring
  rw [integral_congr_ae hint]
  exact hprod

private theorem dualityReversedTimeCutoff_endpointScalarProductBalance {d : ℕ}
    {s r T t : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hrT : r ≤ T)
    (ht0 : 0 ≤ t - r) (htT : t - s ≤ T)
    (u D v DStar : ℝ × Phase d → ℝ) (f fStar : Phase d → ℝ)
    (hu : ∀ x, IntervalIntegrable (fun y => D (y, x)) volume 0 T ∧
      ∀ τ, τ ∈ Icc 0 T →
        u (τ, x) = f x + ∫ y in Icc 0 τ, D (y, x) ∂volume)
    (hv : ∀ x, IntervalIntegrable (fun y => DStar (y, x)) volume 0 T ∧
      ∀ τ, τ ∈ Icc 0 T →
        v (τ, x) = fStar x + ∫ y in Icc 0 τ, DStar (y, x) ∂volume)
    (hderiv : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), ∀ x,
      HasDerivAt (fun y => u (y, x)) (D (τ, x)) τ)
    (hderivStar : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), ∀ x,
      HasDerivAt (fun y => v (y, x)) (DStar (τ, x)) τ) :
    ∀ x, ∫ τ in Ioo s r,
        D (τ, x) * v (t - τ, x) - u (τ, x) * DStar (t - τ, x) ∂volume =
      u (r, x) * v (t - r, x) - u (s, x) * v (t - s, x) := by
  have hsub : Ioo s r ⊆ Ioo 0 T := by
    rintro τ hτ
    rcases mem_Ioo.mp hτ with ⟨hsτ,hτr⟩
    rw [mem_Ioo]
    exact ⟨lt_trans hs hsτ, lt_of_lt_of_le hτr hrT⟩
  have hderivLocal := hderiv.filter_mono
    (MeasureTheory.ae_mono (Measure.restrict_mono_set volume hsub))
  intro x
  have hderivX : ∀ᵐ τ ∂(volume.restrict (Ioo s r)),
      HasDerivAt (fun y => u (y, x)) (D (τ, x)) τ := by
    filter_upwards [hderivLocal] with τ hτ
    exact hτ x
  have hderivStarX : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)),
      HasDerivAt (fun y => v (y, x)) (DStar (τ, x)) τ := by
    filter_upwards [hderivStar] with τ hτ
    exact hτ x
  exact dualityReversedTimeCutoff_reversedScalarProductBalance hs.le hsr hrT ht0 htT
    (fun τ => D (τ, x)) (fun τ => DStar (τ, x)) (f x) (fStar x)
    (fun τ => u (τ, x)) (fun τ => v (τ, x)) (hu x).1 (hv x).1
    (fun τ hτ => (hu x).2 τ hτ) (fun τ hτ => (hv x).2 τ hτ)
    hderivX hderivStarX

private theorem dualityReversedTimeCutoff_integratedScalarProductBalance {d : ℕ}
    {s r t : ℝ} (μ : Measure (Phase d)) [SFinite μ] (χ : Phase d → ℝ)
    (u D v DStar : ℝ × Phase d → ℝ)
    (hpoint : ∀ x, ∫ τ in Ioo s r,
        D (τ, x) * v (t - τ, x) - u (τ, x) * DStar (t - τ, x) ∂volume =
      u (r, x) * v (t - r, x) - u (s, x) * v (t - s, x))
    (hF : Integrable (Function.uncurry (fun τ x =>
      χ x * (D (τ, x) * v (t - τ, x) - u (τ, x) * DStar (t - τ, x))))
        ((volume.restrict (Ioo s r)).prod μ)) :
    ∫ τ in Ioo s r, ∫ x,
      χ x * (D (τ, x) * v (t - τ, x) - u (τ, x) * DStar (t - τ, x)) ∂μ ∂volume =
    ∫ x, χ x * (u (r, x) * v (t - r, x) - u (s, x) * v (t - s, x)) ∂μ := by
  let F : ℝ × Phase d → ℝ := fun z =>
    χ z.2 * (D (z.1, z.2) * v (t - z.1, z.2) - u (z.1, z.2) * DStar (t - z.1, z.2))
  have hF' : Integrable F ((volume.restrict (Ioo s r)).prod μ) := by
    simpa only [F, Function.uncurry_def] using hF
  calc
    ∫ τ in Ioo s r, ∫ x,
        χ x * (D (τ, x) * v (t - τ, x) - u (τ, x) * DStar (t - τ, x)) ∂μ ∂volume
      = ∫ x, ∫ τ in Ioo s r,
          χ x * (D (τ, x) * v (t - τ, x) - u (τ, x) * DStar (t - τ, x)) ∂volume ∂μ := by
            exact integral_integral_swap hF'
    _ = ∫ x, χ x * (u (r, x) * v ((t - r, x)) - u (s, x) * v ((t - s, x))) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [integral_const_mul, hpoint x]

private theorem dualityReversedTimeCutoff_integralFiveSub
    {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f g h i j : α → ℝ)
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ)
    (hi : Integrable i μ) (hj : Integrable j μ) :
    ∫ x, ((((f x - g x) - h x) - i x) - j x) ∂μ =
      (∫ x, f x ∂μ) - (∫ x, g x ∂μ) - (∫ x, h x ∂μ) -
        (∫ x, i x ∂μ) - (∫ x, j x ∂μ) := by
  have hfg : Integrable (fun x => f x - g x) μ := hf.sub hg
  have hfgh : Integrable (fun x => (f x - g x) - h x) μ := hfg.sub hh
  have hfghi : Integrable (fun x => ((f x - g x) - h x) - i x) μ := hfgh.sub hi
  calc
    _ = (∫ x, ((f x - g x) - h x) - i x ∂μ) - (∫ x, j x ∂μ) :=
      integral_sub hfghi hj
    _ = ((∫ x, (f x - g x) - h x ∂μ) - (∫ x, i x ∂μ)) -
        (∫ x, j x ∂μ) := by rw [integral_sub hfgh hi]
    _ = (((∫ x, f x ∂μ) - (∫ x, g x ∂μ)) - (∫ x, h x ∂μ)) -
        (∫ x, i x ∂μ) - (∫ x, j x ∂μ) := by
      rw [integral_sub hfg hh, integral_sub hf hg]

private theorem dualityReversedTimeCutoff_reflectedLpNorm {d : ℕ}
    (t : ℝ) (μ : Measure (ℝ × Phase d))
    (f : ℝ × Phase d → Pos d) (hf : MemLp f 2 μ)
    (hreflect : MeasurePreserving (fun z : ℝ × Phase d => (t-z.1,z.2)) μ μ) :
    eLpNorm (fun z => f (t-z.1,z.2)) 2 μ = eLpNorm f 2 μ := by
  have heq : (fun z : ℝ × Phase d => f (t-z.1,z.2)) = f ∘
      (fun z : ℝ × Phase d => (t-z.1,z.2)) := rfl
  rw [heq]
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hreflect

/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality); the endpoint times lie in
the open strip and remain ordered. -/
theorem dualityReversedTimeCutoff_intervalBounds
    {s t T : ℝ} (hs : 0 < s) (hst : 2 * s < t) (ht : t ≤ T) :
    s ∈ Ioo 0 T ∧ t - s ∈ Ioo 0 T ∧ s < t - s := by
  have hsT : s < T := by linarith
  have htsPos : 0 < t - s := by linarith
  have htsT : t - s < T := by linarith
  refine ⟨⟨hs, hsT⟩, ⟨htsPos, htsT⟩, ?_⟩
  linarith

set_option linter.style.haveILetI false in
set_option maxHeartbeats 400000 in
-- The complete mollified derivative, slice integration, and five-term limit composition
-- exceeds Lean's default heartbeat budget at the exact target types.
/-- The reversed time cutoff step in the proof of Lemma (ca:lem:duality); localized reversed-time
duality for the two finite-strip Cauchy solutions. -/
theorem dualityReversedTimeCutoff {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f fStar : Phase d → ℝ) (g gStar : ℝ × Phase d → ℝ)
    (κ : Phase d → ℝ) (u uStar : ℝ → Phase d → ℝ)
    (G GStar : ℝ × Phase d → Pos d)
    (hG : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G)
    (hGStar : GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo 0 T ×ˢ Set.univ) (Function.uncurry uStar) GStar)
    (hu : GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u)
    (huStar : GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (s t : ℝ) (hs : 0 < s) (hst : 2 * s < t) (ht : t ≤ T) :
    ∫ x, χ x * (u (t - s) x * uStar s x - u s x * uStar (t - s) x)
      ∂GKEK.gibbs U ε =
      ∫ τ in Ioo s (t - s),
        ∫ x, χ x * (g (τ, x) * uStar (t - τ) x - u τ x * gStar (t - τ, x))
          ∂GKEK.gibbs U ε ∂volume -
      ∫ τ in Ioo s (t - s),
        ∫ x, u τ x * uStar (t - τ) x *
          GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0, x)
          ∂GKEK.gibbs U ε ∂volume -
      γ * ε *
        ∫ τ in Ioo s (t - s),
          ∫ x, inner ℝ
            (uStar (t - τ) x • G (τ, x) - u τ x • GStar (t - τ, x))
            (GKEK.gradP (fun z => χ z.2) (0, x))
            ∂GKEK.gibbs U ε ∂volume := by
  classical
  letI dualityReversedTimeCutoffTargetFactTwoL2 :
      Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  rcases dualityReversedTimeCutoff_intervalBounds hs hst ht with
    ⟨hsStrip, hrStrip, hsr⟩
  let r : ℝ := t - s
  have hr_def : r = t - s := rfl
  have htr : t - r = s := by dsimp [r]; ring
  have hrT : r < T := by simpa [r] using hrStrip.2
  have hsT : s < T := hsStrip.2
  let K : Set (Phase d) := tsupport χ
  have hK : IsCompact K := hχ.2.isCompact
  let ν : Measure ℝ := volume.restrict (Ioo s r)
  let μv : Measure (ℝ × Phase d) := ν.prod (volume.restrict K)
  let μg : Measure (ℝ × Phase d) := ν.prod ((GKEK.gibbs U ε).restrict K)
  letI instCauchyDualityReversedTimeCutoffTimeFinite : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyDualityReversedTimeCutoffPhaseFinite :
      IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  letI instCauchyDualityReversedTimeCutoffGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  let δseq : ℕ → {a : ℝ // 0 < a} := fun n => ⟨1 / (n + 1 : ℝ), by positivity⟩
  have hδ : Tendsto (fun n => (δseq n).1) atTop (𝓝 0) := by
    simpa [δseq] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨φ, hφ⟩ := dualityReversedTimeCutoff_existsPhaseMollifier d
  let rF : ℝ × Phase d → ℝ := fun z => g z - κ z.2 * u z.1 z.2
  let rStar : ℝ × Phase d → ℝ := fun z => gStar z - κ z.2 * uStar z.1 z.2
  obtain ⟨G₀, huGraphMem, hG₀mem, hG₀weak⟩ := hu.graph
  obtain ⟨G₀Star, huStarGraphMem, hG₀StarMem, hG₀StarWeak⟩ := huStar.graph
  rcases hu.data.2 with ⟨_, hgBound, hκBound, _⟩
  have hκMem : MemLp κ (⊤ : ℝ≥0∞) volume := by
    simpa [GKEK.EssentiallyBoundedOn] using hκBound
  have hrF : MemLp rF 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa [rF, Function.uncurry] using
      dualityCutoffAbsorbedSourceLp U ε T hε hLip hConf (Function.uncurry u) g κ
        huGraphMem hgBound hκMem
  have hrStar : MemLp rStar 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    simpa [rStar, Function.uncurry] using
      dualityCutoffAbsorbedSourceLp U ε T hε hLip hConf (Function.uncurry uStar)
        gStar κ huStarGraphMem huStar.data.2.2.1 hκMem
  let endF (n : ℕ) := dualityReversedTimeCutoff_mollifiedEndpoints hd U γ ε T hγ hε hT
    hLip hU0 hConf .forward f g κ u hu φ hφ (δseq n) K hK
  let endStar (n : ℕ) := dualityReversedTimeCutoff_mollifiedEndpoints hd U γ ε T hγ hε hT
    hLip hU0 hConf .adjoint fStar gStar κ uStar huStar φ hφ (δseq n) K hK
  let a (n : ℕ) : ℝ × Phase d → ℝ := (endF n).choose
  let D (n : ℕ) : ℝ × Phase d → ℝ := ((endF n).choose_spec).choose
  let aStar (n : ℕ) : ℝ × Phase d → ℝ := (endStar n).choose
  let DStar (n : ℕ) : ℝ × Phase d → ℝ := ((endStar n).choose_spec).choose
  have hFspec (n : ℕ) := ((endF n).choose_spec).choose_spec
  have hStarspec (n : ℕ) := ((endStar n).choose_spec).choose_spec
  have haSmooth (n : ℕ) : ∀ τ, ContDiff ℝ ∞ (fun x => a n (τ, x)) := by
    rcases hFspec n with ⟨_, hsmooth, _, _, _, _, _, _, _, _, _⟩
    exact hsmooth
  have haAll (n : ℕ) : ∀ τ, τ ∈ Icc 0 T → ∀ x,
      a n (τ, x) = phaseMollify φ (δseq n) (u τ) x := by
    rcases hFspec n with ⟨_, _, _, _, _, _, _, hall, _, _, _⟩
    exact hall
  have haStarSmooth (n : ℕ) : ∀ τ, ContDiff ℝ ∞ (fun x => aStar n (τ, x)) := by
    rcases hStarspec n with ⟨_, hsmooth, _, _, _, _, _, _, _, _, _⟩
    exact hsmooth
  have haStarAll (n : ℕ) : ∀ τ, τ ∈ Icc 0 T → ∀ x,
      aStar n (τ, x) = phaseMollify φ (δseq n) (uStar τ) x := by
    rcases hStarspec n with ⟨_, _, _, _, _, _, _, hall, _, _, _⟩
    exact hall
  let A (n : ℕ) : ℝ × Phase d → Pos d := gradP (a n)
  let b (n : ℕ) (z : ℝ × Phase d) : ℝ := aStar n (t - z.1, z.2)
  let B (n : ℕ) : ℝ × Phase d → Pos d := gradP (b n)
  let e (n : ℕ) (z : ℝ × Phase d) : ℝ :=
    spacetimePhaseMollify φ (δseq n) rF z.1 z.2 -
      commutator (Function.uncurry u) .forward γ φ (δseq n) z.1 z.2
  let eStar (n : ℕ) (z : ℝ × Phase d) : ℝ :=
    spacetimePhaseMollify φ (δseq n) rStar (t - z.1) z.2 -
      commutator (Function.uncurry uStar) .adjoint γ φ (δseq n) (t - z.1) z.2
  let F (n : ℕ) (z : ℝ × Phase d) : Pos d :=
    forceCommutator U φ (δseq n) (Function.uncurry u) z.1 z.2
  let FStar (n : ℕ) (z : ℝ × Phase d) : Pos d :=
    forceCommutator U φ (δseq n) (Function.uncurry uStar) (t - z.1) z.2
  let a₀ (z : ℝ × Phase d) : ℝ := u z.1 z.2
  let b₀ (z : ℝ × Phase d) : ℝ := uStar (t - z.1) z.2
  let A₀ (z : ℝ × Phase d) : Pos d := G z
  let B₀ (z : ℝ × Phase d) : Pos d := GStar (t - z.1, z.2)
  let e₀ (z : ℝ × Phase d) : ℝ := rF z
  let eStar₀ (z : ℝ × Phase d) : ℝ := rStar (t - z.1, z.2)
  have hIwindow : Ioo s r ⊆ Ioo (0 : ℝ) T := by
    intro τ hτ
    exact ⟨lt_trans hs hτ.1, lt_trans hτ.2 hrT⟩
  have htimeMeasure : ν ≤ volume.restrict (Ioo (0 : ℝ) T) :=
    Measure.restrict_mono_set (μ := volume) hIwindow
  have hμvFull : μv ≤ (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) := by
    exact Measure.prod_mono htimeMeasure le_rfl
  have hGibbsLe := dualityReversedTimeCutoff_gibbsLeVolume U ε hε hU0
  have hμgV : μg ≤ μv := by
    dsimp [μg, μv]
    exact Measure.prod_mono le_rfl (Measure.restrict_mono Set.Subset.rfl hGibbsLe)
  have hstate := dualityCutoffMollifiedStateLp U ε T hε hLip u G hu.graph hG K hK
    φ hφ δseq hδ a (by
      intro n τ hτ x
      exact haAll n τ ⟨(le_of_lt hτ.1), hτ.2.le⟩ x)
  have hstateStar := dualityCutoffMollifiedStateLp U ε T hε hLip uStar GStar
    huStar.graph hGStar K hK φ hφ δseq hδ aStar (by
      intro n τ hτ x
      exact haStarAll n τ ⟨(le_of_lt hτ.1), hτ.2.le⟩ x)
  rcases hstate with ⟨⟨hAmemFull, huMemFull, hAconvFull⟩,
    ⟨hAgradMemFull, hGmemFull, hAgradConvFull⟩⟩
  rcases hstateStar with ⟨⟨hStarMemFull, huStarMemFull, hStarConvFull⟩,
    ⟨hStarGradMemFull, hGStarMemFull, hStarGradConvFull⟩⟩
  have hμgStrip : μg ≤ (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε) := by
    dsimp [μg, ν]
    exact Measure.prod_mono htimeMeasure Measure.restrict_le_self
  have hμgVolFull : μg ≤ (volume.restrict (Ioo 0 T)).prod (volume.restrict K) :=
    le_trans hμgV hμvFull
  have monoConv {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
      [NormedAddCommGroup β] [MeasurableSpace β] {μ₁ μ₂ : Measure α}
      (hμ : μ₁ ≤ μ₂) (v : ℕ → α → β) (w : α → β)
      (hconv : Tendsto (fun n => eLpNorm (v n - w) 2 μ₂) atTop (𝓝 0)) :
      Tendsto (fun n => eLpNorm (v n - w) 2 μ₁) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro η hη
    filter_upwards [ENNReal.tendsto_nhds_zero.mp hconv η hη] with n hn
    exact (eLpNorm_mono_measure _ hμ).trans hn
  have hAmemG (n : ℕ) : MemLp (a n) 2 μg :=
    (hAmemFull n).mono_measure (le_trans hμgV hμvFull)
  have huMemG : MemLp a₀ 2 μg := by
    dsimp [a₀]
    exact huMemFull.mono_measure (le_trans hμgV hμvFull)
  have hAconvG : Tendsto (fun n => eLpNorm (a n - a₀) 2 μg) atTop (𝓝 0) := by
    apply monoConv (α := ℝ × Phase d) (β := ℝ) hμgVolFull a
      (fun z => u z.1 z.2)
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hAconvFull
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  have hAgradMemG (n : ℕ) : MemLp (A n) 2 μg :=
    (hAgradMemFull n).mono_measure hμgVolFull
  have hGmemG : MemLp A₀ 2 μg := by
    simpa [A₀] using hGmemFull.mono_measure hμgVolFull
  have hAgradConvG : Tendsto (fun n => eLpNorm (A n - A₀) 2 μg) atTop (𝓝 0) := by
    apply monoConv hμgVolFull A G
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hAgradConvFull
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  have htimeReflect : MeasurePreserving (fun τ : ℝ => t - τ) ν ν := by
    simpa [ν, r] using dualityCutoffTimeReflection s t
  have hreflect : MeasurePreserving (fun z : ℝ × Phase d => (t - z.1, z.2)) μv μv := by
    simpa only [μv, ν, Prod.map_def, id_def] using
      (MeasurePreserving.prod htimeReflect
        (MeasurePreserving.id (volume.restrict K)))
  have hreflectG : MeasurePreserving
      (fun z : ℝ × Phase d => (t - z.1, z.2)) μg μg := by
    simpa only [μg, ν, Prod.map_def, id_def] using
      (MeasurePreserving.prod htimeReflect
        (MeasurePreserving.id ((GKEK.gibbs U ε).restrict K)))
  have hStarMemV (n : ℕ) : MemLp (aStar n) 2 μv :=
    (hStarMemFull n).mono_measure hμvFull
  have huStarMemV : MemLp (Function.uncurry uStar) 2 μv := by
    simpa [Function.uncurry] using huStarMemFull.mono_measure hμvFull
  have hStarGradMemV (n : ℕ) : MemLp (gradP (aStar n)) 2 μv :=
    (hStarGradMemFull n).mono_measure hμvFull
  have hGStarMemV : MemLp GStar 2 μv :=
    hGStarMemFull.mono_measure hμvFull
  have hStarConvV : Tendsto
      (fun n => eLpNorm (aStar n - Function.uncurry uStar) 2 μv) atTop (𝓝 0) := by
    apply monoConv hμvFull aStar (Function.uncurry uStar)
    exact hStarConvFull
  have hStarGradConvV : Tendsto
      (fun n => eLpNorm (gradP (aStar n) - GStar) 2 μv) atTop (𝓝 0) := by
    apply monoConv hμvFull (gradP ∘ aStar) GStar
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hStarGradConvFull
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  have hStarMemG (n : ℕ) : MemLp (b n) 2 μg := by
    have hc := (hStarMemV n).comp_measurePreserving hreflect
    simpa only [Function.comp_def, b] using hc.mono_measure hμgV
  have hb₀MemG : MemLp b₀ 2 μg := by
    have hc := huStarMemV.comp_measurePreserving hreflect
    simpa only [Function.comp_def, b₀, Function.uncurry] using hc.mono_measure hμgV
  have hbConvV : Tendsto (fun n => eLpNorm (b n - b₀) 2 μv) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hStarConvV
    have hsm := (hStarMemV n).aestronglyMeasurable.sub huStarMemV.aestronglyMeasurable
    have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      (g := fun z => aStar n z - uStar z.1 z.2) hsm hreflect
    calc
      eLpNorm (aStar n - Function.uncurry uStar) 2 μv =
          eLpNorm (fun z => aStar n z - uStar z.1 z.2) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z; rfl
      _ = eLpNorm (fun z => aStar n (t-z.1,z.2)-uStar (t-z.1) z.2) 2 μv := hnorm.symm
      _ = eLpNorm (b n - b₀) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z; rfl
  have hbConvG : Tendsto (fun n => eLpNorm (b n - b₀) 2 μg) atTop (𝓝 0) :=
    monoConv hμgV b b₀ hbConvV
  have hBmemV (n : ℕ) : MemLp (B n) 2 μv := by
    have hc := (hStarGradMemV n).comp_measurePreserving hreflect
    change MemLp (gradP (b n)) 2 μv
    exact hc
  have hB₀memV : MemLp B₀ 2 μv := by
    have hc := hGStarMemV.comp_measurePreserving hreflect
    simpa only [Function.comp_def, B₀] using hc
  have hBconvV : Tendsto (fun n => eLpNorm (B n - B₀) 2 μv) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hStarGradConvV
    have hsm := (hStarGradMemV n).aestronglyMeasurable.sub hGStarMemV.aestronglyMeasurable
    have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      (g := fun z => gradP (aStar n) z-GStar z) hsm hreflect
    calc
      eLpNorm (gradP (aStar n)-GStar) 2 μv =
          eLpNorm (fun z => gradP (aStar n) z-GStar z) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z; rfl
      _ = eLpNorm (fun z => gradP (aStar n) (t-z.1,z.2)-GStar (t-z.1,z.2))
          2 μv := hnorm.symm
      _ = eLpNorm (B n-B₀) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z
            change gradP (aStar n) (t-z.1,z.2)-GStar (t-z.1,z.2) =
              gradP (b n) z-GStar (t-z.1,z.2)
            rfl
  have hBmemG (n : ℕ) : MemLp (B n) 2 μg := (hBmemV n).mono_measure hμgV
  have hB₀MemG : MemLp B₀ 2 μg := hB₀memV.mono_measure hμgV
  have hBconvG : Tendsto (fun n => eLpNorm (B n - B₀) 2 μg) atTop (𝓝 0) :=
    monoConv hμgV B B₀ hBconvV
  have hErrF := dualityCutoffMollifiedErrorsLp hd U γ ε T hγ hε hLip .forward
    (Function.uncurry u) rF hG.2.2.1 hrF K hK s r hs hrT φ hφ δseq hδ
  have hErrStar := dualityCutoffMollifiedErrorsLp hd U γ ε T hγ hε hLip .adjoint
    (Function.uncurry uStar) rStar hGStar.2.2.1 hrStar K hK s r hs hrT φ hφ δseq hδ
  rcases hErrF with ⟨⟨hEmemV, hrFV, hEconvV⟩, ⟨hFmemV, hFconvV⟩⟩
  rcases hErrStar with ⟨⟨hEStarMemV, hrStarV, hEStarConvV⟩,
    ⟨hFStarMemV, hFStarConvV⟩⟩
  have sliceMemLp {v : ℝ × Phase d → ℝ} (hv : MemLp v 2 μv) :
      ∀ᵐ τ ∂ν, MemLp (fun x => v (τ,x)) 2 (volume.restrict K) := by
    have hInt : Integrable v μv :=
      memLp_one_iff_integrable.mp (hv.mono_exponent (by norm_num))
    have hPow : Integrable (fun z => ‖v z‖ ^ 2) μv :=
      hv.integrable_norm_pow (by norm_num)
    have hIntSlice := (integrable_prod_iff hInt.aestronglyMeasurable).mp hInt |>.1
    have hPowSlice := (integrable_prod_iff hPow.aestronglyMeasurable).mp hPow |>.1
    filter_upwards [hIntSlice, hPowSlice] with τ hτInt hτPow
    exact (integrable_norm_rpow_iff hτInt.aestronglyMeasurable
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).1
      (by simpa using hτPow)
  have hESlice (n : ℕ) : ∀ᵐ τ ∂ν,
      MemLp (fun x => e n (τ,x)) 2 (volume.restrict K) := sliceMemLp (hEmemV n)
  have hDmemFull (n : ℕ) : MemLp (D n) 2 (volume.restrict (Ioo 0 T ×ˢ K)) := by
    rcases hFspec n with ⟨_, _, _, hmem, _, _, _, _, _, _, _⟩
    exact hmem
  have hDStarMemFull (n : ℕ) : MemLp (DStar n) 2
      (volume.restrict (Ioo 0 T ×ˢ K)) := by
    rcases hStarspec n with ⟨_, _, _, hmem, _, _, _, _, _, _, _⟩
    exact hmem
  have hvolProduct : volume.restrict (Ioo 0 T ×ˢ K) =
      (volume.restrict (Ioo 0 T)).prod (volume.restrict K) := by
    rw [Measure.volume_eq_prod ℝ (Phase d), Measure.prod_restrict]
  have hDmemV (n : ℕ) : MemLp (D n) 2 μv := by
    have hp : MemLp (D n) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
      rw [← hvolProduct]
      exact hDmemFull n
    exact hp.mono_measure hμvFull
  have hDStarMemV (n : ℕ) : MemLp (DStar n) 2 μv := by
    have hp : MemLp (DStar n) 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K)) := by
      rw [← hvolProduct]
      exact hDStarMemFull n
    exact hp.mono_measure hμvFull
  have hDmemG (n : ℕ) : MemLp (D n) 2 μg := (hDmemV n).mono_measure hμgV
  have hDStarMemG (n : ℕ) : MemLp (fun z => DStar n (t-z.1,z.2)) 2 μg := by
    have hc := (hDStarMemV n).comp_measurePreserving hreflect
    simpa only [Function.comp_def] using hc.mono_measure hμgV
  have hDform (n : ℕ) : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), ∀ x,
      D n (τ,x) = (∫ y, u τ y * phaseLebesgueAdjointFor .forward U γ ε
        (fun y₀ => phaseMollifier φ (δseq n) (x-y₀)) y ∂volume) +
          phaseMollify φ (δseq n) (fun y => g (τ,y)-κ y*u τ y) x := by
    rcases hFspec n with ⟨_, _, _, _, _, hformula, _, _, _, _, _⟩
    exact hformula
  have hDStarform (n : ℕ) : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), ∀ x,
      DStar n (τ,x) = (∫ y, uStar τ y * phaseLebesgueAdjointFor .adjoint U γ ε
        (fun y₀ => phaseMollifier φ (δseq n) (x-y₀)) y ∂volume) +
          phaseMollify φ (δseq n) (fun y => gStar (τ,y)-κ y*uStar τ y) x := by
    rcases hStarspec n with ⟨_, _, _, _, _, hformula, _, _, _, _, _⟩
    exact hformula
  let mollSourceF (n : ℕ) (z : ℝ × Phase d) : ℝ :=
    phaseMollify φ (δseq n) (fun y => g (z.1,y)-κ y*u z.1 y) z.2
  let mollSourceStar (n : ℕ) (z : ℝ × Phase d) : ℝ :=
    phaseMollify φ (δseq n) (fun y => gStar (z.1,y)-κ y*uStar z.1 y) z.2
  have hDEq (n : ℕ) := dualityCutoffMollifiedDerivativeEquation U γ ε T hγ hε hLip
    .forward u (mollSourceF n) hG.2.2.1 φ hφ (δseq n) (a n) (D n)
    (by intro τ hτ x; exact haAll n τ ⟨le_of_lt hτ.1, hτ.2.le⟩ x)
    (by simpa [mollSourceF] using hDform n)
  have hDStarEq (n : ℕ) := dualityCutoffMollifiedDerivativeEquation U γ ε T hγ hε hLip
    .adjoint uStar (mollSourceStar n) hGStar.2.2.1 φ hφ (δseq n) (aStar n) (DStar n)
    (by intro τ hτ x; exact haStarAll n τ ⟨le_of_lt hτ.1, hτ.2.le⟩ x)
    (by simpa [mollSourceStar] using hDStarform n)
  have hFderiv (n : ℕ) : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), ∀ x,
      HasDerivAt (fun ρ => a n (ρ,x)) (D n (τ,x)) τ := by
    rcases hFspec n with ⟨_, _, _, _, hderiv, _, _, _, _, _, _⟩
    exact hderiv
  have hStarDeriv (n : ℕ) : ∀ᵐ τ ∂(volume.restrict (Ioo 0 T)), ∀ x,
      HasDerivAt (fun ρ => aStar n (ρ,x)) (DStar n (τ,x)) τ := by
    rcases hStarspec n with ⟨_, _, _, _, hderiv, _, _, _, _, _, _⟩
    exact hderiv
  have hFprimitive (n : ℕ) : ∀ x,
      IntervalIntegrable (fun ρ => D n (ρ,x)) volume 0 T ∧
        ∀ τ ∈ Icc 0 T, a n (τ,x) = phaseMollify φ (δseq n) f x +
          ∫ ρ in Icc 0 τ, D n (ρ,x) ∂volume := by
    rcases hFspec n with ⟨_, _, _, _, _, _, _, _, _, hprim, _⟩
    intro x
    exact ⟨hprim x |>.2.1, hprim x |>.2.2⟩
  have hStarPrimitive (n : ℕ) : ∀ x,
      IntervalIntegrable (fun ρ => DStar n (ρ,x)) volume 0 T ∧
        ∀ τ ∈ Icc 0 T, aStar n (τ,x) = phaseMollify φ (δseq n) fStar x +
          ∫ ρ in Icc 0 τ, DStar n (ρ,x) ∂volume := by
    rcases hStarspec n with ⟨_, _, _, _, _, _, _, _, _, hprim, _⟩
    intro x
    exact ⟨hprim x |>.2.1, hprim x |>.2.2⟩
  have hDEqWindow (n : ℕ) : ∀ᵐ τ ∂ν,
      LocallyMemLpOn volume univ (u τ) ∧ ∀ x,
        D n (τ,x) = generator U γ ε (fun z => a n (τ,z.2)) (0,x) +
          e n (τ,x) + momentumDivergence (fun z => F n (τ,z.2)) (0,x) := by
    have h := (hDEq n).filter_mono (MeasureTheory.ae_mono htimeMeasure)
    filter_upwards [h] with τ hτ
    refine ⟨hτ.1, ?_⟩
    intro x
    simpa [e, mollSourceF, Function.uncurry, spacetimePhaseMollify] using hτ.2 x
  have hDStarEqReflect (n : ℕ) : ∀ᵐ τ ∂ν,
      LocallyMemLpOn volume univ (uStar (t-τ)) ∧ ∀ x,
        DStar n (t-τ,x) = adjOp U γ ε (fun z => aStar n (t-τ,z.2)) (0,x) +
          eStar n (τ,x) - momentumDivergence (fun z => FStar n (τ,z.2)) (0,x) := by
    have h := (hDStarEq n).filter_mono (MeasureTheory.ae_mono htimeMeasure)
    have hcomp := htimeReflect.quasiMeasurePreserving.ae h
    filter_upwards [hcomp] with τ hτ
    refine ⟨hτ.1, ?_⟩
    intro x
    have h' := hτ.2 x
    convert h' using 1
    · simp [eStar, FStar, mollSourceStar, spacetimePhaseMollify]
      ring
  have hSlicePair (n : ℕ) : ∀ᵐ τ ∂ν,
      (∫ x, χ x * (D n (τ,x) * aStar n (t-τ,x) -
          a n (τ,x) * DStar n (t-τ,x)) ∂GKEK.gibbs U ε) =
        (∫ x, χ x * (e n (τ,x) * aStar n (t-τ,x) -
          a n (τ,x) * eStar n (τ,x)) ∂GKEK.gibbs U ε) -
        (∫ x, a n (τ,x) * aStar n (t-τ,x) *
          GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0,x)
          ∂GKEK.gibbs U ε) -
        γ * ε * (∫ x, inner ℝ
          (aStar n (t-τ,x) • gradP (a n) (τ,x) -
            a n (τ,x) • gradP (aStar n) (t-τ,x))
          (GKEK.gradP (fun z => χ z.2) (0,x)) ∂GKEK.gibbs U ε) -
        (∫ x in K, inner ℝ (F n (τ,x))
          ((χ x * GKEK.gibbsDensity U ε x) • gradP (aStar n) (t-τ,x) +
            aStar n (t-τ,x) • (GKEK.gibbsDensity U ε x •
              GKEK.gradP (fun z => χ z.2) (0,x) -
              (ε⁻¹ * χ x * GKEK.gibbsDensity U ε x) • x.p)) ∂volume) -
        (∫ x in K, inner ℝ (FStar n (τ,x))
          ((χ x * GKEK.gibbsDensity U ε x) • gradP (a n) (τ,x) +
            a n (τ,x) • (GKEK.gibbsDensity U ε x •
              GKEK.gradP (fun z => χ z.2) (0,x) -
              (ε⁻¹ * χ x * GKEK.gibbsDensity U ε x) • x.p)) ∂volume) := by
    have hStarErrSlice : ∀ᵐ τ ∂ν,
        MemLp (fun x => eStar n (τ,x)) 2 (volume.restrict K) := by
      apply sliceMemLp
      have hc := (hEStarMemV n).comp_measurePreserving hreflect
      simpa only [Function.comp_def, eStar] using hc
    filter_upwards [hDEqWindow n, hDStarEqReflect n, hESlice n, hStarErrSlice]
      with τ hFτ hStarτ hEτ hEStarτ
    exact dualityCutoffMollifiedSlicePairing U γ ε hγ hε hLip φ hφ (δseq n)
      χ (fun x => a n (τ,x)) (fun x => aStar n (t-τ,x)) (u τ)
      (uStar (t-τ)) (fun x => D n (τ,x)) (fun x => DStar n (t-τ,x))
      (fun x => e n (τ,x)) (fun x => eStar n (τ,x)) hχ
      (haSmooth n τ) (haStarSmooth n (t-τ)) hFτ.1 hStarτ.1 hEτ hEStarτ
      (hFτ.2) (hStarτ.2)
  have hPointBalance (n : ℕ) (x : Phase d) :
      ∫ τ in Ioo s r, D n (τ,x) * aStar n (t-τ,x) -
        a n (τ,x) * DStar n (t-τ,x) ∂volume =
      a n (r,x) * aStar n (t-r,x) - a n (s,x) * aStar n (t-s,x) :=
    by
      simpa [r, htr] using
        (dualityReversedTimeCutoff_endpointScalarProductBalance
          (s := s) (r := r) (T := T) (t := t) hs hsr.le hrT.le
          (by simpa [htr] using hs.le) hrStrip.2.le
          (a n) (D n) (aStar n) (DStar n)
          (phaseMollify φ (δseq n) f) (phaseMollify φ (δseq n) fStar)
          (hFprimitive n) (hStarPrimitive n) (hFderiv n) (hStarDeriv n)) x
  have heMemG (n : ℕ) : MemLp (e n) 2 μg := by
    simpa [e] using (hEmemV n).mono_measure hμgV
  have he₀MemG : MemLp e₀ 2 μg := by
    have h := hrF.mono_measure hμgStrip
    simpa [e₀, rF, μg, ν] using h
  have heConvG : Tendsto (fun n => eLpNorm (e n - e₀) 2 μg) atTop (𝓝 0) := by
    apply monoConv hμgV e e₀
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hEconvV
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  have heStarMemVRef (n : ℕ) : MemLp (eStar n) 2 μv := by
    have hc := (hEStarMemV n).comp_measurePreserving hreflect
    simpa only [Function.comp_def, eStar] using hc
  have hEStarSlice (n : ℕ) : ∀ᵐ τ ∂ν,
      MemLp (fun x => eStar n (τ,x)) 2 (volume.restrict K) :=
    sliceMemLp (heStarMemVRef n)
  have heStarMemG (n : ℕ) : MemLp (eStar n) 2 μg :=
    (heStarMemVRef n).mono_measure hμgV
  have heStar₀MemG : MemLp eStar₀ 2 μg := by
    have hc := hrStar.mono_measure hμgStrip
    have h := hc.comp_measurePreserving hreflectG
    simpa only [Function.comp_def, eStar₀, rStar] using h
  have heStarConvG : Tendsto (fun n => eLpNorm (eStar n - eStar₀) 2 μg) atTop (𝓝 0) := by
    apply monoConv hμgV eStar eStar₀
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hEStarConvV
    have hsm := ((hEStarMemV n).sub hrStarV).aestronglyMeasurable
    have hnorm := eLpNorm_comp_measurePreserving
      (p := (2 : ℝ≥0∞))
      (g := fun z => (spacetimePhaseMollify φ (δseq n) rStar z.1 z.2 -
        commutator (Function.uncurry uStar) .adjoint γ φ (δseq n) z.1 z.2) - rStar z)
      hsm hreflect
    calc
      eLpNorm (fun z =>
          (spacetimePhaseMollify φ (δseq n) rStar z.1 z.2 -
            commutator (Function.uncurry uStar) .adjoint γ φ (δseq n) z.1 z.2) - rStar z)
          2 μv =
        eLpNorm ((fun z => spacetimePhaseMollify φ (δseq n) rStar z.1 z.2 -
            commutator (Function.uncurry uStar) .adjoint γ φ (δseq n) z.1 z.2) -
          rStar) 2 μv := by
            apply eLpNorm_congr_ae
            filter_upwards [] with z
            rfl
      _ = eLpNorm (fun z =>
          (spacetimePhaseMollify φ (δseq n) rStar (t-z.1) z.2 -
            commutator (Function.uncurry uStar) .adjoint γ φ (δseq n) (t-z.1) z.2) -
          rStar (t-z.1,z.2)) 2 μv := hnorm.symm
      _ = eLpNorm ((fun z =>
          spacetimePhaseMollify φ (δseq n) rStar (t-z.1) z.2 -
            commutator (Function.uncurry uStar) .adjoint γ φ (δseq n) (t-z.1) z.2) -
          (fun z => rStar (t-z.1,z.2))) 2 μv := by
            apply eLpNorm_congr_ae
            filter_upwards [] with z
            rfl
  have hAmemV (n : ℕ) : MemLp (a n) 2 μv := (hAmemFull n).mono_measure hμvFull
  have huMemV : MemLp a₀ 2 μv := by
    change MemLp (Function.uncurry u) 2 μv
    exact huMemFull.mono_measure hμvFull
  have hAgradMemV (n : ℕ) : MemLp (A n) 2 μv :=
    (hAgradMemFull n).mono_measure hμvFull
  have hGmemV : MemLp A₀ 2 μv := by simpa [A₀] using hGmemFull.mono_measure hμvFull
  have hAconvV : Tendsto (fun n => eLpNorm (a n - a₀) 2 μv) atTop (𝓝 0) := by
    apply monoConv hμvFull a (fun z => u z.1 z.2)
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hAconvFull
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  have hAgradConvV : Tendsto (fun n => eLpNorm (A n - A₀) 2 μv) atTop (𝓝 0) := by
    apply monoConv hμvFull A G
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hAgradConvFull
    apply eLpNorm_congr_ae
    filter_upwards [] with z
    rfl
  have hbMemV (n : ℕ) : MemLp (b n) 2 μv := by
    have hc := (hStarMemV n).comp_measurePreserving hreflect
    simpa only [Function.comp_def, b] using hc
  have hb₀MemV : MemLp b₀ 2 μv := by
    have hc := huStarMemV.comp_measurePreserving hreflect
    simpa only [Function.comp_def, b₀, Function.uncurry] using hc
  have hBmemV (n : ℕ) : MemLp (B n) 2 μv := by
    have hc := (hStarGradMemV n).comp_measurePreserving hreflect
    change MemLp (gradP (b n)) 2 μv
    exact hc
  have hB₀memV : MemLp B₀ 2 μv := by
    have hc := hGStarMemV.comp_measurePreserving hreflect
    simpa only [Function.comp_def, B₀] using hc
  have hbConvV : Tendsto (fun n => eLpNorm (b n - b₀) 2 μv) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hStarConvV
    have hsm := (hStarMemV n).aestronglyMeasurable.sub huStarMemV.aestronglyMeasurable
    have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      (g := fun z => aStar n z - uStar z.1 z.2) hsm hreflect
    calc
      eLpNorm (aStar n - Function.uncurry uStar) 2 μv =
          eLpNorm (fun z => aStar n z - uStar z.1 z.2) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z; rfl
      _ = eLpNorm (fun z => aStar n (t-z.1,z.2)-uStar (t-z.1) z.2) 2 μv := hnorm.symm
      _ = eLpNorm (b n - b₀) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z; rfl
  have hBconvV : Tendsto (fun n => eLpNorm (B n - B₀) 2 μv) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hStarGradConvV
    have hsm := (hStarGradMemV n).aestronglyMeasurable.sub hGStarMemV.aestronglyMeasurable
    have hnorm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      (g := fun z => gradP (aStar n) z-GStar z) hsm hreflect
    calc
      eLpNorm (gradP (aStar n)-GStar) 2 μv =
          eLpNorm (fun z => gradP (aStar n) z-GStar z) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z; rfl
      _ = eLpNorm (fun z => gradP (aStar n) (t-z.1,z.2)-GStar (t-z.1,z.2)) 2 μv := hnorm.symm
      _ = eLpNorm (B n-B₀) 2 μv := by
            apply eLpNorm_congr_ae; filter_upwards [] with z
            change gradP (aStar n) (t-z.1,z.2)-GStar (t-z.1,z.2) =
              gradP (b n) z-GStar (t-z.1,z.2)
            rfl
  have seqBound {β : Type} [MeasurableSpace β] [NormedAddCommGroup β]
      {vₘ : ℕ → ℝ × Phase d → β} {v₀ : ℝ × Phase d → β}
      (hmem : ∀ n, MemLp (vₘ n) 2 μv) (hlim : MemLp v₀ 2 μv)
      (hconv : Tendsto (fun n => eLpNorm (vₘ n-v₀) 2 μv) atTop (𝓝 0)) :
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ᶠ n in atTop, eLpNorm (vₘ n) 2 μv ≤ C := by
    have hsmall : ∀ᶠ n in atTop, eLpNorm (vₘ n-v₀) 2 μv < 1 :=
      hconv.eventually (Iio_mem_nhds (by norm_num))
    refine ⟨1 + eLpNorm v₀ 2 μv, ENNReal.add_lt_top.mpr ⟨by norm_num, hlim.eLpNorm_lt_top⟩, ?_⟩
    filter_upwards [hsmall] with n hn
    have heq : vₘ n = (vₘ n-v₀)+v₀ := by
      funext z
      exact (sub_add_cancel (vₘ n z) (v₀ z)).symm
    calc
      eLpNorm (vₘ n) 2 μv = eLpNorm ((vₘ n-v₀)+v₀) 2 μv := by rw [← heq]
      _ ≤ eLpNorm (vₘ n-v₀) 2 μv + eLpNorm v₀ 2 μv :=
        eLpNorm_add_le (p := (2 : ℝ≥0∞)) (by norm_num)
      _ ≤ 1 + eLpNorm v₀ 2 μv := add_le_add hn.le le_rfl
  have hBBound := seqBound hBmemV hB₀memV hBconvV
  have hbBound := seqBound hbMemV hb₀MemV hbConvV
  have hABound := seqBound hAgradMemV hGmemV hAgradConvV
  have haBound := seqBound hAmemV huMemV hAconvV
  have hFStarMemVRef (n : ℕ) : MemLp (FStar n) 2 μv := by
    have hc := (hFStarMemV n).comp_measurePreserving hreflect
    simpa only [Function.comp_def, FStar] using hc
  have hFStarConvVRef : Tendsto (fun n => eLpNorm (FStar n) 2 μv) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hFStarConvV
    simpa [FStar] using (dualityReversedTimeCutoff_reflectedLpNorm t μv
      (fun z => forceCommutator U φ (δseq n) (Function.uncurry uStar) z.1 z.2)
      (hFStarMemV n) hreflect).symm
  have hForceF := dualityCutoffForceLimit U ε hε hLip χ hχ ν F B b hFmemV hFconvV
    ⟨hBmemV, hBBound⟩ ⟨hbMemV, hbBound⟩
  have hForceStar := dualityCutoffForceLimit U ε hε hLip χ hχ ν FStar A a
    hFStarMemVRef hFStarConvVRef ⟨hAgradMemV, hABound⟩ ⟨hAmemV, haBound⟩
  have hBulk := dualityCutoffBulkLimit U γ ε hγ hε hLip χ hχ ν a b e eStar A B
    a₀ b₀ e₀ eStar₀ A₀ B₀
    ⟨hAmemG, huMemG, hAconvG⟩ ⟨hStarMemG, hb₀MemG, hbConvG⟩
    ⟨heMemG, he₀MemG, heConvG⟩ ⟨heStarMemG, heStar₀MemG, heStarConvG⟩
    ⟨hAgradMemG, hGmemG, hAgradConvG⟩ ⟨hBmemG, hB₀MemG, hBconvG⟩
  let S : Set (ℝ × Phase d) := Set.univ ×ˢ K
  let μfull : Measure (ℝ × Phase d) := ν.prod (GKEK.gibbs U ε)
  have hμrestrict : μg = μfull.restrict S := by
    dsimp [μg, μfull, S, ν]
    calc
      (volume.restrict (Ioo s r)).prod ((GKEK.gibbs U ε).restrict K) =
          ((volume.restrict (Ioo s r)).restrict Set.univ).prod
            ((GKEK.gibbs U ε).restrict K) := by simp
      _ = ((volume.restrict (Ioo s r)).prod (GKEK.gibbs U ε)).restrict
          (Set.univ ×ˢ K) := Measure.prod_restrict Set.univ K
  have hGibbsKFinite : IsFiniteMeasure ((GKEK.gibbs U ε).restrict K) := by
    apply isFiniteMeasure_restrict.2
    exact (lt_of_le_of_lt (hGibbsLe K) hK.measure_lt_top).ne
  letI instCauchyDualityReversedTimeCutoffGibbsRestrictFinite :
      IsFiniteMeasure ((GKEK.gibbs U ε).restrict K) := hGibbsKFinite
  letI instCauchyDualityReversedTimeCutoffMuGFinite : IsFiniteMeasure μg := by
    dsimp [μg]
    infer_instance
  letI instCauchyDualityReversedTimeCutoffMuRestrictFinite :
      IsFiniteMeasure (μfull.restrict S) := by
    rw [← hμrestrict]
    infer_instance
  have hχcont : Continuous χ := hχ.1.continuous
  have hχzero : ∀ x, x ∉ K → χ x = 0 := by
    intro x hx
    by_contra hχx
    apply hx
    exact subset_tsupport χ (Function.mem_support.mpr hχx)
  obtain ⟨Bχ, hBχ⟩ := hK.bddAbove_image (f := fun x : Phase d => ‖χ x‖)
    hχcont.continuousOn.norm
  let Cχ : ℝ := max Bχ 0
  have hχboundK (x : Phase d) (hx : x ∈ K) : ‖χ x‖ ≤ Cχ := by
    have hx' : ‖χ x‖ ∈ (fun x : Phase d => ‖χ x‖) '' K := ⟨x, hx, rfl⟩
    exact (hBχ hx').trans (le_max_left _ _)
  have hχbound (x : Phase d) : ‖χ x‖ ≤ Cχ := by
    by_cases hx : x ∈ K
    · exact hχboundK x hx
    · rw [hχzero x hx]
      rw [norm_zero]
      change (0 : ℝ) ≤ max Bχ 0
      exact le_max_right _ _
  let χsp : ℝ × Phase d → ℝ := fun z => χ z.2
  have hχspMem : MemLp χsp ⊤ (μfull.restrict S) := by
    apply memLp_top_of_bound
      ((hχcont.measurable.comp measurable_snd).aestronglyMeasurable) Cχ
    exact Filter.Eventually.of_forall fun z => hχbound z.2
  have hχspSupport : Function.support χsp ⊆ S := by
    intro z hz
    exact ⟨Set.mem_univ _, subset_tsupport χ (by simpa [χsp] using hz)⟩
  have hDmemRestr (n : ℕ) : MemLp (D n) 2 (μfull.restrict S) := by
    rw [← hμrestrict]
    exact hDmemG n
  have hbmemRestr (n : ℕ) : MemLp (b n) 2 (μfull.restrict S) := by
    rw [← hμrestrict]
    exact hStarMemG n
  have hamemRestr (n : ℕ) : MemLp (a n) 2 (μfull.restrict S) := by
    rw [← hμrestrict]
    exact hAmemG n
  have hDStarMemRestr (n : ℕ) :
      MemLp (fun z => DStar n (t-z.1,z.2)) 2 (μfull.restrict S) := by
    rw [← hμrestrict]
    exact hDStarMemG n
  have hBalance (n : ℕ) :
      (∫ τ in Ioo s r, ∫ x, χ x *
        (D n (τ,x) * aStar n (t-τ,x) - a n (τ,x) * DStar n (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) =
      ∫ x, χ x * (a n (r,x) * aStar n (s,x) - a n (s,x) * aStar n (r,x))
        ∂GKEK.gibbs U ε := by
    have hprod := dualityCutoffProductDifference μfull S χsp (D n) (b n) (a n)
      (fun z => DStar n (t-z.1,z.2)) hχspMem hχspSupport
      (hDmemRestr n) (hbmemRestr n) (hamemRestr n) (hDStarMemRestr n)
    have hF : Integrable (Function.uncurry (fun τ x => χ x *
        (D n (τ,x) * aStar n (t-τ,x) - a n (τ,x) * DStar n (t-τ,x)))) μfull := by
      simpa only [Function.uncurry_def, χsp, b] using hprod.1
    have h := dualityReversedTimeCutoff_integratedScalarProductBalance
      (μ := GKEK.gibbs U ε) χ (a n) (D n) (aStar n) (DStar n)
      (hPointBalance n) (by simpa [μfull, ν] using hF)
    simpa [r, htr] using h
  let src (n : ℕ) (τ : ℝ) : ℝ :=
    ∫ x, χ x * (e n (τ,x) * aStar n (t-τ,x) -
      a n (τ,x) * eStar n (τ,x)) ∂GKEK.gibbs U ε
  let trans (n : ℕ) (τ : ℝ) : ℝ :=
    ∫ x, a n (τ,x) * aStar n (t-τ,x) *
      GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0,x)
      ∂GKEK.gibbs U ε
  let flux (n : ℕ) (τ : ℝ) : ℝ :=
    ∫ x, inner ℝ
      (aStar n (t-τ,x) • gradP (a n) (τ,x) -
        a n (τ,x) • gradP (aStar n) (t-τ,x))
      (GKEK.gradP (fun z => χ z.2) (0,x)) ∂GKEK.gibbs U ε
  let force (n : ℕ) (τ : ℝ) : ℝ :=
    ∫ x in K, inner ℝ (F n (τ,x))
      ((χ x * GKEK.gibbsDensity U ε x) • gradP (aStar n) (t-τ,x) +
        aStar n (t-τ,x) • (GKEK.gibbsDensity U ε x •
          GKEK.gradP (fun z => χ z.2) (0,x) -
          (ε⁻¹ * χ x * GKEK.gibbsDensity U ε x) • x.p)) ∂volume
  let forceStar (n : ℕ) (τ : ℝ) : ℝ :=
    ∫ x in K, inner ℝ (FStar n (τ,x))
      ((χ x * GKEK.gibbsDensity U ε x) • gradP (a n) (τ,x) +
        a n (τ,x) • (GKEK.gibbsDensity U ε x •
          GKEK.gradP (fun z => χ z.2) (0,x) -
          (ε⁻¹ * χ x * GKEK.gibbsDensity U ε x) • x.p)) ∂volume
  have hSourceOuter (n : ℕ) : Integrable (src n) ν := by
    have h := (hBulk.1 n).1
    change Integrable (fun z => χ z.2 * (e n z * b n z - a n z * eStar n z)) μfull at h
    simpa only [src, Function.uncurry_def, b, μfull] using h.integral_prod_left
  have hTransOuter (n : ℕ) : Integrable (trans n) ν := by
    have h := (hBulk.1 n).2.1
    change Integrable (fun z => a n z * b n z *
      GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0,z.2)) μfull at h
    simpa only [trans, Function.uncurry_def, b, μfull] using h.integral_prod_left
  have hGradB (n : ℕ) (τ : ℝ) (x : Phase d) :
      gradP (b n) (τ,x) = gradP (aStar n) (t-τ,x) := rfl
  have hFluxOuter (n : ℕ) : Integrable (flux n) ν := by
    have h := (hBulk.1 n).2.2
    change Integrable (fun z => inner ℝ (b n z • A n z - a n z • B n z)
      (GKEK.gradP (fun z => χ z.2) (0,z.2))) μfull at h
    simpa only [flux, Function.uncurry_def, b, A, B, hGradB, μfull] using
      h.integral_prod_left
  have hForceOuter (n : ℕ) : Integrable (force n) ν := by
    have h := hForceF.1 n
    simpa only [force, F, b, B, hGradB] using
      h.integral_prod_left
  have hForceStarOuter (n : ℕ) : Integrable (forceStar n) ν := by
    have h := hForceStar.1 n
    simpa only [forceStar, FStar, A, a] using
      h.integral_prod_left
  have hIntegratedSlice (n : ℕ) :
      (∫ τ in Ioo s r, ∫ x, χ x *
        (D n (τ,x) * aStar n (t-τ,x) - a n (τ,x) * DStar n (t-τ,x))
          ∂GKEK.gibbs U ε ∂volume) =
      (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
        γ * ε * (∫ τ, flux n τ ∂ν) - (∫ τ, force n τ ∂ν) -
          (∫ τ, forceStar n τ ∂ν) := by
    calc
      _ = ∫ τ, (((src n τ - trans n τ) - (γ * ε) * flux n τ) -
          force n τ) - forceStar n τ ∂ν := by
            apply integral_congr_ae
            filter_upwards [hSlicePair n] with τ hτ
            simpa [src, trans, flux, force, forceStar] using hτ
      _ = (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
          γ * ε * (∫ τ, flux n τ ∂ν) - (∫ τ, force n τ ∂ν) -
            (∫ τ, forceStar n τ ∂ν) := by
            have hFL : Integrable (fun τ => (γ * ε) * flux n τ) ν :=
              (hFluxOuter n).const_mul (γ * ε)
            calc
              _ = (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
                    (∫ τ, (γ * ε) * flux n τ ∂ν) -
                    (∫ τ, force n τ ∂ν) - (∫ τ, forceStar n τ ∂ν) :=
                dualityReversedTimeCutoff_integralFiveSub ν (src n) (trans n)
                  (fun τ => (γ * ε) * flux n τ) (force n) (forceStar n)
                  (hSourceOuter n) (hTransOuter n) hFL
                  (hForceOuter n) (hForceStarOuter n)
              _ = (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
                    γ * ε * (∫ τ, flux n τ ∂ν) -
                    (∫ τ, force n τ ∂ν) - (∫ τ, forceStar n τ ∂ν) := by
                calc
                  _ = (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
                        ((γ * ε) * (∫ τ, flux n τ ∂ν)) -
                        (∫ τ, force n τ ∂ν) - (∫ τ, forceStar n τ ∂ν) := by
                      rw [integral_const_mul]
                  _ = (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
                        γ * ε * (∫ τ, flux n τ ∂ν) -
                        (∫ τ, force n τ ∂ν) - (∫ τ, forceStar n τ ∂ν) := by
                      ring_nf
  -- Assemble the endpoint identity with the integrated slice balance.
  have hSeqEq (n : ℕ) :
      ∫ x, χ x * (a n (r,x) * aStar n (s,x) - a n (s,x) * aStar n (r,x))
        ∂GKEK.gibbs U ε =
      (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
        γ * ε * (∫ τ, flux n τ ∂ν) - (∫ τ, force n τ ∂ν) -
          (∫ τ, forceStar n τ ∂ν) := by
    rw [← hBalance n, hIntegratedSlice n]
  have hEndAt (q τ : ℝ) (hq : q ∈ Icc 0 T) (hτ : τ ∈ Icc 0 T) :
      Tendsto (fun n => ∫ x, χ x * (a n (q,x) * aStar n (τ,x))
        ∂GKEK.gibbs U ε) atTop
        (𝓝 (∫ x, χ x * (u q x * uStar τ x) ∂GKEK.gibbs U ε)) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_)
      (dualityReversedTimeCutoff_endpointBilinearLimitFull U γ ε T hε hLip hU0
        u uStar f fStar g gStar κ hu huStar φ hφ χ hχ δseq hδ q τ hq hτ)
    apply integral_congr_ae
    filter_upwards [] with x
    rw [haAll n q hq x, haStarAll n τ hτ x]
  have hEndpointLimit : Tendsto
      (fun n => ∫ x, χ x * (a n (r,x) * aStar n (s,x) -
        a n (s,x) * aStar n (r,x)) ∂GKEK.gibbs U ε) atTop
      (𝓝 (∫ x, χ x * (u r x * uStar s x - u s x * uStar r x)
        ∂GKEK.gibbs U ε)) := by
    have h1 := hEndAt r s ⟨le_of_lt hrStrip.1, hrStrip.2.le⟩
      ⟨le_of_lt hsStrip.1, hsStrip.2.le⟩
    have h2 := hEndAt s r ⟨le_of_lt hsStrip.1, hsStrip.2.le⟩
      ⟨le_of_lt hrStrip.1, hrStrip.2.le⟩
    have hχMemK : MemLp χ ⊤ ((GKEK.gibbs U ε).restrict K) :=
      memLp_top_of_bound hχcont.measurable.aestronglyMeasurable Cχ
        (Filter.Eventually.of_forall hχbound)
    have hχSupport : Function.support χ ⊆ K := subset_tsupport χ
    have haK (n : ℕ) (q : ℝ) (hq : q ∈ Icc 0 T) :
        MemLp (fun x => a n (q,x)) 2 ((GKEK.gibbs U ε).restrict K) := by
      have h := dualityReversedTimeCutoff_mollifiedSliceGibbsMemLp U γ ε T
        .forward f g κ hε hLip hU0 u hu φ hφ K hK (δseq n) q hq
      simpa only [haAll n q hq] using h
    have haStarK (n : ℕ) (q : ℝ) (hq : q ∈ Icc 0 T) :
        MemLp (fun x => aStar n (q,x)) 2 ((GKEK.gibbs U ε).restrict K) := by
      have h := dualityReversedTimeCutoff_mollifiedSliceGibbsMemLp U γ ε T
        .adjoint fStar gStar κ hε hLip hU0 uStar huStar φ hφ K hK (δseq n) q hq
      simpa only [haStarAll n q hq] using h
    have huK (q : ℝ) (hq : q ∈ Icc 0 T) :
        MemLp (u q) 2 ((GKEK.gibbs U ε).restrict K) :=
      (hu.slice_L2 q hq).mono_measure Measure.restrict_le_self
    have huStarK (q : ℝ) (hq : q ∈ Icc 0 T) :
        MemLp (uStar q) 2 ((GKEK.gibbs U ε).restrict K) :=
      (huStar.slice_L2 q hq).mono_measure Measure.restrict_le_self
    have hdiff := h1.sub h2
    have hprod (n : ℕ) := dualityCutoffProductDifference (GKEK.gibbs U ε) K χ
      (fun x => a n (r,x)) (fun x => aStar n (s,x))
      (fun x => a n (s,x)) (fun x => aStar n (r,x)) hχMemK hχSupport
      (haK n r ⟨le_of_lt hrStrip.1, hrStrip.2.le⟩)
      (haStarK n s ⟨le_of_lt hsStrip.1, hsStrip.2.le⟩)
      (haK n s ⟨le_of_lt hsStrip.1, hsStrip.2.le⟩)
      (haStarK n r ⟨le_of_lt hrStrip.1, hrStrip.2.le⟩)
    have hprod₀ := dualityCutoffProductDifference (GKEK.gibbs U ε) K χ
      (u r) (uStar s) (u s) (uStar r) hχMemK hχSupport
      (huK r ⟨le_of_lt hrStrip.1, hrStrip.2.le⟩)
      (huStarK s ⟨le_of_lt hsStrip.1, hsStrip.2.le⟩)
      (huK s ⟨le_of_lt hsStrip.1, hsStrip.2.le⟩)
      (huStarK r ⟨le_of_lt hrStrip.1, hrStrip.2.le⟩)
    have hdiff' := hdiff.congr' (Filter.Eventually.of_forall fun n => (hprod n).2.symm)
    rw [hprod₀.2]
    exact hdiff'
  have hBulkLimit : Tendsto
      (fun n => (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
        γ * ε * (∫ τ, flux n τ ∂ν)) atTop
      (𝓝 ((∫ τ, ∫ x, χ x *
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂ν) -
        (∫ τ, ∫ x, u τ x * uStar (t-τ) x *
          GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0,x)
          ∂GKEK.gibbs U ε ∂ν) -
        γ * ε * (∫ τ, ∫ x, inner ℝ
          (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun z => χ z.2) (0,x)) ∂GKEK.gibbs U ε ∂ν))) := by
    let source₀ (z : ℝ × Phase d) := χ z.2 * (e₀ z * b₀ z - a₀ z * eStar₀ z)
    let trans₀ (z : ℝ × Phase d) := a₀ z * b₀ z *
      GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0,z.2)
    let flux₀ (z : ℝ × Phase d) :=
      inner ℝ (b₀ z • A₀ z - a₀ z • B₀ z) (GKEK.gradP (fun z => χ z.2) (0,z.2))
    have hRaw : Tendsto
        (fun n => (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
          γ * ε * (∫ τ, flux n τ ∂ν)) atTop
        (𝓝 ((∫ τ, ∫ x, source₀ (τ,x) ∂GKEK.gibbs U ε ∂ν) -
          (∫ τ, ∫ x, trans₀ (τ,x) ∂GKEK.gibbs U ε ∂ν) -
          γ * ε * (∫ τ, ∫ x, flux₀ (τ,x) ∂GKEK.gibbs U ε ∂ν))) := by
      simpa [src, trans, flux, source₀, trans₀, flux₀, b, B, hGradB] using hBulk.2
    have hSource₀ :
        (∫ τ, ∫ x, χ x * (g (τ,x) * uStar (t-τ) x -
          u τ x * gStar (t-τ,x)) ∂GKEK.gibbs U ε ∂ν) =
        (∫ τ, ∫ x, source₀ (τ,x) ∂GKEK.gibbs U ε ∂ν) := by
      apply integral_congr_ae
      filter_upwards [] with τ
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [source₀, e₀, eStar₀, a₀, b₀, rF, rStar]
      ring
    have hTrans₀ :
        (∫ τ, ∫ x, u τ x * uStar (t-τ) x *
          GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0,x)
          ∂GKEK.gibbs U ε ∂ν) =
        (∫ τ, ∫ x, trans₀ (τ,x) ∂GKEK.gibbs U ε ∂ν) := by
      apply integral_congr_ae
      filter_upwards [] with τ
      apply integral_congr_ae
      filter_upwards [] with x
      simp [trans₀, a₀, b₀]
    have hFlux₀ :
        (∫ τ, ∫ x, inner ℝ
          (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun z => χ z.2) (0,x)) ∂GKEK.gibbs U ε ∂ν) =
        (∫ τ, ∫ x, flux₀ (τ,x) ∂GKEK.gibbs U ε ∂ν) := by
      apply integral_congr_ae
      filter_upwards [] with τ
      apply integral_congr_ae
      filter_upwards [] with x
      simp [flux₀, a₀, b₀, A₀, B₀]
    rw [hSource₀, hTrans₀, hFlux₀]
    exact hRaw
  have hForceFzero : Tendsto (fun n => ∫ τ, force n τ ∂ν) atTop (𝓝 0) := by
    apply Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => ?_) hForceF.2
    apply integral_congr_ae
    filter_upwards [] with τ
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [F, B]
    rw [hGradB n τ x]
  have hForceStarZero : Tendsto (fun n => ∫ τ, forceStar n τ ∂ν) atTop (𝓝 0) := by
    exact hForceStar.2
  have hRhsLimit : Tendsto
      (fun n => (∫ τ, src n τ ∂ν) - (∫ τ, trans n τ ∂ν) -
        γ * ε * (∫ τ, flux n τ ∂ν) - (∫ τ, force n τ ∂ν) -
          (∫ τ, forceStar n τ ∂ν)) atTop
      (𝓝 ((∫ τ, ∫ x, χ x *
          (g (τ,x) * uStar (t-τ) x - u τ x * gStar (t-τ,x))
          ∂GKEK.gibbs U ε ∂ν) -
        (∫ τ, ∫ x, u τ x * uStar (t-τ) x *
          GKEK.Internal.Cauchy.hamiltonianTransport U (fun z => χ z.2) (0,x)
          ∂GKEK.gibbs U ε ∂ν) -
        γ * ε * (∫ τ, ∫ x, inner ℝ
          (uStar (t-τ) x • G (τ,x) - u τ x • GStar (t-τ,x))
          (GKEK.gradP (fun z => χ z.2) (0,x)) ∂GKEK.gibbs U ε ∂ν))) := by
    simpa using hBulkLimit.sub hForceFzero |>.sub hForceStarZero
  have hEq := Filter.Tendsto.congr' (Filter.Eventually.of_forall fun n => (hSeqEq n).symm)
    hRhsLimit
  have hmain := tendsto_nhds_unique hEndpointLimit hEq
  simpa [r, htr, MeasureTheory.integral_sub, real_inner_comm] using hmain

end GKEK.Internal.Cauchy

end
