/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EqEkIntegratedPenaltyEnergy
public import GeometricKineticEK.Helper.Assembly.EqEkPenaltyTruncatedPoisson
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitFixedTimeStrongConvergence
public import GeometricKineticEK.Helper.Assembly.PropEkPenaltyLimitTimeIntegralConvergence
public import Mathlib.MeasureTheory.Function.L2Space

import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Analysis.Convex.Uniform.Basic

/-! # Selected killed occupation: truncated Poisson equation -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

namespace GKEK.Internal.Assembly

private theorem selectedTruncatedPoisson_weakSubseq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (g : ℕ → E) (R : ℝ) (hg : ∀ n, ‖g n‖ ≤ R) :
    ∃ (ψ : ℕ → ℕ) (x : E), StrictMono ψ ∧
      ∀ v : E, Tendsto (fun n => inner ℝ v (g (ψ n))) atTop (𝓝 (inner ℝ v x)) := by
  have hK : IsCompact (toWeakSpace ℝ E '' Metric.closedBall (0 : E) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace 0 R
  have hu : ∀ n, toWeakSpace ℝ E (g n) ∈
      toWeakSpace ℝ E '' Metric.closedBall (0 : E) R := fun n =>
    ⟨g n, by simpa using hg n, rfl⟩
  obtain ⟨_, ⟨x, -, rfl⟩, ψ, hψ, hlim⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hK hu
  refine ⟨ψ, x, hψ, fun v => ?_⟩
  have hc : Continuous (fun z : WeakSpace ℝ E =>
      (innerSL ℝ v) ((toWeakSpace ℝ E).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ E).flip (innerSL ℝ v)
  have h := (hc.tendsto _).comp hlim
  simpa [Function.comp_def] using h

private theorem selectedTruncatedPoisson_hamContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) : Continuous (GKEK.ham U) := by
  unfold GKEK.ham GKEK.Phase.q GKEK.Phase.p
  fun_prop

private theorem selectedTruncatedPoisson_densityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) :
    Continuous (GKEK.gibbsDensity U ε) := by
  unfold GKEK.gibbsDensity
  exact Real.continuous_exp.comp
    ((selectedTruncatedPoisson_hamContinuous U hU).neg.div_const ε)

private theorem selectedTruncatedPoisson_densityPositive {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (x : GKEK.Phase d) :
    0 < GKEK.gibbsDensity U ε x := Real.exp_pos _

private theorem selectedTruncatedPoisson_gibbs_eq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) :
    GKEK.gibbs U ε = volume.withDensity
      (fun x => ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := rfl

private theorem selectedTruncatedPoisson_volume_ac {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) :
    (volume : Measure (GKEK.Phase d)) ≪ GKEK.gibbs U ε := by
  rw [selectedTruncatedPoisson_gibbs_eq]
  refine withDensity_absolutelyContinuous' ?_ ?_
  · exact (ENNReal.measurable_ofReal.comp
      (selectedTruncatedPoisson_densityContinuous U hU ε).measurable).aemeasurable
  · exact Filter.Eventually.of_forall fun x => by
      simpa using selectedTruncatedPoisson_densityPositive U ε x

private theorem selectedTruncatedPoisson_densityLower {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ K, m ≤ GKEK.gibbsDensity U ε x := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne
    (selectedTruncatedPoisson_densityContinuous U hU ε).continuousOn
  exact ⟨_, selectedTruncatedPoisson_densityPositive U ε x₀, fun x hx => hmin hx⟩

private theorem selectedTruncatedPoisson_densityUpper {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K) :
    ∃ M : ℝ, ∀ x ∈ K, GKEK.gibbsDensity U ε x ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne
    (selectedTruncatedPoisson_densityContinuous U hU ε).continuousOn
  exact ⟨_, fun x hx => hmax hx⟩

private theorem selectedTruncatedPoisson_gibbsFiniteOnCompacts {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) :
    IsFiniteMeasureOnCompacts (GKEK.gibbs U ε) := by
  refine ⟨fun K hK => ?_⟩
  obtain ⟨M, hM⟩ := selectedTruncatedPoisson_densityUpper U hU ε K hK
  rw [selectedTruncatedPoisson_gibbs_eq, withDensity_apply _ hK.measurableSet]
  calc ∫⁻ x in K, ENNReal.ofReal (GKEK.gibbsDensity U ε x)
      ≤ ∫⁻ x in K, ENNReal.ofReal M := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        exact ENNReal.ofReal_le_ofReal (hM x hx)
    _ < ⊤ := by
        rw [setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

private theorem selectedTruncatedPoisson_integralTransfer {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) :
    ∫ x, F x ∂GKEK.gibbs U ε =
      ∫ x, GKEK.gibbsDensity U ε x * F x ∂volume := by
  rw [selectedTruncatedPoisson_gibbs_eq]
  have hρ : Measurable fun x => (GKEK.gibbsDensity U ε x).toNNReal :=
    (selectedTruncatedPoisson_densityContinuous U hU ε).measurable.real_toNNReal
  have h := integral_withDensity_eq_integral_smul
    (μ := (volume : Measure (GKEK.Phase d))) hρ F
  refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
  simp only [NNReal.smul_def, smul_eq_mul]
  rw [Real.coe_toNNReal _ (selectedTruncatedPoisson_densityPositive U ε x).le]

private theorem selectedTruncatedPoisson_locallyMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : GKEK.Phase d → E) (hf : MemLp f 2 (GKEK.gibbs U ε)) :
    GKEK.LocallyMemLpOn volume Set.univ f := by
  intro K hK _
  obtain ⟨m, hm, hmK⟩ := selectedTruncatedPoisson_densityLower U hU ε K hK
  have hm0 : ENNReal.ofReal m ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hle : volume.restrict K ≤ (ENNReal.ofReal m)⁻¹ • GKEK.gibbs U ε := by
    rw [Measure.le_iff]
    intro s hs
    rw [Measure.restrict_apply hs, smul_apply, smul_eq_mul]
    have h1 : GKEK.gibbs U ε (s ∩ K) ≤ GKEK.gibbs U ε s :=
      measure_mono inter_subset_left
    have h2 : ENNReal.ofReal m * volume (s ∩ K) ≤ GKEK.gibbs U ε (s ∩ K) := by
      rw [selectedTruncatedPoisson_gibbs_eq,
        withDensity_apply _ (hs.inter hK.measurableSet)]
      calc ENNReal.ofReal m * volume (s ∩ K)
          = ∫⁻ x in s ∩ K, ENNReal.ofReal m := by rw [setLIntegral_const]
        _ ≤ _ := by
          refine setLIntegral_mono' (hs.inter hK.measurableSet) fun x hx => ?_
          exact ENNReal.ofReal_le_ofReal (hmK x hx.2)
    calc volume (s ∩ K) = (ENNReal.ofReal m)⁻¹ *
        (ENNReal.ofReal m * volume (s ∩ K)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hm0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal m)⁻¹ * GKEK.gibbs U ε s := by gcongr; exact h2.trans h1
  have hcf : (ENNReal.ofReal m)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hm0
  exact (hf.smul_measure hcf).mono_measure hle

private theorem selectedTruncatedPoisson_scalarTestMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    MemLp (fun x => F x / GKEK.gibbsDensity U ε x) 2 (GKEK.gibbs U ε) := by
  have hfinite := selectedTruncatedPoisson_gibbsFiniteOnCompacts U hU ε
  have hcont : Continuous fun x => F x / GKEK.gibbsDensity U ε x :=
    hFc.div (selectedTruncatedPoisson_densityContinuous U hU ε)
      fun x => (selectedTruncatedPoisson_densityPositive U ε x).ne'
  refine hcont.memLp_of_hasCompactSupport ?_
  apply hFs.mono
  intro x hx
  simp only [Function.mem_support, ne_eq, div_eq_zero_iff, not_or] at hx ⊢
  exact hx.1

private theorem selectedTruncatedPoisson_ratioMemLpOfBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    [IsFiniteMeasure (GKEK.gibbs U ε)] (F : GKEK.Phase d → ℝ)
    (hF : Measurable F) (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hFsupp : Function.support F ⊆ K) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ᵐ x ∂(volume.restrict K), |F x| ≤ C) :
    MemLp (fun x => F x / GKEK.gibbsDensity U ε x) 2 (GKEK.gibbs U ε) := by
  obtain ⟨m, hm, hmK⟩ := selectedTruncatedPoisson_densityLower U hU ε K hK
  have hμac : GKEK.gibbs U ε ≪ (volume : Measure (GKEK.Phase d)) := by
    rw [selectedTruncatedPoisson_gibbs_eq]
    exact withDensity_absolutelyContinuous _ _
  have hboundVol : ∀ᵐ x ∂(volume : Measure (GKEK.Phase d)),
      |F x| ≤ C ∨ x ∉ K := by
    have hrestrict := (ae_restrict_iff' hK.measurableSet).mp hBound
    filter_upwards [hrestrict] with x hx
    by_cases hxK : x ∈ K
    · exact Or.inl (hx hxK)
    · exact Or.inr hxK
  have hboundμ : ∀ᵐ x ∂GKEK.gibbs U ε, |F x| ≤ C ∨ x ∉ K := by
    have hbadVol : (volume : Measure (GKEK.Phase d))
        {x | ¬ (|F x| ≤ C ∨ x ∉ K)} = 0 := by
      rw [← ae_iff]
      exact hboundVol
    have hbadμ : (GKEK.gibbs U ε) {x | ¬ (|F x| ≤ C ∨ x ∉ K)} = 0 :=
      hμac hbadVol
    rw [ae_iff]
    exact hbadμ
  have hratioMeas : Measurable (fun x => F x / GKEK.gibbsDensity U ε x) :=
    hF.div (selectedTruncatedPoisson_densityContinuous U hU ε).measurable
  refine MemLp.of_bound hratioMeas.aestronglyMeasurable (C / m) ?_
  filter_upwards [hboundμ] with x hx
  by_cases hxK : x ∈ K
  · have hFx : |F x| ≤ C := hx.elim id (fun hnot => (hnot hxK).elim)
    have hρpos := selectedTruncatedPoisson_densityPositive U ε x
    have hρ := hmK x hxK
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hρpos]
    apply (div_le_div_iff₀ hρpos hm).2
    calc
      |F x| * m ≤ C * m := mul_le_mul_of_nonneg_right hFx hm.le
      _ ≤ C * GKEK.gibbsDensity U ε x := mul_le_mul_of_nonneg_left hρ hC
  · have hFzero : F x = 0 := by
      by_contra hne
      exact hxK (hFsupp (Function.mem_support.mpr hne))
    simpa [hFzero] using (div_nonneg hC hm.le)

private theorem selectedTruncatedPoisson_existsScalarRepOfMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ)
    (hF : MemLp (fun x => F x / GKEK.gibbsDensity U ε x) 2 (GKEK.gibbs U ε)) :
    ∃ p : Lp ℝ 2 (GKEK.gibbs U ε),
      ∀ a : Lp ℝ 2 (GKEK.gibbs U ε), inner ℝ p a = ∫ x, F x * a x := by
  refine ⟨hF.toLp _, fun a => ?_⟩
  rw [L2.inner_def]
  have h1 : ∫ x, inner ℝ ((hF.toLp (fun x => F x /
        GKEK.gibbsDensity U ε x) : Lp ℝ 2 (GKEK.gibbs U ε)) x) (a x)
        ∂GKEK.gibbs U ε =
      ∫ x, a x * (F x / GKEK.gibbsDensity U ε x) ∂GKEK.gibbs U ε := by
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx]
    simp [mul_comm]
  rw [h1, selectedTruncatedPoisson_integralTransfer U hU ε]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  field_simp [ne_of_gt (selectedTruncatedPoisson_densityPositive U ε x)]

private theorem selectedTruncatedPoisson_vectorTestMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F)
    (i : Fin d) :
    MemLp (fun x => (F x / GKEK.gibbsDensity U ε x) •
      (EuclideanSpace.single i (1 : ℝ) : GKEK.Pos d)) 2 (GKEK.gibbs U ε) := by
  have hfinite := selectedTruncatedPoisson_gibbsFiniteOnCompacts U hU ε
  have hcont : Continuous fun x => (F x / GKEK.gibbsDensity U ε x) •
      (EuclideanSpace.single i (1 : ℝ) : GKEK.Pos d) :=
    (hFc.div (selectedTruncatedPoisson_densityContinuous U hU ε)
      fun x => (selectedTruncatedPoisson_densityPositive U ε x).ne').smul continuous_const
  refine hcont.memLp_of_hasCompactSupport ?_
  apply hFs.mono
  intro x hx
  simp only [Function.mem_support, ne_eq, smul_eq_zero, div_eq_zero_iff, not_or] at hx ⊢
  exact hx.1.1

private theorem selectedTruncatedPoisson_existsScalarRep {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F) :
    ∃ p : Lp ℝ 2 (GKEK.gibbs U ε),
      ∀ a : Lp ℝ 2 (GKEK.gibbs U ε), inner ℝ p a = ∫ x, F x * a x := by
  let hF := selectedTruncatedPoisson_scalarTestMemLp U hU ε F hFc hFs
  exact selectedTruncatedPoisson_existsScalarRepOfMemLp U hU ε F hF

private theorem selectedTruncatedPoisson_existsVectorRep {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (F : GKEK.Phase d → ℝ) (hFc : Continuous F) (hFs : HasCompactSupport F)
    (i : Fin d) :
    ∃ v : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε),
      ∀ g : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε),
        inner ℝ v g = ∫ x, F x * g x i := by
  let hF := selectedTruncatedPoisson_vectorTestMemLp U hU ε F hFc hFs i
  refine ⟨hF.toLp _, fun g => ?_⟩
  rw [L2.inner_def]
  have h1 : ∫ x, inner ℝ ((hF.toLp (fun x => (F x /
        GKEK.gibbsDensity U ε x) • (EuclideanSpace.single i (1 : ℝ) : GKEK.Pos d)) :
        Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε)) x) (g x) ∂GKEK.gibbs U ε =
      ∫ x, (F x / GKEK.gibbsDensity U ε x) * g x i ∂GKEK.gibbs U ε := by
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with x hx
    rw [hx, real_inner_smul_left, EuclideanSpace.inner_single_left]
    simp
  rw [h1, selectedTruncatedPoisson_integralTransfer U hU ε]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  field_simp [ne_of_gt (selectedTruncatedPoisson_densityPositive U ε x)]

private theorem selectedTruncatedPoisson_normSqLp {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} (g : Lp E 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
    real_inner_self_eq_norm_sq (g x))

private theorem selectedTruncatedPoisson_normSqToLp {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [selectedTruncatedPoisson_normSqLp]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

private theorem selectedTruncatedPoisson_l2NormTendsto {α : Type*}
    [MeasurableSpace α] {μ : Measure α}
    (f : ℕ → α → ℝ) (hf : ∀ n, MemLp (f n) 2 μ)
    (g : α → ℝ) (hg : MemLp g 2 μ)
    (hlim : Tendsto (fun n => ∫ x, (f n x - g x) ^ 2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ‖(hf n).toLp (f n) - hg.toLp g‖) atTop (𝓝 0) := by
  let aN : ℕ → Lp ℝ 2 μ := fun n => (hf n).toLp (f n)
  let a : Lp ℝ 2 μ := hg.toLp g
  have hsq : ∀ n, ‖aN n - a‖ ^ 2 = ∫ x, (f n x - g x) ^ 2 ∂μ := by
    intro n
    rw [selectedTruncatedPoisson_normSqLp]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (aN n) a, (hf n).coeFn_toLp, hg.coeFn_toLp]
      with x hsub hf' hg'
    rw [hsub, Pi.sub_apply, hf', hg', Real.norm_eq_abs, sq_abs]
  have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hlim
  change Tendsto (fun n => Real.sqrt (∫ x, (f n x - g x) ^ 2 ∂μ)) atTop
    (𝓝 (Real.sqrt 0)) at hsqrt
  have hfun : (fun n => Real.sqrt (∫ x, (f n x - g x) ^ 2 ∂μ)) =
      fun n => Real.sqrt (‖aN n - a‖ ^ 2) := by
    funext n
    rw [← hsq n]
  rw [hfun] at hsqrt
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt

private theorem selectedTruncatedPoisson_pmpEqFDeriv {d : ℕ}
    (φ : GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d)
    (x : GKEK.Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => φ (GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
    have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) = WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    have hAcont : Continuous (A : GKEK.Pos d → GKEK.Phase d) :=
      A.continuous_of_finiteDimensional
    let Ac : GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d := ⟨A, hAcont⟩
    have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) := Ac.contDiff
    simpa [Function.comp_def, A, f, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hline : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hcurve : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by
      simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hcurve
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • GKEK.Phase.mk 0 e))
      (fderiv ℝ φ x (GKEK.Phase.mk 0 e)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (GKEK.Phase.mk 0 e)
  have hcoord (t : ℝ) : GKEK.Phase.mk x.q (x.p + t • e) =
      x + t • GKEK.Phase.mk 0 e := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add,
        WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      fun t => φ (x + t • GKEK.Phase.mk 0 e) := by
    funext t
    exact congrArg φ (hcoord t)
  rw [hfun] at hline
  have hline' := hline
  have heq := hline'.unique hphaseLine
  rw [GKEK.phaseMomentumPartial]
  exact heq

private theorem selectedTruncatedPoisson_hasWeakGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU : Continuous U) (ε : ℝ)
    (f : ℕ → GKEK.Phase d → ℝ) (Gs : ℕ → GKEK.Phase d → GKEK.Pos d)
    (hG : ∀ n, GKEK.HasWeakMomentumGradientOn Set.univ (f n) (Gs n) ∧
      MemLp (Gs n) 2 (GKEK.gibbs U ε))
    (hf : ∀ n, MemLp (f n) 2 (GKEK.gibbs U ε))
    (h : GKEK.Phase d → ℝ) (hh : MemLp h 2 (GKEK.gibbs U ε))
    (hlim : Tendsto (fun n => ∫ x, (f n x - h x) ^ 2 ∂GKEK.gibbs U ε)
      atTop (𝓝 0))
    (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (g : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε))
    (hweak : ∀ v : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε),
      Tendsto (fun n => inner ℝ v ((hG (ψ n)).2.toLp (Gs (ψ n))))
        atTop (𝓝 (inner ℝ v g))) :
    GKEK.HasWeakMomentumGradientOn Set.univ h g := by
  have hac := selectedTruncatedPoisson_volume_ac U hU ε
  refine ⟨isOpen_univ, ?_,
    selectedTruncatedPoisson_locallyMemLp U hU ε h hh,
    selectedTruncatedPoisson_locallyMemLp U hU ε g (Lp.memLp g), ?_⟩
  · rw [Measure.restrict_univ]
    exact (Lp.aestronglyMeasurable g).mono_ac hac
  intro φ hφ _ i
  obtain ⟨hφsmooth, hφcompact⟩ := hφ
  have hpartialContinuous : Continuous (GKEK.phaseMomentumPartial φ i) := by
    have h1 : ContDiff ℝ 1 φ := hφsmooth.of_le (by exact_mod_cast le_top)
    have heq : GKEK.phaseMomentumPartial φ i =
        fun x => fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      funext x
      exact selectedTruncatedPoisson_pmpEqFDeriv φ h1 i x
    rw [heq]
    exact (hφsmooth.continuous_fderiv (by simp)).clm_apply continuous_const
  have hpartialCompact : HasCompactSupport (GKEK.phaseMomentumPartial φ i) := by
    have h1 : ContDiff ℝ 1 φ := hφsmooth.of_le (by exact_mod_cast le_top)
    have heq : GKEK.phaseMomentumPartial φ i =
        fun x => fderiv ℝ φ x (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
      funext x
      exact selectedTruncatedPoisson_pmpEqFDeriv φ h1 i x
    rw [heq]
    exact hφcompact.fderiv_apply ℝ _
  obtain ⟨pL, hpL⟩ := selectedTruncatedPoisson_existsScalarRep U hU ε
    (GKEK.phaseMomentumPartial φ i) hpartialContinuous hpartialCompact
  obtain ⟨vL, hvL⟩ := selectedTruncatedPoisson_existsVectorRep U hU ε φ
    hφsmooth.continuous hφcompact i
  let aN : ℕ → Lp ℝ 2 (GKEK.gibbs U ε) := fun n => (hf n).toLp (f n)
  let a : Lp ℝ 2 (GKEK.gibbs U ε) := hh.toLp h
  have hnorm : Tendsto (fun n => ‖aN n - a‖) atTop (𝓝 0) := by
    have hsq : ∀ n, ‖aN n - a‖ ^ 2 =
        ∫ x, (f n x - h x) ^ 2 ∂GKEK.gibbs U ε := by
      intro n
      rw [selectedTruncatedPoisson_normSqLp]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (aN n) a, (hf n).coeFn_toLp, hh.coeFn_toLp]
        with x hsub hf' hh'
      rw [hsub, Pi.sub_apply, hf', hh', Real.norm_eq_abs, sq_abs]
    have hsqrt := (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hlim
    change Tendsto (fun n => Real.sqrt (∫ x, (f n x - h x) ^ 2
      ∂GKEK.gibbs U ε)) atTop (𝓝 (Real.sqrt 0)) at hsqrt
    have hfun : (fun n => Real.sqrt (∫ x, (f n x - h x) ^ 2
        ∂GKEK.gibbs U ε)) = fun n => Real.sqrt (‖aN n - a‖ ^ 2) := by
      funext n
      rw [← hsq n]
    rw [hfun] at hsqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hA : Tendsto (fun n => inner ℝ pL (aN (ψ n))) atTop (𝓝 (inner ℝ pL a)) := by
    have ha : Tendsto (fun n => aN (ψ n)) atTop (𝓝 a) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact hnorm.comp hψ.tendsto_atTop
    exact tendsto_const_nhds.inner ha
  have hB : ∀ n, inner ℝ pL (aN n) =
      -inner ℝ vL ((hG n).2.toLp (Gs n)) := by
    intro n
    have hIBP := (hG n).1.2.2.2.2 φ ⟨hφsmooth, hφcompact⟩ (subset_univ _) i
    rw [Measure.restrict_univ] at hIBP
    have hleft : ∫ x, GKEK.phaseMomentumPartial φ i x * (aN n) x =
        ∫ x, f n x * GKEK.phaseMomentumPartial φ i x := by
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_eq (hf n).coeFn_toLp] with x hx
      rw [hx, mul_comm]
    have hright : ∫ x, φ x * ((hG n).2.toLp (Gs n) x) i =
        ∫ x, (Gs n x) i * φ x := by
      refine integral_congr_ae ?_
      filter_upwards [hac.ae_eq (hG n).2.coeFn_toLp] with x hx
      rw [hx, mul_comm]
    rw [hpL, hvL, hleft, hright, hIBP]
  have hC : Tendsto (fun n => inner ℝ pL (aN (ψ n))) atTop
      (𝓝 (-inner ℝ vL g)) := by
    have heq : (fun n => inner ℝ pL (aN (ψ n))) =
        fun n => -inner ℝ vL ((hG (ψ n)).2.toLp (Gs (ψ n))) :=
      funext fun n => hB (ψ n)
    rw [heq]
    exact (hweak vL).neg
  have hlimPair := tendsto_nhds_unique hA hC
  rw [hpL, hvL] at hlimPair
  have hleft : ∫ x, GKEK.phaseMomentumPartial φ i x * a x =
      ∫ x, h x * GKEK.phaseMomentumPartial φ i x := by
    refine integral_congr_ae ?_
    filter_upwards [hac.ae_eq hh.coeFn_toLp] with x hx
    rw [hx, mul_comm]
  have hright : ∫ x, φ x * (g x) i =
      ∫ x, (g x) i * φ x :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  rw [Measure.restrict_univ, ← hleft, ← hright]
  exact hlimPair

private theorem selectedTruncatedPoisson_timeIntegralContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε k T : ℝ) (B : Set (GKEK.Phase d))
    (w : ℝ → GKEK.Phase d → ℝ)
    (hw : GKEK.IsPenalizedSolution U γ ε B k w) (hT : 0 < T) :
    Continuous (GKEK.Internal.Assembly.killedTimeIntegral w T) := by
  obtain ⟨C, hC⟩ := hw.bdd
  change Continuous (fun x => ∫ t in (0 : ℝ)..T, w t x)
  apply intervalIntegral.continuous_of_dominated_interval
  · intro x
    have hm : Measurable (fun t : ℝ => w t x) := by
      have hmap : Measurable (fun t : ℝ => (t, x)) :=
        measurable_id.prodMk measurable_const
      convert hw.meas.comp hmap using 1
      funext t
      rfl
    exact hm.aestronglyMeasurable
  · intro x
    filter_upwards with t
    intro ht
    rw [uIoc_of_le hT.le] at ht
    change ‖w t x‖ ≤ C
    rw [Real.norm_eq_abs]
    exact hC t ht.1.le x
  · exact intervalIntegrable_const
  · filter_upwards [volume.ae_ne (0 : ℝ)] with t ht0 ht
    rw [uIoc_of_le hT.le] at ht
    have htpos : 0 < t := ht.1
    have hcomp := hw.cont.comp_continuous
      (Continuous.prodMk_right t)
      (by intro x; exact ⟨htpos, mem_univ x⟩)
    change Continuous (fun x : GKEK.Phase d => w t x) at hcomp
    exact hcomp

private theorem selectedTruncatedPoisson_terminalClosed {d : ℕ}
    (U : GKEK.Pos d → ℝ) (lam : ℝ) (qb : GKEK.Pos d)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B) : IsClosed B := by
  rcases hB.1 with ⟨θ, r, hθ, hr, hEq⟩
  rw [hEq, GKEK.tiltedEllipsoid]
  have hq : Continuous (fun x : GKEK.Phase d => x.q) :=
    WithLp.continuous_fst 2 _ _
  have hp : Continuous (fun x : GKEK.Phase d => x.p) :=
    WithLp.continuous_snd 2 _ _
  have hq' : Continuous (fun x : GKEK.Phase d => x.q - qb) :=
    hq.sub continuous_const
  have hp' : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - qb)) :=
    hp.add ((continuous_const : Continuous fun _ : GKEK.Phase d => θ).smul hq')
  have hsum : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - qb‖ ^ 2 + ‖x.p + θ • (x.q - qb)‖ ^ 2) :=
    (continuous_norm.comp hq').pow 2 |>.add ((continuous_norm.comp hp').pow 2)
  exact isClosed_le hsum continuous_const

set_option linter.style.haveILetI false in
private theorem selectedTruncatedPoisson_locallyIntegrableOfLocallyMemLp {d : ℕ}
    (D : Set (GKEK.Phase d)) (hD : IsOpen D) (f : GKEK.Phase d → ℝ)
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨D, Set.univ, hD, isClosed_univ, by simp⟩)).2
  intro K hKD hK
  letI instAssemblySelectedTruncatedPoissonFiniteVolumeOnCompact :
      IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKD).integrable (by norm_num)

/-! Equation (eq:ek-selected-truncated-poisson): the selected killed occupation has a global weak
momentum gradient and solves the exterior truncated Poisson equation. -/
set_option linter.style.haveILetI false in
theorem selectedTruncatedPoisson {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (B : Set (GKEK.Phase d)) (hB : GKEK.IsTerminal U lam qb B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) :
    ∀ T, 0 < T →
      let wε := GKEK.Internal.Assembly.selectedKilledEvolution w ε
      let u := GKEK.Internal.Assembly.killedTimeIntegral wε T
      ∃ G : GKEK.Phase d → GKEK.Pos d,
        GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
        MemLp G 2 (GKEK.gibbs U ε) ∧
        (∀ x, 0 ≤ u x ∧ u x ≤ T) ∧
        ContinuousOn u Bᶜ ∧
        GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε u
          (fun x => 1 - wε T x) := by
  classical
  intro T hT
  let rate : ℕ → ℝ := fun n => (n : ℝ) + 1
  let kseq : ℕ → {k : ℝ // 0 < k} := fun n => ⟨rate n, by positivity⟩
  let uN : ℕ → GKEK.Phase d → ℝ := fun n =>
    GKEK.Internal.Assembly.killedTimeIntegral (w ε (rate n)) T
  let GN : ℕ → GKEK.Phase d → GKEK.Pos d := fun n x =>
    ∫ t in Set.Icc (0 : ℝ) T, Classical.choose (hw (rate n) (by positivity)).grad t x
  let wN : ℕ → GKEK.Phase d → ℝ := fun n x => w ε (rate n) T x
  let wε : ℝ → GKEK.Phase d → ℝ :=
    fun t x => ⨅ k : {k : ℝ // 0 < k}, w ε k.1 t x
  let u : GKEK.Phase d → ℝ := GKEK.Internal.Assembly.killedTimeIntegral wε T
  obtain ⟨huMem, huBounds, huCont, _huLoc, huConv⟩ :=
    GKEK.Internal.Assembly.penaltyLimitTimeIntegralConvergence
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
  have hPoisson (n : ℕ) :
      (∀ x, 0 ≤ uN n x ∧ uN n x ≤ T) ∧
      GKEK.HasWeakMomentumGradientOn Set.univ (uN n) (GN n) ∧
      MemLp (GN n) 2 (GKEK.gibbs U ε) ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (uN n)
        (fun x => (Bᶜ).indicator (fun _ => (1 : ℝ)) x - wN n x -
          B.indicator (fun _ => rate n * uN n x) x) := by
    have h := GKEK.Internal.Assembly.penaltyTruncatedPoisson
      U qa qb hU γ hγ lam hlevel B hB ε hε w (rate n) (by positivity) T hT
      (hw (rate n) (by positivity))
    simpa [uN, GN, wN, rate] using h
  have hEnergy (n : ℕ) :
      GKEK.HasWeakMomentumGradientOn Set.univ (uN n) (GN n) ∧
      MemLp (GN n) 2 (GKEK.gibbs U ε) ∧
      GKEK.gibbsTotalMass U ε < ⊤ ∧
      ∫ x, ‖GN n x‖ ^ 2 ∂GKEK.gibbs U ε ≤
        T * (∫ t in Set.Icc (0 : ℝ) T,
          ∫ x, ‖Classical.choose (hw (rate n) (by positivity)).grad t x‖ ^ 2
            ∂GKEK.gibbs U ε) ∧
      T * (∫ t in Set.Icc (0 : ℝ) T,
          ∫ x, ‖Classical.choose (hw (rate n) (by positivity)).grad t x‖ ^ 2
            ∂GKEK.gibbs U ε) ≤
        T * (GKEK.gibbsTotalMass U ε).toReal / (2 * γ * ε) := by
    have h := GKEK.Internal.Assembly.integratedPenaltyEnergy
      U qa qb hU γ ε hγ hε lam hlevel B hB (rate n) T (by positivity) hT
      (w ε (rate n)) (hw (rate n) (by positivity))
    simpa [uN, GN, rate] using h
  have hMass : GKEK.gibbsTotalMass U ε < ⊤ := (hEnergy 0).2.2.1
  letI instAssemblySelectedTruncatedPoissonGibbsFinite :
      IsFiniteMeasure (GKEK.gibbs U ε) :=
    ⟨by simpa [GKEK.gibbsTotalMass] using hMass⟩
  have hRateTendsto : Tendsto kseq atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b.val
    filter_upwards [eventually_ge_atTop N] with n hn
    change b.val ≤ rate n
    have hN' : b < (N : ℝ) := by exact_mod_cast hN
    have hn' : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [show (n : ℝ) ≤ rate n by simp [rate]]
  have huNcont (n : ℕ) : Continuous (uN n) :=
    selectedTruncatedPoisson_timeIntegralContinuous U γ ε (rate n) T B
      (w ε (rate n)) (hw (rate n) (by positivity)) hT
  have huNMem (n : ℕ) : MemLp (uN n) 2 (GKEK.gibbs U ε) := by
    refine MemLp.of_bound (huNcont n).aestronglyMeasurable T ?_
    filter_upwards with x
    have hx := (hPoisson n).1 x
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨le_trans (neg_nonpos.mpr hT.le) hx.1, hx.2⟩
  let fLp : ℕ → Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε) := fun n =>
    ((hEnergy n).2.1).toLp (GN n)
  let energyBound : ℝ := T * (GKEK.gibbsTotalMass U ε).toReal / (2 * γ * ε)
  have hEnergyBoundNonneg : 0 ≤ energyBound := by
    dsimp [energyBound]
    positivity
  let R : ℝ := Real.sqrt energyBound
  have hRnonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hfnormBound (n : ℕ) : ‖fLp n‖ ≤ R := by
    have hsq : ‖fLp n‖ ^ 2 = ∫ x, ‖GN n x‖ ^ 2 ∂GKEK.gibbs U ε := by
      simpa [fLp] using selectedTruncatedPoisson_normSqToLp ((hEnergy n).2.1)
    have hEbound : ‖fLp n‖ ^ 2 ≤ energyBound := by
      rw [hsq]
      simpa [energyBound] using
        (hEnergy n).2.2.2.1.trans (hEnergy n).2.2.2.2
    nlinarith [norm_nonneg (fLp n), Real.sq_sqrt hEnergyBoundNonneg]
  obtain ⟨ψ, g, hψ, hWeak⟩ := selectedTruncatedPoisson_weakSubseq fLp R hfnormBound
  let hG : ∀ n, GKEK.HasWeakMomentumGradientOn Set.univ (uN n) (GN n) ∧
      MemLp (GN n) 2 (GKEK.gibbs U ε) := fun n =>
    ⟨(hPoisson n).2.1, (hEnergy n).2.1⟩
  have hWeak' : ∀ v : Lp (GKEK.Pos d) 2 (GKEK.gibbs U ε),
      Tendsto (fun n => inner ℝ v ((hG (ψ n)).2.toLp (GN (ψ n))))
        atTop (𝓝 (inner ℝ v g)) := by
    intro v
    simpa [fLp] using hWeak v
  have hConvAll : Tendsto (fun n =>
      ∫ x, (uN n x - u x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    simpa [Function.comp_def, uN, u, wε, kseq, rate] using huConv.comp hRateTendsto
  have hGradient := selectedTruncatedPoisson_hasWeakGradient U hU.lip.continuous ε
    uN GN hG huNMem u huMem hConvAll ψ hψ g hWeak'
  obtain ⟨v, hvMem, hvEq, hvConv, _hvRange⟩ :=
    GKEK.Internal.Assembly.penaltyLimitFixedTimeStrongConvergence
      U qa qb hU γ ε hγ hε lam hlevel B hB w hw T hT
  have hwNmeas (n : ℕ) : Measurable (wN n) := by
    have hmap : Measurable (fun x : GKEK.Phase d => (T, x)) :=
      measurable_const.prodMk measurable_id
    convert (hw (rate n) (by positivity)).meas.comp hmap using 1
    funext x
    rfl
  have hwNMem (n : ℕ) : MemLp (wN n) 2 (GKEK.gibbs U ε) := by
    obtain ⟨C, hC⟩ := (hw (rate n) (by positivity)).bdd
    let C' := max C 0
    have hC' : 0 ≤ C' := le_max_right _ _
    refine MemLp.of_bound (hwNmeas n).aestronglyMeasurable C' ?_
    filter_upwards with x
    rw [Real.norm_eq_abs]
    exact le_trans (hC T hT.le x) (le_max_left _ _)
  have hFixedConvSub : Tendsto (fun n =>
      ∫ x, (wN (ψ n) x - v x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0) := by
    have hrate := hRateTendsto.comp hψ.tendsto_atTop
    simpa [Function.comp_def, wN, kseq, rate] using
      hvConv.comp hrate
  have hWStrong : Tendsto
      (fun n => ‖(hwNMem (ψ n)).toLp (wN (ψ n)) - hvMem.toLp v‖)
      atTop (𝓝 0) :=
    selectedTruncatedPoisson_l2NormTendsto (fun n => wN (ψ n))
      (fun n => hwNMem (ψ n)) v hvMem hFixedConvSub
  have hOneMem : MemLp (fun _ : GKEK.Phase d => (1 : ℝ)) 2 (GKEK.gibbs U ε) :=
    MemLp.of_bound (measurable_const.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun _ => by norm_num [Real.norm_eq_abs])
  let oneLp : Lp ℝ 2 (GKEK.gibbs U ε) := hOneMem.toLp (fun _ => 1)
  let vLp : Lp ℝ 2 (GKEK.gibbs U ε) := hvMem.toLp v
  let wLp : ℕ → Lp ℝ 2 (GKEK.gibbs U ε) := fun n =>
    (hwNMem n).toLp (wN n)
  have hTargetMem : MemLp (fun x => 1 - wε T x) 2 (GKEK.gibbs U ε) := by
    have hmem : MemLp (fun x => 1 - v x) 2 (GKEK.gibbs U ε) := hOneMem.sub hvMem
    apply (memLp_congr_ae ?_).mp hmem
    filter_upwards [hvEq] with x hx
    simp [wε, GKEK.Internal.Assembly.selectedKilledEvolution, hx]
  have hTargetLocLp := selectedTruncatedPoisson_locallyMemLp U hU.lip.continuous ε
    (fun x => 1 - wε T x) hTargetMem
  have hBclosed := selectedTruncatedPoisson_terminalClosed U lam qb B hB
  have hBopen : IsOpen Bᶜ := hBclosed.isOpen_compl
  have huLocalUniv := selectedTruncatedPoisson_locallyMemLp U hU.lip.continuous ε u huMem
  have huLocalB : GKEK.LocallyMemLpOn volume Bᶜ u := by
    intro K hK hKD
    exact huLocalUniv K hK (subset_univ _)
  have hTargetLocalB : GKEK.LocallyMemLpOn volume Bᶜ (fun x => 1 - wε T x) := by
    intro K hK hKD
    exact hTargetLocLp K hK (subset_univ _)
  have huLocInt := selectedTruncatedPoisson_locallyIntegrableOfLocallyMemLp
    Bᶜ hBopen u huLocalB
  have hTargetLocInt := selectedTruncatedPoisson_locallyIntegrableOfLocallyMemLp
    Bᶜ hBopen (fun x => 1 - wε T x) hTargetLocalB
  change ∃ G : GKEK.Phase d → GKEK.Pos d,
    GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
    MemLp G 2 (GKEK.gibbs U ε) ∧
    (∀ x, 0 ≤ u x ∧ u x ≤ T) ∧ ContinuousOn u Bᶜ ∧
    GKEK.WeakNegativeGeneratorEquationOn .forward Bᶜ U γ ε u
      (fun x => 1 - wε T x)
  refine ⟨fun x => g x, hGradient, Lp.memLp g, huBounds, huCont, ?_⟩
  refine ⟨hBopen, huLocInt, hTargetLocInt, ?_⟩
  intro φ hφ hφD
  let O : GKEK.Phase d → ℝ := fun x =>
    -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x
  have hLipQ : LocallyLipschitzOn (GKEK.Phase.q '' (Set.univ : Set (GKEK.Phase d))) U := by
    simpa [GKEK.projQ] using hU.lip.locallyLipschitzOn
  have hOpData := GKEK.Internal.Cauchy.weightedTestsEquivalencePhaseOperatorData
    U γ ε hγ hε Set.univ isOpen_univ hLipQ .forward φ hφ
      (hφD.trans (subset_univ _))
  have hOmeas : Measurable O := hOpData.2.1
  have hOsupport : tsupport O ⊆ tsupport φ := hOpData.2.2.2.1
  obtain ⟨COp, hCOp, hOpBound⟩ := hOpData.2.2.2.2
  have hOBound : ∀ᵐ x ∂(volume.restrict (tsupport φ)), ‖O x‖ ≤ COp := by
    filter_upwards [hOpBound] with x hx
    exact hx.2
  have hOAbsBound : ∀ᵐ x ∂(volume.restrict (tsupport φ)), |O x| ≤ COp := by
    filter_upwards [hOBound] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hOmem := selectedTruncatedPoisson_ratioMemLpOfBound U hU.lip.continuous ε
    O hOmeas (tsupport φ) hφ.2 ((subset_tsupport O).trans hOsupport)
      COp hCOp hOAbsBound
  have hφmem := selectedTruncatedPoisson_scalarTestMemLp U hU.lip.continuous ε
    φ hφ.1.continuous hφ.2
  obtain ⟨pO, hpO⟩ := selectedTruncatedPoisson_existsScalarRepOfMemLp
    U hU.lip.continuous ε O hOmem
  obtain ⟨pφ, hpφ⟩ := selectedTruncatedPoisson_existsScalarRepOfMemLp
    U hU.lip.continuous ε φ hφmem
  have hφzero : ∀ x ∈ B, φ x = 0 := by
    intro x hxB
    by_contra hφx
    have hxnotB := hφD (subset_tsupport φ (Function.mem_support.mpr hφx))
    exact hxnotB hxB
  have hPoissonPair (n : ℕ) :
      ∫ x, O x * uN n x ∂volume =
        ∫ x, φ x * (1 - wN n x) ∂volume := by
    have hPtest :
        ∫ x, uN n x * O x ∂volume =
          ∫ x, ((Bᶜ).indicator (fun _ => (1 : ℝ)) x - wN n x -
            B.indicator (fun _ => rate n * uN n x) x) * φ x ∂volume := by
      have h := (((hPoisson n).2.2.2).2.2.2 φ hφ (hφD.trans (subset_univ _)))
      simpa [Measure.restrict_univ, O] using h
    calc
      ∫ x, O x * uN n x ∂volume = ∫ x, uN n x * O x ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => mul_comm _ _
      _ = ∫ x, ((Bᶜ).indicator (fun _ => (1 : ℝ)) x - wN n x -
          B.indicator (fun _ => rate n * uN n x) x) * φ x ∂volume := hPtest
      _ = ∫ x, (1 - wN n x) * φ x ∂volume := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ B
        · simp [hx, hφzero x hx]
        · simp [hx]
      _ = ∫ x, φ x * (1 - wN n x) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => mul_comm _ _
  let uLp : Lp ℝ 2 (GKEK.gibbs U ε) := huMem.toLp u
  have huLpTendsto : Tendsto
      (fun n => (huNMem (ψ n)).toLp (uN (ψ n))) atTop (𝓝 uLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact (selectedTruncatedPoisson_l2NormTendsto uN huNMem u huMem hConvAll).comp
      hψ.tendsto_atTop
  have hwLpTendsto : Tendsto (fun n => wLp (ψ n)) atTop (𝓝 vLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [wLp] using hWStrong
  have hSourceLpTendsto : Tendsto (fun n => oneLp - wLp (ψ n))
      atTop (𝓝 (oneLp - vLp)) := tendsto_const_nhds.sub hwLpTendsto
  have hLeftPairTendsto : Tendsto
      (fun n => inner ℝ pO ((huNMem (ψ n)).toLp (uN (ψ n)))) atTop
        (𝓝 (inner ℝ pO uLp)) := tendsto_const_nhds.inner huLpTendsto
  have hRightPairTendsto : Tendsto
      (fun n => inner ℝ pφ (oneLp - wLp (ψ n))) atTop
        (𝓝 (inner ℝ pφ (oneLp - vLp))) :=
    tendsto_const_nhds.inner hSourceLpTendsto
  have hOIntegralLp (n : ℕ) :
      inner ℝ pO ((huNMem n).toLp (uN n)) = ∫ x, O x * uN n x ∂volume := by
    rw [hpO]
    apply integral_congr_ae
    have hac := selectedTruncatedPoisson_volume_ac U hU.lip.continuous ε
    filter_upwards [hac.ae_eq (huNMem n).coeFn_toLp] with x hx
    rw [hx]
  have hSourceIntegralLp (n : ℕ) :
      inner ℝ pφ (oneLp - wLp n) = ∫ x, φ x * (1 - wN n x) ∂volume := by
    rw [hpφ]
    apply integral_congr_ae
    have hac := selectedTruncatedPoisson_volume_ac U hU.lip.continuous ε
    filter_upwards [hac.ae_eq hOneMem.coeFn_toLp,
      hac.ae_eq ((hwNMem n).coeFn_toLp),
      hac.ae_eq (Lp.coeFn_sub oneLp (wLp n))] with x hone hwx hsub
    have hone' : oneLp x = 1 := by simpa [oneLp] using hone
    have hwx' : wLp n x = wN n x := by simpa [wLp] using hwx
    rw [hsub]
    change φ x * (oneLp x - wLp n x) = φ x * (1 - wN n x)
    rw [hone', hwx']
  have hPairSeq (n : ℕ) :
      inner ℝ pO ((huNMem (ψ n)).toLp (uN (ψ n))) =
        inner ℝ pφ (oneLp - wLp (ψ n)) := by
    rw [hOIntegralLp, hSourceIntegralLp, hPoissonPair]
  have hLeftToRightLimit := hRightPairTendsto.congr'
    (Filter.Eventually.of_forall fun n => (hPairSeq n).symm)
  have hLimitPair := tendsto_nhds_unique hLeftPairTendsto hLeftToRightLimit
  have hLeftPairRep : inner ℝ pO uLp = ∫ x, O x * u x ∂volume := by
    rw [hpO]
    apply integral_congr_ae
    have hac := selectedTruncatedPoisson_volume_ac U hU.lip.continuous ε
    filter_upwards [hac.ae_eq huMem.coeFn_toLp] with x hx
    rw [hx]
  have hRightPairRep : inner ℝ pφ (oneLp - vLp) =
      ∫ x, φ x * (1 - v x) ∂volume := by
    rw [hpφ]
    apply integral_congr_ae
    have hac := selectedTruncatedPoisson_volume_ac U hU.lip.continuous ε
    filter_upwards [hac.ae_eq hOneMem.coeFn_toLp,
      hac.ae_eq hvMem.coeFn_toLp,
      hac.ae_eq (Lp.coeFn_sub oneLp vLp)] with x hone hvx hsub
    have hone' : oneLp x = 1 := by simpa [oneLp] using hone
    have hvx' : vLp x = v x := by simpa [vLp] using hvx
    rw [hsub]
    change φ x * (oneLp x - vLp x) = φ x * (1 - v x)
    rw [hone', hvx']
  have hvEqVolume : v =ᵐ[volume] wε T := by
    have hac := selectedTruncatedPoisson_volume_ac U hU.lip.continuous ε
    have h := hac.ae_eq hvEq
    change v =ᵐ[volume] GKEK.Internal.Assembly.selectedKilledEvolution w ε T
    exact h
  have hRightTargetRep :
      ∫ x, φ x * (1 - v x) ∂volume =
        ∫ x, (1 - wε T x) * φ x ∂volume := by
    apply integral_congr_ae
    filter_upwards [hvEqVolume] with x hx
    rw [hx]
    ring
  have hWholeEquation :
      ∫ x, u x * O x ∂volume = ∫ x, (1 - wε T x) * φ x ∂volume := by
    calc
      ∫ x, u x * O x ∂volume = inner ℝ pO uLp := by
        rw [hLeftPairRep]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => mul_comm _ _
      _ = inner ℝ pφ (oneLp - vLp) := hLimitPair
      _ = ∫ x, φ x * (1 - v x) ∂volume := hRightPairRep
      _ = ∫ x, (1 - wε T x) * φ x ∂volume := hRightTargetRep
  have hOzero : ∀ x ∉ Bᶜ, O x = 0 := by
    intro x hx
    have hxB : x ∈ B := by simpa using hx
    by_contra hne
    have hxO : x ∈ Function.support O := Function.mem_support.mpr hne
    have hxnotB := hφD (hOsupport (subset_tsupport O hxO))
    exact hxnotB hxB
  have hφzeroOutside : ∀ x ∉ Bᶜ, φ x = 0 := by
    intro x hx
    exact hφzero x (by simpa using hx)
  have hLeftRestrict :
      ∫ x in Bᶜ, u x * O x ∂volume = ∫ x, u x * O x ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [hOzero x hx]
  have hRightRestrict :
      ∫ x in Bᶜ, (1 - wε T x) * φ x ∂volume =
        ∫ x, (1 - wε T x) * φ x ∂volume := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [hφzeroOutside x hx]
  rw [hLeftRestrict, hRightRestrict]
  exact hWholeEquation
end GKEK.Internal.Assembly

end

