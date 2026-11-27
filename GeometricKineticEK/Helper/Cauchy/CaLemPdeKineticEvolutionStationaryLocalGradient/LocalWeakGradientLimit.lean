/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionStationaryLocalGradient.PhaseTestMomentumPartial
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak gradient limits on compact subsets
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem stationaryWeakGradientLimit_integral_eq_setIntegral_of_tsupport_subset
    {d : ℕ} {K : Set (Phase d)} {f : Phase d → ℝ}
    (hSupport : tsupport f ⊆ K) :
    ∫ x, f x ∂volume = ∫ x in K, f x ∂volume := by
  rw [← MeasureTheory.setIntegral_univ]
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (subset_univ K)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hSupport h))

/-- The stationary local gradient step in the proof of Lemma (ca:lem:pde-kinetic-evolution), :
strong local `L²` convergence and a uniform local `L²` bound on weak gradients yield a weak momentum
gradient on the open subset. -/
theorem stationary_weak_gradient_on_open_of_local_l2_limit {d : ℕ}
    (K O : Set (Phase d)) (hK : IsCompact K) (hO : IsOpen O) (hOK : O ⊆ K)
    (w : Phase d → ℝ) (hw : MemLp w 2 (volume.restrict K))
    (u : ℕ → Phase d → ℝ) (G : ℕ → Phase d → Pos d)
    (hgrad : ∀ n, HasWeakMomentumGradientOn Set.univ (u n) (G n))
    (hconv : Tendsto
      (fun n => eLpNorm (fun x => u n x - w x) 2 (volume.restrict K)) atTop (𝓝 0))
    (hbound : ∃ C : ℝ, ∀ᶠ n in atTop,
      (∫ x in K, ‖G n x‖ ^ 2 ∂volume) ≤ C) :
    MomentumSobolevOn O w := by
  let μ := volume.restrict K
  let H := Lp (Pos d) 2 μ
  let HS := Lp ℝ 2 μ
  have hUmem : ∀ n, MemLp (u n) 2 μ := by
    intro n
    exact (hgrad n).2.2.1 K hK (subset_univ K)
  have hGmem : ∀ n, MemLp (G n) 2 μ := by
    intro n
    exact (hgrad n).2.2.2.1 K hK (subset_univ K)
  let uLp : ℕ → HS := fun n => (hUmem n).toLp (u n)
  let wLp : HS := hw.toLp w
  let gLp : ℕ → H := fun n => (hGmem n).toLp (G n)
  have huLp_tendsto : Tendsto uLp atTop (𝓝 wLp) := by
    change Tendsto (fun n => (hUmem n).toLp (u n)) atTop
      (𝓝 ((hw.toLp w) : HS))
    exact (MeasureTheory.Lp.tendsto_Lp_iff_tendsto_eLpNorm''
      (f := u) hUmem w hw).2 hconv
  have hnorm_sq (n : ℕ) : ‖gLp n‖ ^ 2 = ∫ x in K, ‖G n x‖ ^ 2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    calc
      ∫ x, inner ℝ (gLp n x) (gLp n x) ∂μ =
          ∫ x, ‖G n x‖ ^ 2 ∂μ := by
        apply integral_congr_ae
        filter_upwards [(hGmem n).coeFn_toLp] with x hx
        rw [hx, real_inner_self_eq_norm_sq]
      _ = ∫ x in K, ‖G n x‖ ^ 2 ∂volume := rfl
  obtain ⟨C, hC⟩ := hbound
  let R := Real.sqrt (max 0 C)
  have hgLp_bound : ∀ᶠ n in atTop, ‖gLp n‖ ≤ R := by
    filter_upwards [hC] with n hn
    have hsq : ‖gLp n‖ ^ 2 ≤ max 0 C := by
      rw [hnorm_sq n]
      exact hn.trans (le_max_right 0 C)
    dsimp [R]
    nlinarith [Real.sq_sqrt (le_max_left 0 C), Real.sqrt_nonneg (max 0 C),
      sq_nonneg (‖gLp n‖ - Real.sqrt (max 0 C))]
  have hReflexive : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hWeakCompact : IsCompact
      (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hReflexive 0 R
  have hWeakSeqCompact : IsSeqCompact
      (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hWeakCompact
  have hweakMem : ∀ᶠ n in atTop,
      toWeakSpace ℝ H (gLp n) ∈ toWeakSpace ℝ H '' Metric.closedBall (0 : H) R := by
    filter_upwards [hgLp_bound] with n hn
    exact ⟨gLp n, by simpa [Metric.mem_closedBall, dist_eq_norm] using hn, rfl⟩
  obtain ⟨z, hz, subseq, hsubseq, hweakSubseq⟩ :=
    hWeakSeqCompact.subseq_of_frequently_in hweakMem.frequently
  obtain ⟨gLimit, hgLimitBall, hzgLimit⟩ := hz
  have hweak : Tendsto
      (fun n => toWeakSpace ℝ H (gLp (subseq n))) atTop
      (𝓝 (toWeakSpace ℝ H gLimit)) := by
    rw [hzgLimit]
    change Tendsto ((fun n => toWeakSpace ℝ H (gLp n)) ∘ subseq) atTop (𝓝 z)
    exact hweakSubseq
  let GLimit : Phase d → Pos d := fun x => gLimit x
  refine ⟨GLimit, ?_⟩
  refine ⟨hO, ?_, ?_, ?_, ?_⟩
  · exact (Lp.aestronglyMeasurable gLimit).mono_measure
      (Measure.restrict_mono_set volume hOK)
  · intro L hL hLO
    exact hw.mono_measure
      (Measure.restrict_mono_set volume (hLO.trans hOK))
  · intro L hL hLO
    exact (Lp.memLp gLimit).mono_measure
      (Measure.restrict_mono_set volume (hLO.trans hOK))
  · intro a ha htestO i
    have hpart :=
      GKEK.Internal.Cauchy.stationary_phase_test_momentum_partial a ha i
    let b := phaseMomentumPartial a i
    have hpartTest : IsPhaseTest b := by simpa [b] using hpart.1
    have hpartSupport : tsupport b ⊆ tsupport a := by simpa [b] using hpart.2
    have hSupportA : tsupport a ⊆ K := htestO.trans hOK
    have hSupportB : tsupport b ⊆ K := hpartSupport.trans hSupportA
    have hbMemVolume : MemLp b 2 volume :=
      hpartTest.1.continuous.memLp_of_hasCompactSupport hpartTest.2
    have hbMem : MemLp b 2 μ := hbMemVolume.mono_measure Measure.restrict_le_self
    let bLp : HS := hbMem.toLp b
    let e : Pos d := EuclideanSpace.single i 1
    let v : Phase d → Pos d := fun x => a x • e
    have hvContinuous : Continuous v := ha.1.continuous.smul continuous_const
    have hvCompact : HasCompactSupport v := ha.2.smul_right
    have hvMemVolume : MemLp v 2 volume :=
      hvContinuous.memLp_of_hasCompactSupport hvCompact
    have hvMem : MemLp v 2 μ := hvMemVolume.mono_measure Measure.restrict_le_self
    let vLp : H := hvMem.toLp v
    let Fscalar : StrongDual ℝ HS := InnerProductSpace.toDual ℝ HS bLp
    let Fvector : StrongDual ℝ H := InnerProductSpace.toDual ℝ H vLp
    have hscalarPair (f : Phase d → ℝ) (hf : MemLp f 2 μ) :
        Fscalar (hf.toLp f) = ∫ x in K, b x * f x ∂volume := by
      change inner ℝ bLp (hf.toLp f) = _
      rw [MeasureTheory.L2.inner_def]
      change (∫ x, inner ℝ (bLp x) ((hf.toLp f) x) ∂μ) = _
      apply integral_congr_ae
      filter_upwards [hbMem.coeFn_toLp, hf.coeFn_toLp] with x hb hf
      rw [hb, hf, Real.inner_apply]
    have hvectorPair (F : Phase d → Pos d) (hF : MemLp F 2 μ) :
        Fvector (hF.toLp F) = ∫ x in K, F x i * a x ∂volume := by
      change inner ℝ vLp (hF.toLp F) = _
      rw [MeasureTheory.L2.inner_def]
      change (∫ x, inner ℝ (vLp x) ((hF.toLp F) x) ∂μ) = _
      apply integral_congr_ae
      filter_upwards [hvMem.coeFn_toLp, hF.coeFn_toLp] with x hv hF
      rw [hv, hF, inner_smul_left]
      simp [e, EuclideanSpace.inner_single_left]
      ring
    have hleftLimit : Tendsto
        (fun n => Fscalar (uLp (subseq n))) atTop
        (𝓝 (Fscalar wLp)) := by
      have huSubseq : Tendsto (fun n => uLp (subseq n)) atTop (𝓝 wLp) :=
        huLp_tendsto.comp hsubseq.tendsto_atTop
      have h := (Fscalar.continuous.tendsto wLp).comp huSubseq
      change Tendsto (fun n => Fscalar (uLp (subseq n))) atTop
        (𝓝 (Fscalar wLp)) at h
      exact h
    have hrightLimit : Tendsto
        (fun n => Fvector (gLp (subseq n))) atTop
        (𝓝 (Fvector gLimit)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) Fvector
    have hidentity (n : ℕ) :
        ∫ x in K, u (subseq n) x * b x ∂volume =
          -∫ x in K, G (subseq n) x i * a x ∂volume := by
      have hglobal := (hgrad (subseq n)).2.2.2.2 a ha
        (by intro x hx; exact Set.mem_univ x) i
      have hleftSupport : tsupport (fun x => u (subseq n) x * b x) ⊆ K :=
        tsupport_mul_subset_right.trans hSupportB
      have hrightSupport : tsupport (fun x => G (subseq n) x i * a x) ⊆ K :=
        tsupport_mul_subset_right.trans hSupportA
      rw [MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ] at hglobal
      rw [stationaryWeakGradientLimit_integral_eq_setIntegral_of_tsupport_subset hleftSupport,
        stationaryWeakGradientLimit_integral_eq_setIntegral_of_tsupport_subset hrightSupport]
        at hglobal
      exact hglobal
    have hpairIdentity (n : ℕ) :
        Fscalar (uLp (subseq n)) = -Fvector (gLp (subseq n)) := by
      rw [hscalarPair (u (subseq n)) (hUmem (subseq n)),
        hvectorPair (G (subseq n)) (hGmem (subseq n))]
      simpa [mul_comm] using hidentity n
    have hrightNegLimit : Tendsto
        (fun n => -Fvector (gLp (subseq n))) atTop
        (𝓝 (-Fvector gLimit)) := hrightLimit.neg
    have hleftEqRight : (fun n => Fscalar (uLp (subseq n))) =
        fun n => -Fvector (gLp (subseq n)) := funext hpairIdentity
    have hleftLimitRight : Tendsto
        (fun n => -Fvector (gLp (subseq n))) atTop (𝓝 (Fscalar wLp)) := by
      rw [hleftEqRight] at hleftLimit
      exact hleftLimit
    have hpairLimit := tendsto_nhds_unique hleftLimitRight hrightNegLimit
    have hleftLimitPair : Fscalar wLp = ∫ x in K, b x * w x ∂volume := by
      simpa [wLp] using hscalarPair w hw
    have hrightLimitPair : Fvector gLimit = ∫ x in K, GLimit x i * a x ∂volume := by
      have hGMem : MemLp GLimit 2 μ := Lp.memLp gLimit
      have htoLp : (hGMem.toLp GLimit : H) = gLimit := by
        exact Lp.toLp_coeFn gLimit hGMem
      rw [← htoLp]
      simpa [GLimit] using hvectorPair GLimit hGMem
    have hSupportBOpen : tsupport b ⊆ O := hpartSupport.trans htestO
    have hleftKO : ∫ x in K, b x * w x ∂volume =
        ∫ x in O, b x * w x ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hK.measurableSet hOK
      intro x hx
      have hbzero : b x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hb => hx.2 (hSupportBOpen hb))
      simp [hbzero]
    have hrightKO : ∫ x in K, GLimit x i * a x ∂volume =
        ∫ x in O, GLimit x i * a x ∂volume := by
      apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        hK.measurableSet hOK
      intro x hx
      have hazero : a x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun ha' => hx.2 (htestO ha'))
      simp [hazero]
    rw [hleftLimitPair, hrightLimitPair, hleftKO, hrightKO] at hpairLimit
    simpa [mul_comm] using hpairLimit
end GKEK.Internal.Cauchy
end
