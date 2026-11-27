/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemRepDenseTestPairings
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-! # Weakly continuous all-time representative for Lions' equation -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private def lionsRepBox {d : ℕ} (μ : Measure (Phase d)) (C : ℝ) :
    Set (Lp ℝ 2 μ) := {v | ∀ᵐ x ∂μ, |v x| ≤ C}

private theorem lionsRepBox_convex {d : ℕ} (μ : Measure (Phase d))
    (C : ℝ) (_hC : 0 ≤ C) : Convex ℝ (lionsRepBox μ C) := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  have hsum := Lp.coeFn_add (a • x) (b • y)
  have hax := Lp.coeFn_smul a x
  have hby := Lp.coeFn_smul b y
  filter_upwards [hx, hy, hsum, hax, hby] with z hx hy hsum hax hby
  have hval : (a • x + b • y) z = a * x z + b * y z := by
    simp only [hsum, hax, hby, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hval]
  calc
    |a * x z + b * y z| ≤ |a * x z| + |b * y z| := abs_add_le _ _
    _ = a * |x z| + b * |y z| := by
      rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
    _ ≤ a * C + b * C := add_le_add
      (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = C := by rw [← add_mul, hab, one_mul]

private theorem lionsRepBox_isClosed {d : ℕ} (μ : Measure (Phase d))
    (C : ℝ) (_hC : 0 ≤ C) : IsClosed (lionsRepBox μ C) := by
  apply IsSeqClosed.isClosed
  intro seq lim hseq hlim
  obtain ⟨ns, hns, hAE⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  have hall : ∀ᵐ x ∂μ, ∀ n, |seq (ns n) x| ≤ C :=
    ae_all_iff.2 fun n => hseq (ns n)
  filter_upwards [hAE, hall] with x hx hbound
  have hclosed : IsClosed (Set.Icc (-C) C) := isClosed_Icc
  have hvalues : ∀ n, seq (ns n) x ∈ Set.Icc (-C) C := by
    intro n
    exact abs_le.mp (hbound n)
  have hlimval := hclosed.mem_of_tendsto hx (Filter.Eventually.of_forall hvalues)
  change |lim x| ≤ C
  exact abs_le.mpr hlimval

private theorem lionsRepBox_weakClosed {d : ℕ} (μ : Measure (Phase d))
    (C : ℝ) (hC : 0 ≤ C) :
    IsClosed ((toWeakSpace ℝ (Lp ℝ 2 μ)) '' lionsRepBox μ C) := by
  have hclosed := lionsRepBox_isClosed μ C hC
  have hconvex := lionsRepBox_convex μ C hC
  have himageClosure := Convex.toWeakSpace_closure ℝ hconvex
  rw [hclosed.closure_eq] at himageClosure
  rw [himageClosure]
  exact isClosed_closure

private theorem lionsRep_weakSubsequence {d : ℕ} (μ : Measure (Phase d))
    (v : ℕ → Lp ℝ 2 μ) (R : ℝ) (_hR : 0 ≤ R)
    (hv : ∀ n, ‖v n‖ ≤ R) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∃ vLimit : Lp ℝ 2 μ,
      Tendsto (fun n => toWeakSpace ℝ (Lp ℝ 2 μ) (v (ns n))) atTop
        (𝓝 (toWeakSpace ℝ (Lp ℝ 2 μ) vLimit)) := by
  letI cauchyRepLpInnerProduct : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace
  letI cauchyRepLpUniformConvex : UniformConvexSpace (Lp ℝ 2 μ) :=
    InnerProductSpace.toUniformConvexSpace
  have hsurj : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp ℝ 2 μ)) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcompact : IsCompact
      ((toWeakSpace ℝ (Lp ℝ 2 μ)) '' Metric.closedBall 0 R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hsurj 0 R
  have hseq : IsSeqCompact
      ((toWeakSpace ℝ (Lp ℝ 2 μ)) '' Metric.closedBall 0 R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hcompact
  have hmem (n : ℕ) :
      toWeakSpace ℝ (Lp ℝ 2 μ) (v n) ∈
        (toWeakSpace ℝ (Lp ℝ 2 μ)) '' Metric.closedBall 0 R := by
    refine ⟨v n, ?_, rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using hv n
  obtain ⟨z, hz, ns, hns, hweak⟩ := hseq.subseq_of_frequently_in
    ((Filter.Eventually.of_forall hmem).frequently)
  rcases hz with ⟨vLimit, _, hzeq⟩
  have hseqfun : (fun n => toWeakSpace ℝ (Lp ℝ 2 μ) (v n)) ∘ ns =
      fun n => toWeakSpace ℝ (Lp ℝ 2 μ) (v (ns n)) := by
    rfl
  rw [hseqfun] at hweak
  refine ⟨ns, hns, vLimit, ?_⟩
  simpa only [hzeq] using hweak

private theorem lionsRep_gibbsLeVolume {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) : gibbs U ε ≤ volume := by
  change volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-ham U x / ε))) ≤ volume
  calc
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-ham U x / ε))) ≤
        volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ ham U x := by
        dsimp [ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ ham U x / ε := div_nonneg hham hε.le
      have hneg : -ham U x / ε = -(ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
      exact withDensity_one

private theorem lionsRep_phaseGaussianIntegrable {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem lionsRep_hamContinuous {d : ℕ} (U : Pos d → ℝ)
    (hLip : LocallyLipschitz U) : Continuous (ham U) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (fun x : Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    fun_prop
  unfold ham
  fun_prop

private theorem lionsRep_gibbsFinite {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (_hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) : IsFiniteMeasure (gibbs U ε) := by
  rcases hConf with ⟨c, C, hc, hC, hboundU⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : Phase d) : a * ‖x‖ ^ 2 - C ≤ ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [Phase.q, Phase.p] using (WithLp.prod_norm_sq_eq_of_L2 x)
    rw [hnorm]
    dsimp [ham, a]
    nlinarith [hboundU x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian :
      Integrable (fun x : Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    lionsRep_phaseGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable
      (fun x : Phase d => gibbsDensity U ε x) := by
    have hcont : Continuous (fun x : Phase d => gibbsDensity U ε x) := by
      unfold gibbsDensity
      exact Real.continuous_exp.comp ((lionsRep_hamContinuous U hLip).neg.div_const ε)
    exact hcont.aestronglyMeasurable
  have hIntegrable : Integrable (fun x : Phase d => gibbsDensity U ε x) := by
    refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
    change |Real.exp (-ham U x / ε)| ≤ _
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    have hquot := div_le_div_of_nonneg_right (hhamLower x) hε.le
    have hexp : -ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
      calc
        -ham U x / ε = -(ham U x / ε) := by ring
        _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
        _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
    calc
      Real.exp (-ham U x / ε) ≤
          Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]
  have hmass : gibbsTotalMass U ε < ⊤ := by
    rw [show gibbsTotalMass U ε =
      ∫⁻ x : Phase d, ENNReal.ofReal (gibbsDensity U ε x) by
        simp [gibbsTotalMass, gibbs, gibbsDensity]]
    exact hIntegrable.lintegral_lt_top
  refine ⟨?_⟩
  simpa [gibbsTotalMass] using hmass

private theorem lionsRep_testMemLp {d : ℕ} (U : Pos d → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (φ : Phase d → ℝ)
    (hφ : IsPhaseTest φ) : MemLp φ 2 (gibbs U ε) := by
  letI cauchyRepTestGibbsFinite : IsFiniteMeasure (gibbs U ε) :=
    lionsRep_gibbsFinite U ε hε hLip hU0 hConf
  have hcompact : IsCompact (tsupport φ) := hφ.2.isCompact
  obtain ⟨B, hB⟩ := hcompact.bddAbove_image
    (f := fun x : Phase d => ‖φ x‖) hφ.1.continuous.continuousOn.norm
  let C : ℝ := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hbound : ∀ x, ‖φ x‖ ≤ C := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · exact (hB ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp [C]
  apply MemLp.of_bound hφ.1.continuous.aestronglyMeasurable C
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using hbound x

private theorem lionsRep_normBound {d : ℕ} (μ : Measure (Phase d))
    [IsFiniteMeasure μ] (f : Phase d → ℝ) (hf : MemLp f 2 μ)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ᵐ x ∂μ, |f x| ≤ C)
    (hconst : MemLp (fun _ : Phase d => C) 2 μ) :
    ‖hf.toLp f‖ ≤ ‖hconst.toLp (fun _ : Phase d => C)‖ := by
  have hnorm : eLpNorm f 2 μ ≤ eLpNorm (fun _ : Phase d => C) 2 μ := by
    apply eLpNorm_mono_ae hf.aestronglyMeasurable
    filter_upwards [hbound] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hC] using hx
  have hnorm' : eLpNorm ((hf.toLp f : Lp ℝ 2 μ) : Phase d → ℝ) 2 μ ≤
      eLpNorm ((hconst.toLp (fun _ : Phase d => C) : Lp ℝ 2 μ) : Phase d → ℝ) 2 μ := by
    rw [eLpNorm_congr_ae hf.coeFn_toLp, eLpNorm_congr_ae hconst.coeFn_toLp]
    exact hnorm
  rw [Lp.norm_def, Lp.norm_def]
  have hfinite : eLpNorm
      ((hconst.toLp (fun _ : Phase d => C) : Lp ℝ 2 μ) : Phase d → ℝ) 2 μ < ⊤ :=
    (Lp.memLp (hconst.toLp (fun _ : Phase d => C))).eLpNorm_lt_top
  exact ENNReal.toReal_mono
    (ne_of_lt hfinite) hnorm'

private theorem lionsRep_lpNormBound {d : ℕ} (μ : Measure (Phase d))
    [IsFiniteMeasure μ] (v : Lp ℝ 2 μ) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ᵐ x ∂μ, |v x| ≤ C)
    (hconst : MemLp (fun _ : Phase d => C) 2 μ) :
    ‖v‖ ≤ ‖hconst.toLp (fun _ : Phase d => C)‖ := by
  have hnorm : eLpNorm (fun x => v x) 2 μ ≤
      eLpNorm (fun _ : Phase d => C) 2 μ := by
    apply eLpNorm_mono_ae (Lp.memLp v).aestronglyMeasurable
    filter_upwards [hbound] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hC] using hx
  have hnorm' :
      eLpNorm (fun x => v x) 2 μ ≤
        eLpNorm (fun x => (hconst.toLp (fun _ : Phase d => C)) x) 2 μ := by
    rw [eLpNorm_congr_ae hconst.coeFn_toLp]
    exact hnorm
  rw [Lp.norm_def, Lp.norm_def]
  have hfinite : eLpNorm
      (fun x => (hconst.toLp (fun _ : Phase d => C)) x) 2 μ < ⊤ := by
    rw [eLpNorm_congr_ae hconst.coeFn_toLp]
    exact hconst.eLpNorm_lt_top
  exact ENNReal.toReal_mono (ne_of_lt hfinite) hnorm'

private theorem lionsRep_existsNear {T : ℝ} (hT : 0 < T) (S₀ : Set ℝ)
    (_hSsub : S₀ ⊆ Ioo 0 T) (hSfull : (volume.restrict (Ioo 0 T)) S₀ᶜ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) {η : ℝ} (hη : 0 < η) :
    ∃ s ∈ S₀, |s - t| < η := by
  let δ : ℝ := min (η / 2) (T / 2)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  let a : ℝ := max 0 (t - δ)
  let b : ℝ := min T (t + δ)
  have hab : a < b := by
    dsimp [a, b]
    apply max_lt_iff.mpr
    constructor
    · exact lt_min_iff.mpr ⟨hT, by linarith [ht.1, hδ]⟩
    · exact lt_min_iff.mpr ⟨by linarith [ht.2, hδ], by linarith [hδ]⟩
  have hJsubset : Ioo a b ⊆ Ioo 0 T := by
    intro x hx
    constructor
    · have ha : 0 ≤ a := le_max_left _ _
      linarith [hx.1]
    · have hb : b ≤ T := min_le_left _ _
      linarith [hx.2]
  have hdist : ∀ x ∈ Ioo a b, |x - t| < η := by
    intro x hx
    rcases hx with ⟨hax, hxb⟩
    have ha : t - δ ≤ a := le_max_right _ _
    have hb : b ≤ t + δ := min_le_right _ _
    have hdt : δ ≤ η / 2 := min_le_left _ _
    have hleft : -η < x - t := by linarith [hax, ha, hdt, hη]
    have hright : x - t < η := by linarith [hxb, hb, hdt, hη]
    exact abs_lt.mpr ⟨hleft, hright⟩
  by_contra h
  have hdisj : Ioo a b ⊆ S₀ᶜ := by
    intro s hs hsS
    exact h ⟨s, hsS, hdist s hs⟩
  have hmeasure : (volume.restrict (Ioo 0 T)) (Ioo a b) = volume (Ioo a b) := by
    rw [Measure.restrict_apply (measurableSet_Ioo : MeasurableSet (Ioo a b))]
    congr 1
    ext x
    simp only [mem_inter_iff]
    constructor
    · exact fun hx => hx.1
    · intro hx
      exact ⟨hx, hJsubset hx⟩
  have hpos : 0 < volume (Ioo a b) :=
    (Measure.measure_Ioo_pos (μ := volume)).2 hab
  have hle : (volume.restrict (Ioo 0 T)) (Ioo a b) ≤
      (volume.restrict (Ioo 0 T)) S₀ᶜ := measure_mono hdisj
  rw [hSfull, hmeasure] at hle
  exact (not_le_of_gt hpos) hle

private theorem lionsRep_goodSequence {T : ℝ} (hT : 0 < T) (S₀ : Set ℝ)
    (hSsub : S₀ ⊆ Ioo 0 T) (hSfull : (volume.restrict (Ioo 0 T)) S₀ᶜ = 0)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ s : ℕ → ℝ, (∀ n, s n ∈ S₀) ∧ Tendsto s atTop (𝓝 t) := by
  have hclosure : t ∈ closure S₀ := by
    rw [Metric.mem_closure_iff]
    intro η hη
    obtain ⟨s, hs, hdist⟩ := lionsRep_existsNear hT S₀ hSsub hSfull ht hη
    exact ⟨s, hs, by simpa [Real.dist_eq, abs_sub_comm] using hdist⟩
  obtain ⟨s, hs, hst⟩ := mem_closure_iff_seq_limit.mp hclosure
  exact ⟨s, hs, hst⟩

private theorem lionsRep_atTime {d : ℕ} (U : Pos d → ℝ)
    (ε T : ℝ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ)
    (M S : ℝ) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (D : Set (Phase d → ℝ)) (hDtests : ∀ φ ∈ D, IsPhaseTest φ)
    (_hDdense : ∀ ψ : Lp ℝ 2 (gibbs U ε), ∀ η : ℝ, 0 < η →
      ∃ φ ∈ D, eLpNorm (fun x => ψ x - φ x) 2 (gibbs U ε) < ENNReal.ofReal η)
    (m : (Phase d → ℝ) → ℝ → ℝ) (S₀ : Set ℝ)
    (hSsub : S₀ ⊆ Ioo 0 T) (hSfull : (volume.restrict (Ioo 0 T)) S₀ᶜ = 0)
    (hSactual : ∀ t ∈ S₀, MemLp (u t) 2 (gibbs U ε))
    (hpairLip : ∀ φ, φ ∈ D → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |m φ x - m φ y| ≤ L * |x-y|)
    (hpair : ∀ t, t ∈ S₀ → ∀ φ, φ ∈ D →
      m φ t = ∫ x, u t x * φ x ∂gibbs U ε)
    (hSbound : ∀ t, t ∈ S₀ → ∀ᵐ x ∂gibbs U ε, |u t x| ≤ M + t * S)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∃ v : Lp ℝ 2 (gibbs U ε),
      (∀ᵐ x ∂gibbs U ε, |v x| ≤ M + t * S) ∧
      ∀ φ, φ ∈ D → ∫ x, v x * φ x ∂gibbs U ε = m φ t := by
  let μ : Measure (Phase d) := gibbs U ε
  have hμfinite : IsFiniteMeasure μ := by
    simpa [μ] using lionsRep_gibbsFinite U ε hε hLip hU0 hConf
  letI cauchyRepAtTimeFinite : IsFiniteMeasure μ := hμfinite
  letI cauchyRepAtTimeInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace
  obtain ⟨s, hs, hst⟩ := lionsRep_goodSequence hT S₀ hSsub hSfull ht
  let w : ℕ → Lp ℝ 2 μ := fun n => (hSactual (s n) (hs n)).toLp (u (s n))
  let C : ℝ := M + T * S
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hconst : MemLp (fun _ : Phase d => C) 2 μ := by
    apply MemLp.of_bound aestronglyMeasurable_const C
    filter_upwards with x
    simp [Real.norm_eq_abs, abs_of_nonneg hC]
  have hpointBound (n : ℕ) : ∀ᵐ x ∂μ, |u (s n) x| ≤ C := by
    have hbound := hSbound (s n) (hs n)
    have htime := hSsub (hs n)
    have hle : M + s n * S ≤ C := by
      dsimp [C]
      nlinarith [hS, htime.2]
    filter_upwards [hbound] with x hx
    exact hx.trans hle
  have hnorm (n : ℕ) : ‖w n‖ ≤ ‖hconst.toLp (fun _ : Phase d => C)‖ := by
    exact lionsRep_normBound μ (u (s n)) (hSactual (s n) (hs n)) C hC
      (hpointBound n) hconst
  obtain ⟨ns, hns, vLimit, hweak⟩ := lionsRep_weakSubsequence μ w
    ‖hconst.toLp (fun _ : Phase d => C)‖ (norm_nonneg _) hnorm
  have hsns : Tendsto (fun n => s (ns n)) atTop (𝓝 t) := hst.comp hns.tendsto_atTop
  have hCt : 0 ≤ M + t * S := add_nonneg hM (mul_nonneg ht.1 hS)
  have hbox (k : ℕ) : vLimit ∈ lionsRepBox μ (M + t * S + 1 / (k + 1)) := by
    let Ck : ℝ := M + t * S + 1 / (k + 1)
    have hCk : 0 ≤ Ck := by dsimp [Ck]; positivity
    have hboundTendsto : Tendsto (fun n => M + s (ns n) * S) atTop
        (𝓝 (M + t * S)) := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        tendsto_const_nhds.add (hsns.mul_const S)
    have hevent : ∀ᶠ n in atTop, M + s (ns n) * S ≤ Ck := by
      have hlt : M + t * S < Ck := by
        dsimp [Ck]
        have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hfrac : 0 < (1 : ℝ) / ((k : ℝ) + 1) := one_div_pos.mpr hden
        linarith
      exact (hboundTendsto.eventually (Iio_mem_nhds hlt)).mono fun _ hx => hx.le
    have hseqBox : ∀ᶠ n in atTop, w (ns n) ∈ lionsRepBox μ Ck := by
      filter_upwards [hevent] with n hn
      change ∀ᵐ x ∂μ, |w (ns n) x| ≤ Ck
      have hsource := hSbound (s (ns n)) (hs (ns n))
      have hrep := (hSactual (s (ns n)) (hs (ns n))).coeFn_toLp
      filter_upwards [hsource, hrep] with x hsource hrep
      rw [hrep]
      exact hsource.trans hn
    have hweakSeq : ∀ᶠ n in atTop,
        toWeakSpace ℝ (Lp ℝ 2 μ) (w (ns n)) ∈
          (toWeakSpace ℝ (Lp ℝ 2 μ)) '' lionsRepBox μ Ck :=
      hseqBox.mono fun n hn => ⟨w (ns n), hn, rfl⟩
    have hclosed := lionsRepBox_weakClosed μ Ck hCk
    have hmem := hclosed.mem_of_tendsto hweak hweakSeq
    rcases hmem with ⟨v, hv, hEq⟩
    have hvEq : v = vLimit := (toWeakSpace ℝ (Lp ℝ 2 μ)).injective hEq
    subst v
    exact hv
  have hboxAll : ∀ᵐ x ∂μ, ∀ k : ℕ,
      |vLimit x| ≤ M + t * S + 1 / (k + 1) :=
    ae_all_iff.2 fun k => hbox k
  have hlimitBound : ∀ᵐ x ∂μ, |vLimit x| ≤ M + t * S := by
    filter_upwards [hboxAll] with x hx
    have herror : Tendsto (fun k : ℕ => (1 : ℝ) / (k + 1)) atTop (𝓝 0) := by
      simpa only [Nat.cast_add, Nat.cast_one] using tendsto_one_div_add_atTop_nhds_zero_nat
    have hboundTendsto : Tendsto (fun k : ℕ => M + t * S + 1 / (k + 1))
        atTop (𝓝 (M + t * S)) := by
      simpa using tendsto_const_nhds.add herror
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds hboundTendsto hx
  refine ⟨vLimit, hlimitBound, ?_⟩
  intro φ hφD
  let φMem : MemLp φ 2 μ := lionsRep_testMemLp U ε hε hLip hU0 hConf φ
    (hDtests φ hφD)
  let φLp : Lp ℝ 2 μ := φMem.toLp φ
  rcases hpairLip φ hφD with ⟨L, hL, hLipφ⟩
  let L' : NNReal := ⟨L, hL⟩
  have hLipschitz : LipschitzOnWith L' (m φ) (Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    change dist (m φ x) (m φ y) ≤ L * dist x y
    simpa [Real.dist_eq] using hLipφ x hx y hy
  have hsIcc : ∀ᶠ n in atTop, s n ∈ Icc 0 T := by
    filter_upwards with n
    rcases hSsub (hs n) with ⟨hlo, hhi⟩
    exact ⟨le_of_lt hlo, le_of_lt hhi⟩
  have hsWithin : Tendsto s atTop (𝓝[Icc 0 T] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hst, hsIcc⟩
  have hscalar : Tendsto (fun n => m φ (s n)) atTop (𝓝 (m φ t)) :=
    (hLipschitz.continuousOn.continuousWithinAt ht).tendsto.comp hsWithin
  have hinnerIntegral (z : Lp ℝ 2 μ) :
      inner ℝ φLp z = ∫ x, z x * φ x ∂μ := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [φMem.coeFn_toLp] with x hx
    simp [φLp, hx, mul_comm]
  have hpairSeq (n : ℕ) :
      ∫ x, w (ns n) x * φ x ∂μ = m φ (s (ns n)) := by
    have hrep := (hSactual (s (ns n)) (hs (ns n))).coeFn_toLp
    have hint : ∫ x, w (ns n) x * φ x ∂μ =
        ∫ x, u (s (ns n)) x * φ x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      rw [hx]
    rw [hint]
    exact (hpair (s (ns n)) (hs (ns n)) φ hφD).symm
  have hEval :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak)
      (InnerProductSpace.toDual ℝ (Lp ℝ 2 μ) φLp)
  have hinnerTendsto : Tendsto (fun n => inner ℝ φLp (w (ns n))) atTop
      (𝓝 (inner ℝ φLp vLimit)) := by
    simpa only [InnerProductSpace.toDual_apply_apply] using hEval
  have hseqPair : Tendsto (fun n => m φ (s (ns n))) atTop
      (𝓝 (inner ℝ φLp vLimit)) := by
    convert hinnerTendsto using 1
    funext n
    rw [hinnerIntegral, hpairSeq]
  have hvalue : inner ℝ φLp vLimit = m φ t := tendsto_nhds_unique hseqPair
    (hscalar.comp hns.tendsto_atTop)
  rw [← hinnerIntegral vLimit, hvalue]

private theorem lionsRep_denseLimit {d : ℕ} (μ : Measure (Phase d))
    (D : Set (Phase d → ℝ))
    (hDdense : ∀ ψ : Lp ℝ 2 μ, ∀ η : ℝ, 0 < η →
      ∃ φ ∈ D, eLpNorm (fun x => ψ x - φ x) 2 μ < ENNReal.ofReal η)
    (hDmem : ∀ φ, φ ∈ D → MemLp φ 2 μ)
    (a : ℕ → Lp ℝ 2 μ) (v : Lp ℝ 2 μ) (R : ℝ) (hR : 0 ≤ R)
    (ha : ∀ n, ‖a n‖ ≤ R) (hv : ‖v‖ ≤ R)
    (hpair : ∀ φ, ∀ hφ : φ ∈ D,
      Tendsto (fun n => inner ℝ (a n) ((hDmem φ hφ).toLp φ)) atTop
        (𝓝 (inner ℝ v ((hDmem φ hφ).toLp φ))))
    (ψ : Lp ℝ 2 μ) :
    Tendsto (fun n => inner ℝ (a n) ψ) atTop (𝓝 (inner ℝ v ψ)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ : ℝ := ε / (16 * (R + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨φ, hφD, happrox⟩ := hDdense ψ δ hδ
  let φLp := (hDmem φ hφD).toLp φ
  have hcoerce : (fun x => (ψ - φLp) x) =ᵐ[μ] (fun x => ψ x - φ x) := by
    filter_upwards [Lp.coeFn_sub ψ φLp, (hDmem φ hφD).coeFn_toLp] with x hsub hφ
    have hφ' : φLp x = φ x := by simpa [φLp] using hφ
    calc
      (ψ - φLp) x = ψ x - φLp x := by simpa only [Pi.sub_apply] using hsub
      _ = ψ x - φ x := by rw [hφ']
  have hnormApprox : ‖ψ - φLp‖ < δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hcoerce]
    exact ENNReal.toReal_lt_of_lt_ofReal happrox
  have hscalar := (hpair φ hφD)
  have hscalarEvent : ∀ᶠ n in atTop,
      |inner ℝ (a n) φLp - inner ℝ v φLp| < ε / 2 := by
    have hball : Metric.ball (inner ℝ v φLp) (ε / 2) ∈ 𝓝 (inner ℝ v φLp) :=
      Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hscalar.eventually hball] with n hn
    simpa [Real.dist_eq] using hn
  filter_upwards [hscalarEvent] with n hnear
  have hidentity : inner ℝ (a n) ψ - inner ℝ v ψ =
      inner ℝ (a n) (ψ - φLp) +
        (inner ℝ (a n) φLp - inner ℝ v φLp) + inner ℝ v (φLp - ψ) := by
    simp only [inner_sub_right]
    ring
  have habs : |inner ℝ (a n) ψ - inner ℝ v ψ| ≤
      |inner ℝ (a n) (ψ - φLp)| +
        |inner ℝ (a n) φLp - inner ℝ v φLp| +
        |inner ℝ v (φLp - ψ)| := by
    rw [hidentity]
    calc
      |inner ℝ (a n) (ψ - φLp) +
          (inner ℝ (a n) φLp - inner ℝ v φLp) + inner ℝ v (φLp - ψ)| ≤
          |inner ℝ (a n) (ψ - φLp) +
            (inner ℝ (a n) φLp - inner ℝ v φLp)| +
            |inner ℝ v (φLp - ψ)| := abs_add_le _ _
      _ ≤ |inner ℝ (a n) (ψ - φLp)| +
            |inner ℝ (a n) φLp - inner ℝ v φLp| +
            |inner ℝ v (φLp - ψ)| := by
        have h := abs_add_le (inner ℝ (a n) (ψ - φLp))
          (inner ℝ (a n) φLp - inner ℝ v φLp)
        linarith
  have hfirst : |inner ℝ (a n) (ψ - φLp)| ≤ R * δ := by
    calc
      |inner ℝ (a n) (ψ - φLp)| ≤ ‖a n‖ * ‖ψ - φLp‖ := abs_real_inner_le_norm _ _
      _ ≤ R * δ := mul_le_mul (ha n) hnormApprox.le (norm_nonneg _) hR
  have hlast : |inner ℝ v (φLp - ψ)| ≤ R * δ := by
    calc
      |inner ℝ v (φLp - ψ)| ≤ ‖v‖ * ‖φLp - ψ‖ := abs_real_inner_le_norm _ _
      _ ≤ R * δ := by
        rw [norm_sub_rev]
        exact mul_le_mul hv hnormApprox.le (norm_nonneg _) hR
  have hRratio : R / (R + 1) ≤ 1 := by
    have hden : 0 < R + 1 := by linarith
    rw [div_le_iff₀ hden]
    nlinarith [hR]
  have hRδ : R * δ ≤ ε / 16 := by
    dsimp [δ]
    have hfactor : R / (16 * (R + 1)) ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [hR]
    calc
      R * (ε / (16 * (R + 1))) = ε * (R / (16 * (R + 1))) := by ring
      _ ≤ ε * (1 / 16) := mul_le_mul_of_nonneg_left hfactor hε.le
      _ = ε / 16 := by ring
  have hfinal : |inner ℝ (a n) ψ - inner ℝ v ψ| < ε := calc
    |inner ℝ (a n) ψ - inner ℝ v ψ| ≤
        |inner ℝ (a n) (ψ - φLp)| +
          |inner ℝ (a n) φLp - inner ℝ v φLp| +
          |inner ℝ v (φLp - ψ)| := habs
    _ < ε := by nlinarith [hfirst, hlast, hnear, hRδ, hε]
  simpa [Real.dist_eq] using hfinal

private theorem lionsRep_eqOfDensePairings {d : ℕ} (μ : Measure (Phase d))
    (D : Set (Phase d → ℝ))
    (hDdense : ∀ ψ : Lp ℝ 2 μ, ∀ η : ℝ, 0 < η →
      ∃ φ ∈ D, eLpNorm (fun x => ψ x - φ x) 2 μ < ENNReal.ofReal η)
    (hDmem : ∀ φ, φ ∈ D → MemLp φ 2 μ)
    (a b : Lp ℝ 2 μ)
    (hpair : ∀ φ, ∀ hφ : φ ∈ D,
      inner ℝ a ((hDmem φ hφ).toLp φ) = inner ℝ b ((hDmem φ hφ).toLp φ)) :
    a = b := by
  let R : ℝ := max ‖a‖ ‖b‖
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have ha (n : ℕ) : ‖(fun _ : ℕ => a) n‖ ≤ R := by
    dsimp [R]
    exact le_max_left _ _
  have hb : ‖b‖ ≤ R := by dsimp [R]; exact le_max_right _ _
  have htest (φ : Phase d → ℝ) (hφ : φ ∈ D) :
      Tendsto (fun _ : ℕ => inner ℝ a ((hDmem φ hφ).toLp φ)) atTop
        (𝓝 (inner ℝ b ((hDmem φ hφ).toLp φ))) := by
    have heq := hpair φ hφ
    rw [heq]
    exact tendsto_const_nhds
  have hweak := lionsRep_denseLimit μ D hDdense hDmem (fun _ => a) b R hR ha hb
    htest (a - b)
  have hEq : inner ℝ a (a - b) = inner ℝ b (a - b) :=
    tendsto_nhds_unique tendsto_const_nhds hweak
  have hEq' : inner ℝ a a - inner ℝ a b = inner ℝ a b - inner ℝ b b := by
    simpa [inner_sub_right, real_inner_comm] using hEq
  have hzero : inner ℝ (a - b) (a - b) = 0 := by
    calc
      inner ℝ (a - b) (a - b) =
          inner ℝ a a - inner ℝ b a - (inner ℝ a b - inner ℝ b b) := by
        simp only [inner_sub_left, inner_sub_right]
      _ = 0 := by rw [real_inner_comm a b]; linarith [hEq']
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

private theorem lionsRep_denseContinuous {d : ℕ} (μ : Measure (Phase d))
    (D : Set (Phase d → ℝ))
    (hDdense : ∀ ψ : Lp ℝ 2 μ, ∀ η : ℝ, 0 < η →
      ∃ φ ∈ D, eLpNorm (fun x => ψ x - φ x) 2 μ < ENNReal.ofReal η)
    (hDmem : ∀ φ, φ ∈ D → MemLp φ 2 μ)
    (T R : ℝ) (v : ℝ → Lp ℝ 2 μ) (hR : 0 ≤ R)
    (hbound : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ R)
    (hpair : ∀ φ, ∀ hφ : φ ∈ D,
      ContinuousOn (fun t => inner ℝ (v t) ((hDmem φ hφ).toLp φ)) (Icc 0 T))
    (ψ : Lp ℝ 2 μ) :
    ContinuousOn (fun t => inner ℝ (v t) ψ) (Icc 0 T) := by
  apply Metric.continuousOn_iff.mpr
  intro b hb ε hε
  let δ : ℝ := ε / (8 * (R + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨φ, hφD, happrox⟩ := hDdense ψ δ hδ
  let φLp := (hDmem φ hφD).toLp φ
  have hcoerce : (fun x => (ψ - φLp) x) =ᵐ[μ] (fun x => ψ x - φ x) := by
    filter_upwards [Lp.coeFn_sub ψ φLp, (hDmem φ hφD).coeFn_toLp] with x hsub hφ
    have hφ' : φLp x = φ x := by simpa [φLp] using hφ
    calc
      (ψ - φLp) x = ψ x - φLp x := by simpa only [Pi.sub_apply] using hsub
      _ = ψ x - φ x := by rw [hφ']
  have hnormApprox : ‖ψ - φLp‖ < δ := by
    rw [Lp.norm_def, eLpNorm_congr_ae hcoerce]
    exact ENNReal.toReal_lt_of_lt_ofReal happrox
  obtain ⟨η, hη, hnear⟩ := (Metric.continuousOn_iff.mp (hpair φ hφD) b hb
    (ε / 2) (by positivity))
  refine ⟨min η 1, lt_min hη (by norm_num), ?_⟩
  intro t ht hdist
  have hmid : |inner ℝ (v t) φLp - inner ℝ (v b) φLp| < ε / 2 := by
    have h := hnear t ht (lt_of_lt_of_le hdist (min_le_left _ _))
    simpa [Real.dist_eq] using h
  have hfirst : |inner ℝ (v t) (ψ - φLp)| ≤ R * δ := by
    calc
      |inner ℝ (v t) (ψ - φLp)| ≤ ‖v t‖ * ‖ψ - φLp‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ R * δ := mul_le_mul (hbound t ht) hnormApprox.le (norm_nonneg _) hR
  have hlast : |inner ℝ (v b) (φLp - ψ)| ≤ R * δ := by
    calc
      |inner ℝ (v b) (φLp - ψ)| ≤ ‖v b‖ * ‖φLp - ψ‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ R * δ := by
        rw [norm_sub_rev]
        exact mul_le_mul (hbound b hb) hnormApprox.le (norm_nonneg _) hR
  have hfactor : R / (8 * (R + 1)) ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hR]
  have hRδ : R * δ ≤ ε / 8 := by
    dsimp [δ]
    calc
      R * (ε / (8 * (R + 1))) = ε * (R / (8 * (R + 1))) := by ring
      _ ≤ ε * (1 / 8) := mul_le_mul_of_nonneg_left hfactor hε.le
      _ = ε / 8 := by ring
  have hidentity : inner ℝ (v t) ψ - inner ℝ (v b) ψ =
      inner ℝ (v t) (ψ - φLp) +
        (inner ℝ (v t) φLp - inner ℝ (v b) φLp) +
        inner ℝ (v b) (φLp - ψ) := by
    simp only [inner_sub_right]
    ring
  have habs : |inner ℝ (v t) ψ - inner ℝ (v b) ψ| ≤
      |inner ℝ (v t) (ψ - φLp)| +
        |inner ℝ (v t) φLp - inner ℝ (v b) φLp| +
        |inner ℝ (v b) (φLp - ψ)| := by
    rw [hidentity]
    calc
      |inner ℝ (v t) (ψ - φLp) +
          (inner ℝ (v t) φLp - inner ℝ (v b) φLp) +
          inner ℝ (v b) (φLp - ψ)| ≤
          |inner ℝ (v t) (ψ - φLp) +
            (inner ℝ (v t) φLp - inner ℝ (v b) φLp)| +
            |inner ℝ (v b) (φLp - ψ)| := abs_add_le _ _
      _ ≤ _ := by
        have h := abs_add_le (inner ℝ (v t) (ψ - φLp))
          (inner ℝ (v t) φLp - inner ℝ (v b) φLp)
        linarith
  have hfinal : |inner ℝ (v t) ψ - inner ℝ (v b) ψ| < ε := by
    calc
      |inner ℝ (v t) ψ - inner ℝ (v b) ψ| ≤ _ := habs
      _ < ε := by nlinarith [hfirst, hlast, hmid, hRδ, hε]
  simpa [Real.dist_eq] using hfinal

private theorem lionsRep_innerTest {d : ℕ} (μ : Measure (Phase d))
    (a : Lp ℝ 2 μ) (φ : Phase d → ℝ) (hφ : MemLp φ 2 μ) :
    inner ℝ a (hφ.toLp φ) = ∫ x, a x * φ x ∂μ := by
  rw [real_inner_comm, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp] with x hx
  simp [hx, mul_comm]

private theorem lionsRep_innerPairing {d : ℕ} (μ : Measure (Phase d))
    (a ψ : Lp ℝ 2 μ) :
    inner ℝ a ψ = ∫ x, ψ x * a x ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  simp [mul_comm]

/-- The all time weak representative step in the proof of the weakly continuous representative with
strong initial trace. -/
theorem lionsAllTimeWeakRepresentative {d : ℕ} (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u)
    (M S : ℝ) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hbound : ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      |u z.1 z.2| ≤ M + z.1 * S)
    (D : Set (Phase d → ℝ)) (hDcountable : D.Countable)
    (hDtests : ∀ φ ∈ D, GKEK.IsPhaseTest φ)
    (hDdense : ∀ ψ : Lp ℝ 2 (gibbs U ε), ∀ (η : ℝ), 0 < η →
      ∃ φ ∈ D, eLpNorm (fun x => ψ x - φ x) 2 (gibbs U ε) < ENNReal.ofReal η)
    (m : (Phase d → ℝ) → ℝ → ℝ) (S₀ : Set ℝ)
    (hSsub : S₀ ⊆ Ioo 0 T)
    (hSfull : (volume.restrict (Ioo 0 T)) S₀ᶜ = 0)
    (hSactual : ∀ t ∈ S₀, MemLp (u t) 2 (gibbs U ε))
    (hpairLip : ∀ (φ : Phase d → ℝ), φ ∈ D → ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, |m φ x - m φ y| ≤ L * |x-y|)
    (hpair0 : ∀ (φ : Phase d → ℝ), φ ∈ D →
      m φ (0 : ℝ) = ∫ x, f x * φ x ∂gibbs U ε)
    (hpair : ∀ t : ℝ, t ∈ S₀ → ∀ (φ : Phase d → ℝ), φ ∈ D →
      m φ t = ∫ x, u t x * φ x ∂gibbs U ε)
    (hSbound : ∀ t : ℝ, t ∈ S₀ →
      ∀ᵐ x ∂gibbs U ε, |u t x| ≤ M + t * S) :
    ∃ uRep : ℝ → Phase d → ℝ,
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uRep z.1 z.2 = u z.1 z.2) ∧
      uRep 0 =ᵐ[gibbs U ε] f ∧
      (∀ t, t ∈ Icc 0 T → MemLp (uRep t) 2 (gibbs U ε)) ∧
      (∀ ψ : Lp ℝ 2 (gibbs U ε),
        ContinuousOn (fun t : ℝ => ∫ x, ψ x * uRep t x ∂gibbs U ε) (Icc 0 T)) ∧
      (∀ t, t ∈ Icc 0 T → ∀ seq : ℕ → ℝ, (∀ n, seq n ∈ S₀) →
        Tendsto seq atTop (𝓝 t) → ∀ ψ : Lp ℝ 2 (gibbs U ε),
          Tendsto (fun n => ∫ x, ψ x * u (seq n) x ∂gibbs U ε) atTop
            (𝓝 (∫ x, ψ x * uRep t x ∂gibbs U ε))) ∧
      (∀ t ∈ Icc 0 T, ∀ᵐ x ∂gibbs U ε, |uRep t x| ≤ M + t * S) ∧
      ∀ t ∈ S₀, uRep t =ᵐ[gibbs U ε] u t := by
  classical
  have _unusedGammaPos := hγ
  have _unusedWeakForm := hweak
  have _unusedStripBound := hbound
  have _unusedTestCountability := hDcountable
  let μ : Measure (Phase d) := gibbs U ε
  letI cauchyRepMainFinite : IsFiniteMeasure μ := by
    simpa [μ] using lionsRep_gibbsFinite U ε hε hLip hU0 hConf
  letI cauchyRepMainInner : InnerProductSpace ℝ (Lp ℝ 2 μ) :=
    MeasureTheory.L2.innerProductSpace
  let C : ℝ := M + T * S
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hconst : MemLp (fun _ : Phase d => C) 2 μ := by
    apply MemLp.of_bound aestronglyMeasurable_const C
    filter_upwards with x
    simp [Real.norm_eq_abs, abs_of_nonneg hC]
  let constLp : Lp ℝ 2 μ := hconst.toLp (fun _ : Phase d => C)
  let vtime : ∀ t : ℝ, t ∈ Icc 0 T → Lp ℝ 2 μ := fun t ht =>
    Classical.choose (lionsRep_atTime U ε T hε hT hLip hU0 hConf u M S hM hS
      D hDtests hDdense m S₀ hSsub hSfull hSactual hpairLip hpair hSbound ht)
  have hvtimeData (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∀ᵐ x ∂μ, |vtime t ht x| ≤ M + t * S) ∧
        ∀ φ, φ ∈ D → ∫ x, vtime t ht x * φ x ∂μ = m φ t := by
    simpa [vtime] using Classical.choose_spec (lionsRep_atTime U ε T hε hT hLip hU0
      hConf u M S hM hS D hDtests hDdense m S₀ hSsub hSfull hSactual hpairLip hpair
      hSbound ht)
  let rtime : ∀ t : ℝ, t ∈ Icc 0 T → Lp ℝ 2 μ := fun t ht =>
    if hs : t ∈ S₀ then (hSactual t hs).toLp (u t) else vtime t ht
  let uRep : ℝ → Phase d → ℝ := fun t x =>
    if ht : t ∈ Icc 0 T then
      if hs : t ∈ S₀ then u t x else vtime t ht x
    else 0
  have hrtimeBound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖rtime t ht‖ ≤ ‖constLp‖ := by
    by_cases hs : t ∈ S₀
    · have htime := hSsub hs
      have hle : M + t * S ≤ C := by
        dsimp [C]
        nlinarith [hS, htime.2]
      have hbound : ∀ᵐ x ∂μ, |u t x| ≤ C := by
        filter_upwards [hSbound t hs] with x hx
        exact hx.trans hle
      simpa [rtime, hs, constLp] using
        lionsRep_normBound μ (u t) (hSactual t hs) C hC hbound hconst
    · have hbound : ∀ᵐ x ∂μ, |vtime t ht x| ≤ C := by
        have h := (hvtimeData t ht).1
        have hle : M + t * S ≤ C := by
          dsimp [C]
          nlinarith [hS, ht.2]
        filter_upwards [h] with x hx
        exact hx.trans hle
      simpa [rtime, hs, constLp] using
        lionsRep_lpNormBound μ (vtime t ht) C hC hbound hconst
  have hrtimeAe (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x => uRep t x) =ᵐ[μ] fun x => rtime t ht x := by
    by_cases hs : t ∈ S₀
    · filter_upwards [(hSactual t hs).coeFn_toLp] with x hx
      simp only [uRep, dite_eq_left ht, dite_eq_left hs,
        rtime]
      exact hx.symm
    · filter_upwards with x
      simp only [uRep, dite_eq_left ht, dite_eq_right hs,
        rtime]
  have hrtimePair (t : ℝ) (ht : t ∈ Icc 0 T) (φ : Phase d → ℝ)
      (hφ : φ ∈ D) : inner ℝ (rtime t ht) ((lionsRep_testMemLp U ε hε hLip hU0
        hConf φ (hDtests φ hφ)).toLp φ) = m φ t := by
    let φMem := lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)
    by_cases hs : t ∈ S₀
    · calc
        inner ℝ (rtime t ht) (φMem.toLp φ) =
            inner ℝ ((hSactual t hs).toLp (u t)) (φMem.toLp φ) := by
              simp only [rtime, dite_eq_left hs]
        _ = ∫ x, ((hSactual t hs).toLp (u t)) x * φ x ∂μ := lionsRep_innerTest μ
              ((hSactual t hs).toLp (u t)) φ φMem
        _ = ∫ x, u t x * φ x ∂μ := by
              apply integral_congr_ae
              filter_upwards [(hSactual t hs).coeFn_toLp] with x hx
              simp [hx]
        _ = m φ t := (hpair t hs φ hφ).symm
    · calc
        inner ℝ (rtime t ht) (φMem.toLp φ) =
            inner ℝ (vtime t ht) (φMem.toLp φ) := by
              simp only [rtime, dite_eq_right hs]
        _ = ∫ x, vtime t ht x * φ x ∂μ := lionsRep_innerTest μ
              (vtime t ht) φ φMem
        _ = m φ t := (hvtimeData t ht).2 φ hφ
  have hrtimeMembership (t : ℝ) (ht : t ∈ Icc 0 T) : MemLp (uRep t) 2 μ := by
    by_cases hs : t ∈ S₀
    · simpa only [uRep, dite_eq_left ht, dite_eq_left hs, μ] using hSactual t hs
    · have hmem : MemLp (vtime t ht) 2 μ := Lp.memLp (vtime t ht)
      simpa only [uRep, dite_eq_left ht, dite_eq_right hs, μ] using hmem
  have hrepEqGoodPoint (t : ℝ) (htS : t ∈ S₀) (x : Phase d) :
      uRep t x = u t x := by
    have ht : t ∈ Icc 0 T := by
      rcases hSsub htS with ⟨hlo, hhi⟩
      exact ⟨le_of_lt hlo, le_of_lt hhi⟩
    simp only [uRep, dite_eq_left ht, dite_eq_left htS]
  have hstripProd :
      (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
        volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) := by
    rw [Measure.restrict_prod_eq_prod_univ, Measure.volume_eq_prod]
  have hstripGood :
      ∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d)))),
        z.1 ∈ S₀ := by
    rw [ae_iff, ← hstripProd]
    have hrect :
        ((volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)))
          (S₀ᶜ ×ˢ (Set.univ : Set (Phase d))) = 0 := by
      rw [Measure.prod_prod, hSfull]
      simp
    have hsubset : {z : ℝ × Phase d | z.1 ∉ S₀} ⊆
        S₀ᶜ ×ˢ (Set.univ : Set (Phase d)) := by
      intro z hz
      exact ⟨hz, Set.mem_univ _⟩
    exact measure_mono_null hsubset hrect
  have hfTop : MemLp f (⊤ : ℝ≥0∞) μ := (show MemLp f (⊤ : ℝ≥0∞) volume from by
      simpa [GKEK.EssentiallyBoundedOn] using hdata.1).mono_measure
    (lionsRep_gibbsLeVolume U ε hε hU0)
  have hfL2 : MemLp f 2 μ := hfTop.mono_exponent (by norm_num)
  have ht0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.le⟩
  have hzeroS : (0 : ℝ) ∉ S₀ := by
    intro hs
    exact (lt_irrefl 0) (hSsub hs).1
  have hinitialLp : vtime 0 ht0 = hfL2.toLp f := by
    apply lionsRep_eqOfDensePairings μ D hDdense
      (fun φ hφ => lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ))
    intro φ hφ
    let φMem := lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)
    calc
      inner ℝ (vtime 0 ht0) (φMem.toLp φ) =
          ∫ x, vtime 0 ht0 x * φ x ∂μ :=
        lionsRep_innerTest μ (vtime 0 ht0) φ φMem
      _ = m φ 0 := (hvtimeData 0 ht0).2 φ hφ
      _ = ∫ x, f x * φ x ∂μ := hpair0 φ hφ
      _ = ∫ x, (hfL2.toLp f) x * φ x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hfL2.coeFn_toLp] with x hx
        simp [hx]
      _ = inner ℝ (hfL2.toLp f) (φMem.toLp φ) :=
        (lionsRep_innerTest μ (hfL2.toLp f) φ φMem).symm
  let rfun : ℝ → Lp ℝ 2 μ := fun t =>
    if ht : t ∈ Icc 0 T then rtime t ht else 0
  have hrfunBound (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖rfun t‖ ≤ ‖constLp‖ := by
    simpa only [rfun, dite_eq_left ht] using hrtimeBound t ht
  have hrpairCont (φ : Phase d → ℝ) (hφ : φ ∈ D) :
      ContinuousOn (fun t => inner ℝ (rfun t)
        ((lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)).toLp φ))
        (Icc 0 T) := by
    rcases hpairLip φ hφ with ⟨L, hL, hLipφ⟩
    let L' : NNReal := ⟨L, hL⟩
    have hLipschitz : LipschitzOnWith L' (m φ) (Icc 0 T) := by
      rw [lipschitzOnWith_iff_dist_le_mul]
      intro x hx y hy
      change dist (m φ x) (m φ y) ≤ L * dist x y
      simpa [Real.dist_eq] using hLipφ x hx y hy
    apply hLipschitz.continuousOn.congr
    intro t ht
    have hpair := hrtimePair t ht φ hφ
    simpa only [rfun, dite_eq_left ht] using hpair
  refine ⟨uRep, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hstripGood] with z hz
    exact hrepEqGoodPoint z.1 hz z.2
  · have hpoint : (fun x => vtime 0 ht0 x) =ᵐ[μ] f := by
      filter_upwards [hfL2.coeFn_toLp] with x hx
      have hEq := congrArg (fun a : Lp ℝ 2 μ => a x) hinitialLp
      rw [hEq, hx]
    filter_upwards [hpoint] with x hx
    simpa only [uRep, dite_eq_left ht0, dite_eq_right hzeroS] using hx
  · exact hrtimeMembership
  · intro ψ
    have hcontinuous := lionsRep_denseContinuous μ D hDdense
      (fun φ hφ => lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ))
      T ‖constLp‖ rfun (norm_nonneg _) hrfunBound hrpairCont ψ
    apply hcontinuous.congr
    intro t ht
    have hInt : ∫ x, ψ x * uRep t x ∂μ =
        ∫ x, ψ x * rtime t ht x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hrtimeAe t ht] with x hx
      rw [hx]
    calc
      ∫ x, ψ x * uRep t x ∂μ = ∫ x, ψ x * rtime t ht x ∂μ := hInt
      _ = inner ℝ (rtime t ht) ψ := (lionsRep_innerPairing μ (rtime t ht) ψ).symm
      _ = inner ℝ (rfun t) ψ := by simp only [rfun, dite_eq_left ht]
  · intro t ht seq hseqS hseqT ψ
    let aSeq : ℕ → Lp ℝ 2 μ := fun n =>
      (hSactual (seq n) (hseqS n)).toLp (u (seq n))
    have haSeqBound (n : ℕ) : ‖aSeq n‖ ≤ ‖constLp‖ := by
      have htS := hSsub (hseqS n)
      have hle : M + seq n * S ≤ C := by
        dsimp [C]
        nlinarith [hS, htS.2]
      have hpoint : ∀ᵐ x ∂μ, |u (seq n) x| ≤ C := by
        filter_upwards [hSbound (seq n) (hseqS n)] with x hx
        exact hx.trans hle
      simpa [aSeq, constLp] using lionsRep_normBound μ (u (seq n))
        (hSactual (seq n) (hseqS n)) C hC hpoint hconst
    have hseqIcc (n : ℕ) : seq n ∈ Icc 0 T := by
      rcases hSsub (hseqS n) with ⟨hlo, hhi⟩
      exact ⟨le_of_lt hlo, le_of_lt hhi⟩
    have hpairSeq (φ : Phase d → ℝ) (hφ : φ ∈ D) (n : ℕ) :
        inner ℝ (aSeq n)
          ((lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)).toLp φ) =
          m φ (seq n) := by
      let φMem := lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)
      calc
        inner ℝ (aSeq n) (φMem.toLp φ) =
            ∫ x, aSeq n x * φ x ∂μ := lionsRep_innerTest μ (aSeq n) φ φMem
        _ = ∫ x, u (seq n) x * φ x ∂μ := by
          apply integral_congr_ae
          filter_upwards [(hSactual (seq n) (hseqS n)).coeFn_toLp] with x hx
          simp [aSeq, hx]
        _ = m φ (seq n) := (hpair (seq n) (hseqS n) φ hφ).symm
    have htestLimit (φ : Phase d → ℝ) (hφ : φ ∈ D) :
        Tendsto (fun n => inner ℝ (aSeq n)
          ((lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)).toLp φ))
          atTop (𝓝 (inner ℝ (rtime t ht)
            ((lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)).toLp φ))) := by
      rcases hpairLip φ hφ with ⟨L, hL, hLipφ⟩
      let L' : NNReal := ⟨L, hL⟩
      have hLipschitz : LipschitzOnWith L' (m φ) (Icc 0 T) := by
        rw [lipschitzOnWith_iff_dist_le_mul]
        intro x hx y hy
        change dist (m φ x) (m φ y) ≤ L * dist x y
        simpa [Real.dist_eq] using hLipφ x hx y hy
      have hwithin : Tendsto seq atTop (𝓝[Icc 0 T] t) :=
        tendsto_nhdsWithin_iff.mpr ⟨hseqT, Filter.Eventually.of_forall hseqIcc⟩
      have hscalar : Tendsto (fun n => m φ (seq n)) atTop (𝓝 (m φ t)) :=
        (hLipschitz.continuousOn.continuousWithinAt ht).tendsto.comp hwithin
      have hfun : (fun n => inner ℝ (aSeq n)
          ((lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ)).toLp φ)) =
          fun n => m φ (seq n) := by
        funext n
        exact hpairSeq φ hφ n
      rw [hfun, hrtimePair t ht φ hφ]
      exact hscalar
    have hweak := lionsRep_denseLimit μ D hDdense
      (fun φ hφ => lionsRep_testMemLp U ε hε hLip hU0 hConf φ (hDtests φ hφ))
      aSeq (rtime t ht) ‖constLp‖ (norm_nonneg _) haSeqBound (hrtimeBound t ht)
      htestLimit ψ
    have hseqInt (n : ℕ) : inner ℝ (aSeq n) ψ =
        ∫ x, ψ x * u (seq n) x ∂μ := by
      rw [lionsRep_innerPairing]
      apply integral_congr_ae
      filter_upwards [(hSactual (seq n) (hseqS n)).coeFn_toLp] with x hx
      simp [aSeq, hx]
    have htargetInt : ∫ x, ψ x * uRep t x ∂μ = inner ℝ (rtime t ht) ψ := by
      calc
        ∫ x, ψ x * uRep t x ∂μ = ∫ x, ψ x * rtime t ht x ∂μ := by
          apply integral_congr_ae
          filter_upwards [hrtimeAe t ht] with x hx
          rw [hx]
        _ = inner ℝ (rtime t ht) ψ := (lionsRep_innerPairing μ (rtime t ht) ψ).symm
    convert hweak using 1
    · funext n
      exact (hseqInt n).symm
    · exact congrArg (fun a : ℝ => 𝓝 a) htargetInt
  · intro t ht
    by_cases hs : t ∈ S₀
    · filter_upwards [hSbound t hs] with x hx
      have hrep : uRep t x = u t x := hrepEqGoodPoint t hs x
      rw [hrep]
      exact hx
    · filter_upwards [(hvtimeData t ht).1] with x hx
      have hrep : uRep t x = vtime t ht x := by
        simp only [uRep, dite_eq_left ht, dite_eq_right hs]
      rw [hrep]
      exact hx
  · intro t htS
    filter_upwards with x
    exact hrepEqGoodPoint t htS x

end GKEK.Internal.Cauchy
