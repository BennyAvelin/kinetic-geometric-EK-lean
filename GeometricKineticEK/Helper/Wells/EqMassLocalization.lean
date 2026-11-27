/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.PropMassLocalizationUniformPenalty
public import GeometricKineticEK.Helper.Wells.ItemCauchyPenalty
public import GeometricKineticEK.Helper.Wells.EqGibbsTail

/-! # Localization after removing the penalty -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

private theorem massLocalization_integral_abs_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (g : ι → α → ℝ)
    (hmem : ∀ i, MemLp (g i) (2 : ℝ≥0∞) μ) (i : ι) :
    ∫ x, |g i x| ∂μ ≤ (eLpNorm (g i) 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
  have hg := hmem i
  have hL1 : eLpNorm (g i) 1 μ ≤ eLpNorm (g i) 2 μ *
      μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) :=
    eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hg.aestronglyMeasurable
  have hne : eLpNorm (g i) 2 μ *
      μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hg.eLpNorm_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ _))
  calc
    ∫ x, |g i x| ∂μ = (eLpNorm (g i) 1 μ).toReal := by
      calc
        ∫ x, |g i x| ∂μ =
            (∫⁻ x, ‖g i x‖ₑ ∂μ).toReal := by
          simpa only [Real.norm_eq_abs] using
            integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable
        _ = (eLpNorm (g i) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
    _ ≤ (eLpNorm (g i) 2 μ *
        μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)).toReal :=
      ENNReal.toReal_mono hne hL1
    _ = (eLpNorm (g i) 2 μ).toReal * Real.sqrt (μ Set.univ).toReal := by
      rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Real.sqrt_eq_rpow]
      norm_num

private theorem massLocalization_l1_tendsto_of_l2 {α ι : Type*} [MeasurableSpace α]
    {l : Filter ι} {μ : Measure α} [IsFiniteMeasure μ] (g : ι → α → ℝ)
    (hmem : ∀ i, MemLp (g i) (2 : ℝ≥0∞) μ)
    (hconv : Tendsto (fun i => eLpNorm (g i) 2 μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, |g i x| ∂μ) l (𝓝 0) := by
  have htoReal : Tendsto (fun i => (eLpNorm (g i) 2 μ).toReal) l (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv
  have hupper : Tendsto
      (fun i => (eLpNorm (g i) 2 μ).toReal * Real.sqrt (μ Set.univ).toReal) l (𝓝 0) := by
    simpa using htoReal.mul
      (tendsto_const_nhds : Tendsto (fun _ : ι => Real.sqrt (μ Set.univ).toReal) l
        (𝓝 (Real.sqrt (μ Set.univ).toReal)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro i
    exact integral_nonneg fun x => abs_nonneg _
  · intro i
    exact massLocalization_integral_abs_le μ g hmem i

set_option linter.style.haveILetI false in
/-- Equation (eq:mass-localization). The finite-penalty localization bound passes to the selected
hard potential by its strong Gibbs-`L²` penalty limit and finiteness of the Gibbs mass. -/
theorem mass_localization {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfA : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_a 0), f x = 1)
    (hfB : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_b 0), f x = 0)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ εη : ℝ, 0 < εη ∧ εη ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < εη →
        (∫ x, |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x - f x|
            ∂GKEK.gibbs U ε ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) ∧
          ∀ k : ℝ, 1 ≤ k →
            ∫ x, |GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x - f x|
              ∂GKEK.gibbs U ε ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε)) := by
  obtain ⟨Cη, hCη, εη, hεη, hεηle, huniform⟩ :=
    GKEK.Internal.Wells.mass_localization_uniform_penalty U hU_lip hU_nonneg hU_confined
      q_a q_b hStanding γ lam η hγ hη hlam A B hAB r_a r_b hra hrb hA_ball hB_ball
      hAwell hBwell f hf_smooth hf_compact hf_range hfA hfB Kf hKf_compact hKf_high hKf_deriv
  have hUconfined' : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    obtain ⟨c, C, hc, hC, hconf⟩ := hU_confined
    exact ⟨c, hc, C, hC, hconf⟩
  refine ⟨Cη, hCη, εη, hεη, hεηle, ?_⟩
  intro ε hε hεlt
  constructor
  · have hεle : ε ≤ 1 := le_trans (le_of_lt hεlt) hεηle
    have htail := GKEK.Internal.Wells.gibbs_tail U hU_lip hU_nonneg hUconfined'
      0 1 (by norm_num) (by norm_num)
    let μ : Measure (GKEK.Phase d) := GKEK.gibbs U ε
    letI instWellsEqMassLocalizationFiniteGibbs : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simpa [μ, GKEK.gibbsTotalMass] using
        ((htail.2 ε hε hεle).2.trans_lt htail.1)
    have hd : 0 < d := by
      by_contra hnot
      have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
      subst d
      exact hStanding.ne (Subsingleton.elim _ _)
    have hqa_min : IsLocalMin U q_a := by
      change q_a ∈ {q | IsLocalMin U q}
      rw [hStanding.minima]
      simp
    have hqb_min : IsLocalMin U q_b := by
      change q_b ∈ {q | IsLocalMin U q}
      rw [hStanding.minima]
      simp
    have hminima : ∀ q, IsLocalMin U q → q = q_a ∨ q = q_b := by
      intro q hq
      have hq' : q ∈ ({q_a, q_b} : Set (GKEK.Pos d)) := by
        rw [← hStanding.minima]
        exact hq
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hq'
    have hpen := GKEK.Internal.Wells.cauchy_penalty_selected_equilibria hd U hU_lip
      hU_nonneg hU_confined q_a q_b hqa_min hqb_min hStanding.ne hminima γ ε lam r_a r_b
      hγ hε hra hrb A B hAB hA_ball hB_ball hAwell hBwell
    have hpoint := hpen.2.2.2.1
    have hL2 := hpen.2.2.2.2
    let hstar : GKEK.Phase d → ℝ :=
      GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1
    let hk : {k : ℝ // 0 < k} → GKEK.Phase d → ℝ := fun k =>
      GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k.1 A.1 B.1
    let kseq : ℕ → {k : ℝ // 0 < k} := fun n => ⟨(n : ℝ) + 1, by positivity⟩
    have hkseq : Tendsto kseq atTop atTop := by
      apply Filter.tendsto_atTop.2
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt b.1
      filter_upwards [eventually_ge_atTop N] with n hn
      change b.1 ≤ (n : ℝ) + 1
      have hn' : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hstar_meas : Measurable hstar := by
      apply measurable_of_tendsto_metrizable (fun n => (hpen.1 (kseq n)).1.measurable)
      apply tendsto_pi_nhds.mpr
      intro x
      exact (hpoint x).comp hkseq
    have hstar_mem : MemLp hstar (2 : ℝ≥0∞) μ := by
      apply MemLp.of_bound hstar_meas.aestronglyMeasurable 1
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hpen.2.1 x).1], by linarith [(hpen.2.1 x).2]⟩
    have hk_mem (k : {k : ℝ // 0 < k}) : MemLp (hk k) (2 : ℝ≥0∞) μ := by
      apply MemLp.of_bound ((hpen.1 k).1.aestronglyMeasurable) 1
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [((hpen.1 k).2 x).1], by linarith [((hpen.1 k).2 x).2]⟩
    have hdiff_mem (k : {k : ℝ // 0 < k}) :
        MemLp (fun x => hk k x - hstar x) (2 : ℝ≥0∞) μ :=
      MemLp.sub (hk_mem k) hstar_mem
    have hconvL1 : Tendsto
        (fun k : {k : ℝ // 0 < k} => ∫ x, |hk k x - hstar x| ∂μ) atTop (𝓝 0) := by
      apply massLocalization_l1_tendsto_of_l2 (fun k x => hk k x - hstar x)
        hdiff_mem
      simpa [hk, hstar, μ] using hL2
    have hf_mem : MemLp f (2 : ℝ≥0∞) μ := by
      apply MemLp.of_bound hf_smooth.continuous.aestronglyMeasurable 1
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hf_range x).1], by linarith [(hf_range x).2]⟩
    have hhard_mem : MemLp (fun x => hstar x - f x) (2 : ℝ≥0∞) μ :=
      MemLp.sub hstar_mem hf_mem
    have hhard_int : Integrable (fun x => |hstar x - f x|) μ := by
      simpa only [Real.norm_eq_abs] using
        (hhard_mem.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).norm
    let Rηε : ℝ := Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε)
    have hk_large : ∀ᶠ k : {k : ℝ // 0 < k} in atTop, 1 ≤ k.1 := by
      refine Filter.eventually_atTop.2 ⟨⟨1, by norm_num⟩, ?_⟩
      intro k hk
      change (1 : ℝ) ≤ k.1 at hk
      exact hk
    have hpen_bound : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
        ∫ x, |hk k x - f x| ∂μ ≤ Rηε := by
      filter_upwards [hk_large] with k hkge
      simpa [hk, μ, Rηε] using huniform ε hε hεlt k.1 hkge
    have hhard_bound : ∫ x, |hstar x - f x| ∂μ ≤ Rηε := by
      by_contra hnot
      have hgap : 0 < (∫ x, |hstar x - f x| ∂μ) - Rηε :=
        sub_pos.mpr (lt_of_not_ge hnot)
      have hsmall : ∀ᶠ k : {k : ℝ // 0 < k} in atTop,
          ∫ x, |hk k x - hstar x| ∂μ <
            (∫ x, |hstar x - f x| ∂μ) - Rηε :=
        hconvL1.eventually (Iio_mem_nhds hgap)
      rcases (hsmall.and hpen_bound).exists with ⟨k, hsmall, hpen⟩
      have hpen_mem : MemLp (fun x => hk k x - f x) (2 : ℝ≥0∞) μ :=
        MemLp.sub (hk_mem k) hf_mem
      have hpen_int : Integrable (fun x => |hk k x - f x|) μ := by
        simpa only [Real.norm_eq_abs] using
          (hpen_mem.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).norm
      have hdiff_int : Integrable (fun x => |hk k x - hstar x|) μ := by
        simpa only [Real.norm_eq_abs] using
          ((hdiff_mem k).integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))).norm
      have htriangle (x : GKEK.Phase d) :
          |hstar x - f x| ≤ |hk k x - hstar x| + |hk k x - f x| := by
        calc
          |hstar x - f x| ≤ |hstar x - hk k x| + |hk k x - f x| := abs_sub_le _ _ _
          _ = |hk k x - hstar x| + |hk k x - f x| := by rw [abs_sub_comm]
      have hint := integral_mono_ae hhard_int (hdiff_int.add hpen_int)
        (Filter.Eventually.of_forall htriangle)
      have hint' : ∫ x, |hstar x - f x| ∂μ ≤
          (∫ x, |hk k x - hstar x| ∂μ) + (∫ x, |hk k x - f x| ∂μ) := by
        calc
          ∫ x, |hstar x - f x| ∂μ ≤
              ∫ x, ((fun x => |hk k x - hstar x|) +
                (fun x => |hk k x - f x|)) x ∂μ := hint
          _ = (∫ x, |hk k x - hstar x| ∂μ) +
              (∫ x, |hk k x - f x| ∂μ) := integral_add hdiff_int hpen_int
      linarith
    simpa [hstar, μ, Rηε] using hhard_bound
  · intro k hk
    exact (huniform ε hε hεlt k hk)

end GKEK.Internal.Wells
