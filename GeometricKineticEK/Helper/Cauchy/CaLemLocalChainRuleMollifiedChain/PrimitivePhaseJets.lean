/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.PrimitiveSmoothness
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.SliceJetMeasurability
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Phase jets of the mollified-chain time primitive
-/

@[expose] public section

open MeasureTheory Filter Set Topology intervalIntegral
open scoped ContDiff

namespace GKEK.Internal.Cauchy

private theorem localChainPrimitiveTaylorOnBall {d : ℕ}
    (B : ℝ × Phase d → ℝ) (hB : Measurable B)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => B (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t)
    (a b : ℝ) (n k : ℕ) :
    HasFTaylorSeriesUpToOn k
      (fun x : Phase d => ∫ s in a..b, B (s, x) ∂volume)
      (fun x i => ∫ s in a..b, iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x ∂volume)
      (Metric.ball 0 (n : ℝ)) := by
  classical
  let μ : Measure ℝ := volume.restrict (Ioc (min a b) (max a b))
  let σ : ℝ := if a ≤ b then 1 else -1
  let F : Phase d → ℝ → ℝ := fun x s => σ • B (s, x)
  let p : Phase d → ℝ → FormalMultilinearSeries ℝ (Phase d) ℝ :=
    fun x s => ftaylorSeries ℝ (fun y : Phase d => σ • B (s, y)) x
  let M : ℕ → ℝ → ℝ := fun i => Classical.choose (hBound n i)
  have hM_integrable (i : ℕ) : Integrable (M i) volume :=
    (Classical.choose_spec (hBound n i)).1
  have hM_bound (i : ℕ) : ∀ᵐ s ∂volume, ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ),
      ‖iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x‖ ≤ M i s := by
    filter_upwards [(Classical.choose_spec (hBound n i)).2] with s hs
    intro x hx
    exact hs x (Metric.ball_subset_closedBall hx)
  have hF_meas : ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ), ∀ i : ℕ,
      (i : ℕ∞ω) ≤ (k : ℕ∞ω) → AEStronglyMeasurable (p x · i) μ := by
    intro x hx i hi
    have hσ : Measurable (fun _ : ℝ × Phase d => σ) := measurable_const
    have hBσ : Measurable (fun z : ℝ × Phase d => σ • B z) := hσ.smul hB
    have hJet : StronglyMeasurable
        (fun z : ℝ × Phase d => iteratedFDeriv ℝ i
          (fun y : Phase d => σ • B (z.1, y)) z.2) :=
      lionsStronglyMeasurable_phaseSliceIteratedFDeriv (fun z => σ • B z) hBσ i
        (fun s => ((hSmooth s).const_smul σ).of_le (by simp))
    have hSection : StronglyMeasurable
        (fun s : ℝ => iteratedFDeriv ℝ i (fun y : Phase d => σ • B (s, y)) x) := by
      have hMap : Measurable (fun s : ℝ => (s, x)) := by fun_prop
      have hComp := hJet.comp_measurable hMap
      convert hComp using 1
      rfl
    change AEStronglyMeasurable
      (fun s : ℝ => iteratedFDeriv ℝ i (fun y : Phase d => σ • B (s, y)) x) μ
    exact hSection.aestronglyMeasurable
  have h_bound : ∀ᵐ s ∂μ, ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ),
      ∀ i : ℕ, (i : ℕ∞ω) ≤ (k : ℕ∞ω) → ‖p x s i‖ ≤ M i s := by
    have hAll : ∀ᵐ s ∂volume, ∀ i : ℕ, i ≤ k →
        ∀ x ∈ Metric.ball (0 : Phase d) (n : ℝ),
          ‖iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x‖ ≤ M i s := by
      rw [ae_all_iff]
      intro i
      by_cases hi : i ≤ k
      · filter_upwards [hM_bound i] with s hs
        intro hi' x hx
        exact hs x hx
      · filter_upwards with s
        intro hi'
        exact (hi hi').elim
    filter_upwards [ae_restrict_of_ae hAll] with s hs
    intro x hx i hi
    have hik : i ≤ k := by exact_mod_cast hi
    have hsig : ‖σ‖ = 1 := by
      dsimp [σ]
      split_ifs <;> norm_num
    have hderiv :
        iteratedFDeriv ℝ i (fun y : Phase d => σ • B (s, y)) x =
          σ • iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x := by
      change iteratedFDeriv ℝ i (σ • fun y : Phase d => B (s, y)) x = _
      exact iteratedFDeriv_const_smul_apply
        ((hSmooth s).contDiffAt.of_le (show (i : ℕ∞ω) ≤ ∞ by simp))
    change ‖ftaylorSeries ℝ (fun y : Phase d => σ • B (s, y)) x i‖ ≤ M i s
    rw [ftaylorSeries, hderiv, norm_smul, hsig, one_mul]
    exact hs i hik x hx
  have h_bound_integrable : ∀ i : ℕ, i ≤ k → Integrable (M i) μ := by
    intro i hi
    exact (hM_integrable i).restrict
  have h_diff : ∀ᵐ s ∂μ,
      HasFTaylorSeriesUpToOn k (F · s) (p · s) (Metric.ball (0 : Phase d) (n : ℝ)) := by
    filter_upwards with s
    have hTaylor := ((hSmooth s).const_smul σ).ftaylorSeries
    exact (hTaylor.hasFTaylorSeriesUpToOn (Metric.ball 0 (n : ℝ))).of_le
      (show (k : ℕ∞ω) ≤ ∞ by simp)
  have hTaylorIntegral := hasFTaylorSeriesUpToOn_integral_of_le_bound
    (μ := μ) (s := Metric.ball (0 : Phase d) (n : ℝ))
    (F := F) (p := p) (bound := fun i s => M i s)
    Metric.isOpen_ball hF_meas h_bound
    (fun i hi => h_bound_integrable i (by exact_mod_cast hi)) h_diff
  have hFunctionEq :
      (fun x : Phase d => ∫ s in a..b, B (s, x) ∂volume) =
        (fun x => ∫ s, F x s ∂μ) := by
    funext x
    by_cases hab : a ≤ b
    · simp [F, μ, σ, intervalIntegral, hab]
    · have hba : b ≤ a := le_of_not_ge hab
      rw [intervalIntegral.integral_of_ge hba]
      simp only [F, μ, σ, ite_eq_right hab, min_eq_right hba, max_eq_left hba]
      rw [← MeasureTheory.integral_neg]
      simp only [neg_one_smul]
  have hSeriesEq :
      (fun x i => ∫ s in a..b,
        iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x ∂volume) =
        (fun x i => ∫ s, p x s i ∂μ) := by
    funext x
    funext i
    dsimp [p, μ]
    have hJetEq (s : ℝ) :
        ftaylorSeries ℝ (fun y : Phase d => σ • B (s, y)) x i =
          σ • iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x := by
      rw [ftaylorSeries]
      change iteratedFDeriv ℝ i (σ • fun y : Phase d => B (s, y)) x = _
      exact iteratedFDeriv_const_smul_apply
        ((hSmooth s).contDiffAt.of_le (show (i : ℕ∞ω) ≤ ∞ by simp))
    have hpInt : (∫ s, p x s i ∂μ) =
        ∫ s, σ • iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x ∂μ := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with s
      exact hJetEq s
    have hSignedInt : (∫ s in a..b,
        iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x ∂volume) =
        ∫ s, σ • iteratedFDeriv ℝ i (fun y : Phase d => B (s, y)) x ∂μ := by
      by_cases hab : a ≤ b
      · simp [σ, μ, intervalIntegral, hab]
      · have hba : b ≤ a := le_of_not_ge hab
        rw [intervalIntegral.integral_of_ge hba]
        simp only [σ, μ, ite_eq_right hab, min_eq_right hba, max_eq_left hba]
        rw [← MeasureTheory.integral_neg]
        simp only [neg_one_smul]
    exact hSignedInt.trans hpInt.symm
  rw [hFunctionEq, hSeriesEq]
  exact hTaylorIntegral

private theorem localChainPrimitiveJetSectionIntegrable {d : ℕ}
    (B : ℝ × Phase d → ℝ) (hB : Measurable B)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => B (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t)
    (n k : ℕ) (x : Phase d) (hx : x ∈ Metric.closedBall 0 (n : ℝ)) :
    Integrable (fun t => iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x) volume := by
  classical
  obtain ⟨M, hM, hMb⟩ := hBound n k
  have hmeas : AEStronglyMeasurable
      (fun t => iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x) volume := by
    have hJet : StronglyMeasurable
        (fun z : ℝ × Phase d => iteratedFDeriv ℝ k
          (fun y : Phase d => B (z.1, y)) z.2) :=
      lionsStronglyMeasurable_phaseSliceIteratedFDeriv B hB k
        (fun t => (hSmooth t).of_le (by simp))
    have hMap : Measurable (fun t : ℝ => (t, x)) := by fun_prop
    exact (hJet.comp_measurable hMap).aestronglyMeasurable
  have hMnorm : Integrable (fun t => ‖M t‖) volume := hM.norm
  apply hMnorm.mono' hmeas
  filter_upwards [hMb] with t ht
  have hnonneg : 0 ≤ M t := le_trans (norm_nonneg _) (ht x hx)
  simpa [Real.norm_eq_abs, abs_of_nonneg hnonneg] using ht x hx

private theorem localChainPrimitiveJetFormula {d : ℕ}
    (B : ℝ × Phase d → ℝ) (hB : Measurable B)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => B (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t)
    (a b : ℝ) (n k : ℕ) (x : Phase d) (hx : x ∈ Metric.ball 0 (n : ℝ)) :
    iteratedFDeriv ℝ k (fun y : Phase d => ∫ s in a..b, B (s, y) ∂volume) x =
      ∫ s in a..b, iteratedFDeriv ℝ k (fun y : Phase d => B (s, y)) x ∂volume := by
  have hTaylor := localChainPrimitiveTaylorOnBall B hB hSmooth hBound a b n k
  have hUnique : UniqueDiffOn ℝ (Metric.ball (0 : Phase d) (n : ℝ)) :=
    uniqueDiffOn_convex_of_isRCLikeNormedField (convex_ball _ _) (by
      rw [Metric.isOpen_ball.interior_eq]
      exact ⟨x, hx⟩)
  have hCoeff := hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := k) (by exact_mod_cast le_rfl) hUnique hx
  have hWithin := iteratedFDerivWithin_eq_iteratedFDeriv hUnique
    (hTaylor.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hx)) hx
  rw [hWithin] at hCoeff
  exact hCoeff.symm

private theorem localChainPrimitiveSmooth {d : ℕ}
    (B : ℝ × Phase d → ℝ) (hB : Measurable B)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => B (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t)
    (a b : ℝ) :
    ContDiff ℝ ∞ (fun x : Phase d => ∫ s in a..b, B (s, x) ∂volume) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  rw [contDiffAt_infty]
  intro k
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.ball (0 : Phase d) (n : ℝ) := by
    simpa [Metric.mem_ball, dist_zero_right] using hn
  have hTaylor := localChainPrimitiveTaylorOnBall B hB hSmooth hBound a b n k
  exact hTaylor.contDiffOn.contDiffAt (Metric.isOpen_ball.mem_nhds hx)

private theorem localChainPrimitiveJetTimeDiffBound {d : ℕ}
    (B : ℝ × Phase d → ℝ) (hB : Measurable B)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => B (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t)
    (a₀ t₀ t : ℝ) (n k : ℕ) (x : Phase d) (hx : x ∈ Metric.ball 0 (n : ℝ)) :
    ‖iteratedFDeriv ℝ k (fun y : Phase d => ∫ s in a₀..t, B (s, y) ∂volume) x -
      iteratedFDeriv ℝ k (fun y : Phase d => ∫ s in a₀..t₀, B (s, y) ∂volume) x‖ ≤
      ‖∫ s in t₀..t, ‖Classical.choose (hBound n k) s‖ ∂volume‖ := by
  classical
  let j : ℝ → ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase d) ℝ :=
    fun s => iteratedFDeriv ℝ k (fun y : Phase d => B (s, y)) x
  let M : ℝ → ℝ := Classical.choose (hBound n k)
  have hxclosed : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) :=
    Metric.ball_subset_closedBall hx
  have hjInt : Integrable j volume := by
    simpa [j] using localChainPrimitiveJetSectionIntegrable B hB hSmooth hBound n k x hxclosed
  have hMInt : Integrable (fun s => ‖M s‖) volume :=
    (Classical.choose_spec (hBound n k)).1.norm
  have hFormulaT := localChainPrimitiveJetFormula B hB hSmooth hBound a₀ t n k x hx
  have hFormulaT₀ := localChainPrimitiveJetFormula B hB hSmooth hBound a₀ t₀ n k x hx
  have hadd : (∫ s in a₀..t₀, j s ∂volume) + ∫ s in t₀..t, j s ∂volume =
      ∫ s in a₀..t, j s ∂volume :=
    intervalIntegral.integral_add_adjacent_intervals
      hjInt.intervalIntegrable hjInt.intervalIntegrable
  have hdiff :
      (iteratedFDeriv ℝ k (fun y : Phase d => ∫ s in a₀..t, B (s, y) ∂volume) x) -
        iteratedFDeriv ℝ k (fun y : Phase d => ∫ s in a₀..t₀, B (s, y) ∂volume) x =
      ∫ s in t₀..t, j s ∂volume := by
    rw [hFormulaT, hFormulaT₀]
    rw [← hadd]
    abel
  rw [hdiff]
  apply intervalIntegral.norm_integral_le_abs_of_norm_le ?_ hMInt.intervalIntegrable
  filter_upwards [ae_restrict_of_ae (Classical.choose_spec (hBound n k)).2] with s hs
  have hnonneg : 0 ≤ M s := le_trans (norm_nonneg _) (hs x hxclosed)
  calc
    ‖j s‖ = ‖iteratedFDeriv ℝ k (fun y : Phase d => B (s, y)) x‖ := by rfl
    _ ≤ M s := hs x hxclosed
    _ = ‖M s‖ := by rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]

/-- The mollified chain step in the proof of Lemma (ca:lem:local-chain-rule): the primitive of a
jointly measurable field with smooth phase slices has smooth phase slices, and its phase jets
through order two vary continuously in time and phase under local integrable bounds for every phase
derivative. -/
theorem localChainMollifiedPrimitive_phaseJets {d : ℕ}
    (B : ℝ × Phase d → ℝ) (hB : Measurable B)
    (hSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => B (t, x)))
    (hBound : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => B (t, y)) x‖ ≤ M t)
    (a₀ : ℝ) :
    let v := (fun z : ℝ × Phase d => ∫ t in a₀..z.1, B (t, z.2) ∂volume)
    (∀ t, ContDiff ℝ ∞ (fun x : Phase d => v (t, x))) ∧
      (∀ k : ℕ, k ≤ 2 → Continuous (fun z : ℝ × Phase d =>
        iteratedFDeriv ℝ k (fun y : Phase d => v (z.1, y)) z.2)) := by
  classical
  let v : ℝ × Phase d → ℝ := fun z => ∫ t in a₀..z.1, B (t, z.2) ∂volume
  refine ⟨?_, ?_⟩
  · intro t
    exact localChainPrimitiveSmooth B hB hSmooth hBound a₀ t
  · intro k hk
    apply continuous_iff_continuousAt.mpr
    intro z₀
    let t₀ := z₀.1
    let x₀ := z₀.2
    let J : ℝ × Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase d) ℝ :=
      fun z => iteratedFDeriv ℝ k (fun y : Phase d => v (z.1, y)) z.2
    let J₀ : Phase d → ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase d) ℝ :=
      fun x => iteratedFDeriv ℝ k (fun y : Phase d =>
        ∫ s in a₀..t₀, B (s, y) ∂volume) x
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x₀‖
    have hx₀ : x₀ ∈ Metric.ball (0 : Phase d) (n : ℝ) := by
      simpa [Metric.mem_ball, dist_zero_right] using hn
    let M : ℝ → ℝ := Classical.choose (hBound n k)
    have hM : Integrable M volume := (Classical.choose_spec (hBound n k)).1
    let N : ℝ → ℝ := fun s => ‖M s‖
    have hN : Integrable N volume := hM.norm
    have hPrimitiveN : Continuous (fun r => ∫ s in t₀..r, N s ∂volume) :=
      hN.continuous_primitive t₀
    have hQcont : ContinuousAt
        (fun z : ℝ × Phase d => ‖∫ s in t₀..z.1, N s ∂volume‖) (t₀, x₀) :=
      continuous_norm.continuousAt.comp
        (hPrimitiveN.continuousAt.comp continuous_fst.continuousAt)
    have hQzero : ‖∫ s in t₀..t₀, N s ∂volume‖ = 0 := by simp
    have hQ : Tendsto (fun z : ℝ × Phase d => ‖∫ s in t₀..z.1, N s ∂volume‖)
        (𝓝 (t₀, x₀)) (𝓝 0) := by
      simpa only [hQzero] using hQcont.tendsto
    have hErr : ContinuousAt (fun z : ℝ × Phase d => J z - J₀ z.2) (t₀, x₀) := by
      have hErr0 : J (t₀, x₀) - J₀ x₀ = 0 := by
        simp [J, J₀, t₀, v]
      apply Metric.tendsto_nhds.2
      intro ε hε
      have hBall : IsOpen ({z : ℝ × Phase d | z.2 ∈ Metric.ball (0 : Phase d) (n : ℝ)} :
          Set (ℝ × Phase d)) := Metric.isOpen_ball.preimage continuous_snd
      have hBallEvent := hBall.mem_nhds hx₀
      filter_upwards [hQ.eventually (Metric.ball_mem_nhds _ hε),
        hBallEvent] with z hzQ hzX
      have hzQ' : ‖∫ s in t₀..z.1, N s ∂volume‖ < ε := by
        simpa [Metric.mem_ball, dist_zero_right] using hzQ
      have hBoundJ := localChainPrimitiveJetTimeDiffBound B hB hSmooth hBound
        a₀ t₀ z.1 n k z.2 hzX
      change dist (J z - J₀ z.2) (J (t₀, x₀) - J₀ x₀) < ε
      rw [hErr0, dist_zero_right]
      calc
        ‖J z - J₀ z.2‖ ≤ ‖∫ s in t₀..z.1, N s ∂volume‖ := by
          change ‖iteratedFDeriv ℝ k (fun y : Phase d =>
              ∫ s in a₀..z.1, B (s, y) ∂volume) z.2 -
            iteratedFDeriv ℝ k (fun y : Phase d =>
              ∫ s in a₀..t₀, B (s, y) ∂volume) z.2‖ ≤
            ‖∫ s in t₀..z.1, ‖Classical.choose (hBound n k) s‖ ∂volume‖
          exact hBoundJ
        _ < ε := hzQ'
    have hSlice : Continuous
        (fun x : Phase d => iteratedFDeriv ℝ k
          (fun y : Phase d => ∫ s in a₀..t₀, B (s, y) ∂volume) x) :=
      (localChainPrimitiveSmooth B hB hSmooth hBound a₀ t₀).continuous_iteratedFDeriv (by simp)
    have hErrPlus : ContinuousAt
        (fun z : ℝ × Phase d => (J z - J₀ z.2) + J₀ z.2) (t₀, x₀) :=
      hErr.add ((hSlice.comp continuous_snd).continuousAt)
    have hJ : ContinuousAt J (t₀, x₀) := by
      convert hErrPlus using 1
      ext z
      simp [J, J₀]
    simpa [J, t₀, x₀, v] using hJ

end GKEK.Internal.Cauchy
