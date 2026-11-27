/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff.SmoothLebesguePairing

/-!
# Limit passage for the Lebesgue pairing of kinetic operators
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

private theorem cauchyLebesgueCompactSupportBound {α E : Type*} [TopologicalSpace α]
    [T2Space α] [NormedAddCommGroup E] {f : α → E} (hf : Continuous f)
    (hcompact : HasCompactSupport f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  have hK : IsCompact (tsupport f) := hcompact
  obtain ⟨C, hC⟩ := hK.bddAbove_image (f := fun x => ‖f x‖) hf.continuousOn.norm
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · have hfx : ‖f x‖ ∈ (fun x => ‖f x‖) '' tsupport f := ⟨x, hx, rfl⟩
    exact (hC hfx).trans (le_max_left _ _)
  · have hzero : f x = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
    simp [hzero]

private theorem cauchyLebesgueL2Holder {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f (2 : ℝ≥0∞) μ) (hg : MemLp g (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f (2 : ℝ≥0∞) μ).toReal * (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  have hfLp : lpNorm f (2 : ℝ≥0∞) μ =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hf.aestronglyMeasurable]
    norm_num
  have hgLp : lpNorm g (2 : ℝ≥0∞) μ =
      (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (μ := μ) (by norm_num) (by norm_num) hg.aestronglyMeasurable]
    norm_num
  calc
    ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤ lpNorm f (2 : ℝ≥0∞) μ * lpNorm g (2 : ℝ≥0∞) μ := by
      rw [hfLp, hgLp]
      exact h
    _ = (eLpNorm f (2 : ℝ≥0∞) μ).toReal *
        (eLpNorm g (2 : ℝ≥0∞) μ).toReal := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]

/-- A step in the proof of equation (ca:eq:kinetic-cauchy-cutoff); pass the smooth Lebesgue pairing
to the cutoff operator limit. -/
theorem kineticCauchyLebesguePairingLimit {d : ℕ} (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (g : ℕ → Phase d → ℝ) (gLimit F : Phase d → ℝ)
    (hg : ∀ j, IsPhaseTest (g j)) (hgu : UniformlyConverges g gLimit)
    (hF : AEStronglyMeasurable F volume) (direction : KineticOperatorDirection)
    (hL2 : ∀ η : ℝ≥0∞, 0 < η → ∃ N : ℕ, ∀ j ≥ N,
      eLpNorm (fun x =>
        (if direction = .forward then GKEK.generator U γ ε (fun z => g j z.2) (0, x)
         else GKEK.adjOp U γ ε (fun z => g j z.2) (0, x)) - F x) 2 volume < η) :
    ∀ ψ : Phase d → ℝ, IsPhaseTest ψ →
      (∫ x, F x * ψ x ∂volume) =
        ∫ x, gLimit x * phaseLebesgueAdjointFor direction U γ ε ψ x ∂volume := by
  intro ψ hψ
  let A : ℕ → Phase d → ℝ := fun j x =>
    if direction = .forward then GKEK.generator U γ ε (fun z => g j z.2) (0, x)
    else GKEK.adjOp U γ ε (fun z => g j z.2) (0, x)
  let B : Phase d → ℝ := phaseLebesgueAdjointFor direction U γ ε ψ
  let L : ℕ → ℝ := fun j => ∫ x, A j x * ψ x ∂volume
  let R : ℕ → ℝ := fun j => ∫ x, g j x * B x ∂volume
  have hψcont : Continuous ψ := hψ.1.continuous
  obtain ⟨Cψ, hCψ0, hCψ⟩ := cauchyLebesgueCompactSupportBound hψcont hψ.2
  have hψmem : MemLp ψ (2 : ℝ≥0∞) volume :=
    hψ.2.memLp_of_bound hψcont.aestronglyMeasurable Cψ
      (Filter.Eventually.of_forall hCψ)
  have hsmooth (j : ℕ) :=
    kineticCauchySmoothLebesguePairing U γ ε hγ hε hLip (g j) ψ (hg j) hψ direction
  have hAmem (j : ℕ) : MemLp (A j) (2 : ℝ≥0∞) volume := by
    simpa [A] using (hsmooth j).1
  have hBint : Integrable B volume := by
    simpa [B] using (hsmooth 0).2.1
  have hpair (j : ℕ) : L j = R j := by
    simpa [L, R, A, B] using (hsmooth j).2.2.2
  have hErrNorm : Tendsto (fun j => eLpNorm (fun x => A j x - F x)
      (2 : ℝ≥0∞) volume) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      filter_upwards with j
      exact lt_of_lt_of_le ha bot_le
    · intro η hη
      obtain ⟨N, hN⟩ := hL2 η hη
      filter_upwards [eventually_atTop.2 ⟨N, hN⟩] with j hj
      simpa [A] using hj
  obtain ⟨N₀, hN₀⟩ := hL2 1 (by norm_num)
  have hErrN₀Meas : AEStronglyMeasurable (fun x => A N₀ x - F x) volume :=
    (hAmem N₀).aestronglyMeasurable.sub hF
  have hErrN₀ : MemLp (fun x => A N₀ x - F x) (2 : ℝ≥0∞) volume := by
    have hlt := hN₀ N₀ le_rfl
    have hltE : eLpNorm (fun x => A N₀ x - F x) (2 : ℝ≥0∞) volume < ∞ := by
      simpa [A] using lt_trans hlt (by norm_num)
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hErrN₀Meas]
    have hltE' := hltE
    rw [eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hErrN₀Meas] at hltE'
    exact hltE'
  have hFmem : MemLp F (2 : ℝ≥0∞) volume := by
    have h := (hAmem N₀).sub hErrN₀
    have hfun : (fun x => A N₀ x - (A N₀ x - F x)) = F := by
      funext x
      ring
    rw [← hfun]
    exact h
  have hFψint : Integrable (fun x => F x * ψ x) volume := by
    exact memLp_one_iff_integrable.mp
      (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hFmem hψmem)
  have hψReal : Tendsto (fun j =>
      (eLpNorm (fun x => A j x - F x) (2 : ℝ≥0∞) volume).toReal) atTop (𝓝 0) := by
    change Tendsto (ENNReal.toReal ∘ fun j =>
      eLpNorm (fun x => A j x - F x) 2 volume) atTop (𝓝 (ENNReal.toReal 0))
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hErrNorm
  have hLprod : Tendsto (fun j =>
      (eLpNorm ψ (2 : ℝ≥0∞) volume).toReal *
        (eLpNorm (fun x => A j x - F x) (2 : ℝ≥0∞) volume).toReal)
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hψReal)
  have hLdist (j : ℕ) : dist (L j) (∫ x, F x * ψ x ∂volume) ≤
      (eLpNorm ψ (2 : ℝ≥0∞) volume).toReal *
        (eLpNorm (fun x => A j x - F x) (2 : ℝ≥0∞) volume).toReal := by
    have hAψint : Integrable (fun x => A j x * ψ x) volume := by
      exact memLp_one_iff_integrable.mp
        (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) (hAmem j) hψmem)
    have hErrmem : MemLp (fun x => A j x - F x) (2 : ℝ≥0∞) volume := by
      rw [memLp_iff]
      exact (hAmem j).sub hFmem |>.eLpNorm_lt_top
    have hErrψint : Integrable (fun x => (A j x - F x) * ψ x) volume := by
      exact memLp_one_iff_integrable.mp
        (MemLp.mul (hpqr := ENNReal.HolderConjugate.instTwoTwo) hErrmem hψmem)
    have hsub : (∫ x, A j x * ψ x ∂volume) -
        (∫ x, F x * ψ x ∂volume) = ∫ x, (A j x - F x) * ψ x ∂volume := by
      calc
        _ = ∫ x, (A j x * ψ x - F x * ψ x) ∂volume :=
          (integral_sub hAψint hFψint).symm
        _ = ∫ x, (A j x - F x) * ψ x ∂volume := by
          congr 1
          funext x
          ring
    rw [Real.dist_eq]
    calc
      dist (L j) (∫ x, F x * ψ x ∂volume) =
          ‖L j - ∫ x, F x * ψ x ∂volume‖ := by
        rw [Real.dist_eq, Real.norm_eq_abs]
      _ = ‖∫ x, (A j x - F x) * ψ x ∂volume‖ := by
        change ‖(∫ x, A j x * ψ x ∂volume) -
          (∫ x, F x * ψ x ∂volume)‖ = _
        rw [hsub]
      _ ≤ ∫ x, ‖(A j x - F x) * ψ x‖ ∂volume := norm_integral_le_integral_norm _
      _ = ∫ x, ‖A j x - F x‖ * ‖ψ x‖ ∂volume := by
        congr 1
        funext x
        rw [norm_mul]
      _ ≤ _ := by
        simpa [mul_comm] using cauchyLebesgueL2Holder hErrmem hψmem
  have hL : Tendsto L atTop (𝓝 (∫ x, F x * ψ x ∂volume)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    filter_upwards [hLprod.eventually (Iio_mem_nhds hδ)] with j hj
    exact (hLdist j).trans_lt (by simpa using hj)
  have hUniform : TendstoUniformly g gLimit atTop := by
    intro V hV
    obtain ⟨η, hη, hVη⟩ := Metric.mem_uniformity_dist.mp hV
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hgu η hη)
    filter_upwards [eventually_atTop.2 ⟨N, hN⟩] with j hj
    intro x
    apply hVη
    calc
      dist (gLimit x) (g j x) = |gLimit x - g j x| := Real.dist_eq _ _
      _ = |g j x - gLimit x| := abs_sub_comm _ _
      _ < η := hj x
  have hLimitCont : Continuous gLimit :=
    hUniform.continuous (Filter.Frequently.of_forall fun j => (hg j).1.continuous)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hgu 1 (by norm_num))
  obtain ⟨Cg, hCg0, hCg⟩ :=
    cauchyLebesgueCompactSupportBound ((hg N₁).1.continuous) (hg N₁).2
  have hLimitBound : ∀ x, ‖gLimit x‖ ≤ Cg + 1 := by
    intro x
    have hclose := hN₁ N₁ le_rfl x
    have hcloseNorm : ‖g N₁ x - gLimit x‖ < 1 := by
      simpa [Real.norm_eq_abs] using hclose
    calc
      ‖gLimit x‖ = ‖(gLimit x - g N₁ x) + g N₁ x‖ := by congr 1; ring
      _ ≤ ‖gLimit x - g N₁ x‖ + ‖g N₁ x‖ := norm_add_le _ _
      _ = ‖g N₁ x - gLimit x‖ + ‖g N₁ x‖ := by rw [norm_sub_rev]
      _ ≤ 1 + Cg := add_le_add hcloseNorm.le (hCg x)
      _ = Cg + 1 := by ring
  have hLimitInt : Integrable (fun x => gLimit x * B x) volume := by
    exact hBint.bdd_mul hLimitCont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hLimitBound x)
  let M : ℝ := ∫ x, ‖B x‖ ∂volume
  have hM0 : 0 ≤ M := by
    dsimp [M]
    change 0 ≤ ∫ x, ‖B x‖ ∂volume
    exact integral_nonneg (fun x => norm_nonneg (B x))
  have hR : Tendsto R atTop (𝓝 (∫ x, gLimit x * B x ∂volume)) := by
    apply Metric.tendsto_nhds.2
    intro δ hδ
    let η : ℝ := δ / (M + 1)
    have hMden : 0 < M + 1 := by linarith
    have hη : 0 < η := div_pos hδ hMden
    have hηM : η * M < δ := by
      dsimp [η]
      calc
        δ / (M + 1) * M < δ / (M + 1) * (M + 1) := by
          apply mul_lt_mul_of_pos_left _ (div_pos hδ hMden)
          linarith
        _ = δ := by field_simp
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hgu η hη)
    filter_upwards [eventually_atTop.2 ⟨N, hN⟩] with j hj
    have hclose (x : Phase d) : ‖g j x - gLimit x‖ ≤ η := by
      rw [Real.norm_eq_abs]
      exact (hj x).le
    have hgjBound (x : Phase d) : ‖g j x‖ ≤ Cg + 1 + η := by
      calc
        ‖g j x‖ = ‖(g j x - gLimit x) + gLimit x‖ := by congr 1; ring
        _ ≤ ‖g j x - gLimit x‖ + ‖gLimit x‖ := norm_add_le _ _
        _ ≤ η + (Cg + 1) := add_le_add (hclose x) (hLimitBound x)
        _ = Cg + 1 + η := by ring
    have hgjInt : Integrable (fun x => g j x * B x) volume :=
      hBint.bdd_mul ((hg j).1.continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs]
          exact hgjBound x)
    have hsub : (∫ x, g j x * B x ∂volume) -
        (∫ x, gLimit x * B x ∂volume) =
          ∫ x, (g j x * B x - gLimit x * B x) ∂volume :=
      (integral_sub hgjInt hLimitInt).symm
    have hDiffInt : Integrable (fun x => (g j x - gLimit x) * B x) volume :=
      hBint.bdd_mul ((hg j).1.continuous.sub hLimitCont).aestronglyMeasurable
        (Filter.Eventually.of_forall hclose)
    have hsubProd : (∫ x, (g j x * B x - gLimit x * B x) ∂volume) =
        ∫ x, (g j x - gLimit x) * B x ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      ring
    have hmajor : Integrable (fun x => η * ‖B x‖) volume := by
      simpa [mul_comm] using (hBint.norm.const_mul η)
    have hnorm : ‖∫ x, g j x * B x ∂volume -
        ∫ x, gLimit x * B x ∂volume‖ ≤ η * M := by
      calc
        ‖(∫ x, g j x * B x ∂volume) -
            (∫ x, gLimit x * B x ∂volume)‖ =
              ‖∫ x, (g j x * B x - gLimit x * B x) ∂volume‖ := by rw [hsub]
        _ = ‖∫ x, (g j x - gLimit x) * B x ∂volume‖ := by
          rw [hsubProd]
        _ ≤ ∫ x, ‖(g j x - gLimit x) * B x‖ ∂volume :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ x, η * ‖B x‖ ∂volume := integral_mono_ae
          hDiffInt.norm hmajor
          (Filter.Eventually.of_forall fun x => by
            change ‖(g j x - gLimit x) * B x‖ ≤ η * ‖B x‖
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hclose x) (norm_nonneg (B x)))
        _ = η * M := by
          dsimp [M]
          rw [integral_const_mul]
    rw [Real.dist_eq]
    exact hnorm.trans_lt hηM
  have hRfromL : Tendsto R atTop (𝓝 (∫ x, F x * ψ x ∂volume)) :=
    hL.congr' (Filter.Eventually.of_forall fun j => hpair j)
  have hlimits := tendsto_nhds_unique hRfromL hR
  simpa [B] using hlimits

end GKEK.Internal.Cauchy
