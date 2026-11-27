/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffBounds
public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionPositivePartEnergy.FixedCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-!
# Smooth exhaustion cutoffs for the positive-part energy proof
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Cauchy

private def positivePartEnergyExhaustionProfile (s : ℝ) : ℝ :=
  1 - Real.smoothTransition (s - 1)

private theorem positivePartEnergyExhaustionProfileData :
    ContDiff ℝ ∞ positivePartEnergyExhaustionProfile ∧
    Antitone positivePartEnergyExhaustionProfile ∧
    (∀ s, 0 ≤ s → 0 ≤ positivePartEnergyExhaustionProfile s ∧
      positivePartEnergyExhaustionProfile s ≤ 1) ∧
    (∀ s, s ∈ Icc (0 : ℝ) 1 → positivePartEnergyExhaustionProfile s = 1) ∧
    (∀ s, 2 ≤ s → positivePartEnergyExhaustionProfile s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · change ContDiff ℝ ∞ (fun s : ℝ => 1 - Real.smoothTransition (s - 1))
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (contDiff_id.sub contDiff_const))
  · intro a b hab
    simp only [positivePartEnergyExhaustionProfile]
    have h := Real.smoothTransition.monotone (sub_le_sub_right hab 1)
    linarith
  · intro s hs
    constructor
    · dsimp [positivePartEnergyExhaustionProfile]
      linarith [Real.smoothTransition.le_one (s - 1)]
    · dsimp [positivePartEnergyExhaustionProfile]
      linarith [Real.smoothTransition.nonneg (s - 1)]
  · intro s hs
    have hs' : s - 1 ≤ 0 := by linarith [hs.2]
    simp [positivePartEnergyExhaustionProfile,
      Real.smoothTransition.zero_of_nonpos hs']
  · intro s hs
    have hs' : 1 ≤ s - 1 := by linarith
    simp [positivePartEnergyExhaustionProfile,
      Real.smoothTransition.one_of_one_le hs']

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): a fixed
sequence of smooth compactly supported Hamiltonian cutoffs exhausts phase space, while the Gibbs
(L^1) norm of their adjoint tends to zero. -/
theorem positivePartEnergySmoothExhaustion {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) :
    ∃ χ : ℕ → Phase d → ℝ,
      (∀ n, IsPhaseTest (χ n) ∧
        (∀ x, 0 ≤ χ n x ∧ χ n x ≤ 1) ∧
        Integrable (fun x => adjOp U γ ε (fun z => χ n z.2) (0, x))
          (gibbs U ε)) ∧
      (∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1)) ∧
      Tendsto (fun n => ∫ x,
        |adjOp U γ ε (fun z => χ n z.2) (0, x)| ∂gibbs U ε) atTop (𝓝 0) := by
  obtain ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩ :=
    positivePartEnergyExhaustionProfileData
  let χ₀ : ℝ → ℝ := positivePartEnergyExhaustionProfile
  let b : ContDiffBump (0 : Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : Pos d → ℝ := b.normed volume
  have hϑsmooth : ContDiff ℝ ∞ ϑ := by
    simpa [ϑ] using b.contDiff_normed (μ := volume)
  have hϑcompact : HasCompactSupport ϑ := by
    simpa [ϑ] using b.hasCompactSupport_normed (μ := volume)
  have hϑnonneg : ∀ q, 0 ≤ ϑ q := by
    intro q
    exact b.nonneg_normed (μ := volume) q
  have hϑsymm : ∀ q, ϑ (-q) = ϑ q := by
    intro q
    exact b.normed_neg (μ := volume) q
  have hϑmass : ∫ q, ϑ q ∂volume = 1 := b.integral_normed (μ := volume)
  let R : ℕ → ℝ := fun n => (n : ℝ) + 1
  let cutoff : ℕ → ℕ → Phase d → ℝ := fun n j =>
    hamiltonianCutoff χ₀ (smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩) (R n)
  let adj : ℕ → ℕ → Phase d → ℝ := fun n j x =>
    adjOp U γ ε (fun z => cutoff n j z.2) (0, x)
  let rough : ℕ → Phase d → ℝ := fun n => hamiltonianCutoff χ₀ U (R n)
  let adjLimit : ℕ → Phase d → ℝ := fun n =>
    hamiltonianCutoffLimitOperatorValue χ₀ U γ ε (R n)
  let err : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa [err] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hRone (n : ℕ) : 1 ≤ R n := by
    dsimp [R]
    exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
  have hFixed (n : ℕ) :
      (∀ j, IsPhaseTest (cutoff n j) ∧
        (∀ x, 0 ≤ cutoff n j x ∧ cutoff n j x ≤ 1) ∧
        Integrable (adj n j) (gibbs U ε)) ∧
      UniformlyConverges (cutoff n) (rough n) ∧
      Integrable (adjLimit n) (gibbs U ε) ∧
      Tendsto (fun j => ∫ x, |adj n j x - adjLimit n x| ∂gibbs U ε)
        atTop (𝓝 0) := by
    simpa [cutoff, adj, rough, adjLimit, χ₀] using
      (positivePartEnergyFixedCutoff hd U γ ε (R n) hγ hε (hRone n)
        hLip hU0 hConf χ₀ hχsmooth hχmono hχrange hχone hχzero
        ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass)
  have hSelect (n : ℕ) : ∃ j : ℕ,
      (∀ x, |cutoff n j x - rough n x| < err n) ∧
      (∫ x, |adj n j x - adjLimit n x| ∂gibbs U ε) < err n := by
    have hη : 0 < err n := by positivity [err]
    have hUniform := (hFixed n).2.1 (err n) hη
    have hL1 := (hFixed n).2.2.2
    have hUniform' : ∀ᶠ j in atTop, ∀ x, |cutoff n j x - rough n x| < err n :=
      hUniform
    have hL1' : ∀ᶠ j in atTop,
        (∫ x, |adj n j x - adjLimit n x| ∂gibbs U ε) < err n :=
      hL1.eventually (Iio_mem_nhds hη)
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hUniform'
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 hL1'
    refine ⟨max N₁ N₂, ?_, ?_⟩
    · intro x
      exact hN₁ (max N₁ N₂) (le_max_left ..) x
    · exact hN₂ (max N₁ N₂) (le_max_right ..)
  let index : ℕ → ℕ := fun n => Classical.choose (hSelect n)
  let χ : ℕ → Phase d → ℝ := fun n => cutoff n (index n)
  have hChosen (n : ℕ) := Classical.choose_spec (hSelect n)
  have hRseq : Tendsto R atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    have hRlarge : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ R n := by
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp [R]
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    filter_upwards [hRlarge] with n hn
    dsimp [R]
    linarith
  have hroughEventually (x : Phase d) : ∀ᶠ n in atTop, rough n x = 1 := by
    have hham : 0 ≤ ham U x := by
      rw [ham]
      exact add_nonneg (hU0 x.q) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (ham U x)
    have hRlarge : ∀ᶠ n : ℕ in atTop, (N : ℝ) ≤ R n := by
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp [R]
      have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    filter_upwards [hRlarge] with n hn
    have hRpos : 0 < R n := lt_of_lt_of_le zero_lt_one (hRone n)
    have harg : ham U x / R n ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg hham hRpos.le
      · rw [div_le_one hRpos]
        exact le_trans (le_of_lt hN) hn
    have hrough : rough n x = 1 := by
      change χ₀ (ham U x / R n) = 1
      exact hχone _ harg
    exact hrough
  refine ⟨χ, ?_, ?_, ?_⟩
  · intro n
    have hprops := (hFixed n).1 (index n)
    refine ⟨hprops.1, ?_, ?_⟩
    · simpa [χ] using hprops.2.1
    · simpa [χ, adj] using hprops.2.2
  · intro x
    apply Metric.tendsto_atTop.2
    intro η hη
    have hev : ∀ᶠ n in atTop, dist (χ n x) 1 < η := by
      filter_upwards [herr.eventually (Iio_mem_nhds hη), hroughEventually x]
        with n hn hrough
      have hclose := (hChosen n).1 x
      rw [hrough] at hclose
      simpa [Real.dist_eq] using hclose.trans hn
    exact eventually_atTop.1 hev
  · have htail : Tendsto
        (fun r : ℝ => ∫ x,
          |hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ∂gibbs U ε)
        atTop (𝓝 0) := by
      obtain ⟨_, _, hBounds⟩ :=
        kineticCutoffBounds hd γ ε hγ hε χ₀ hχsmooth hχmono hχrange hχone hχzero
      simpa using (hBounds U hLip hU0 hConf 1 (by norm_num)).2.2.2
    have htailSeq : Tendsto (fun n => ∫ x, |adjLimit n x| ∂gibbs U ε)
        atTop (𝓝 0) := by
      change Tendsto (fun n =>
        (fun r : ℝ => ∫ x,
          |hamiltonianCutoffLimitOperatorValue χ₀ U γ ε r x| ∂gibbs U ε) (R n))
        atTop (𝓝 0)
      exact htail.comp hRseq
    have hupper : Tendsto (fun n => err n + ∫ x, |adjLimit n x| ∂gibbs U ε)
        atTop (𝓝 0) := by simpa only [zero_add] using herr.add htailSeq
    have hbound (n : ℕ) :
        ∫ x, |adj n (index n) x| ∂gibbs U ε ≤
          err n + ∫ x, |adjLimit n x| ∂gibbs U ε := by
      have hAj := (hFixed n).1 (index n) |>.2.2
      have hAr := (hFixed n).2.2.1
      have hDiff : Integrable (fun x => adj n (index n) x - adjLimit n x)
          (gibbs U ε) := hAj.sub hAr
      have hAjAbs : Integrable (fun x => |adj n (index n) x|) (gibbs U ε) := by
        simpa only [Real.norm_eq_abs] using hAj.norm
      have hArAbs : Integrable (fun x => |adjLimit n x|) (gibbs U ε) := by
        simpa only [Real.norm_eq_abs] using hAr.norm
      have hDiffAbs : Integrable
          (fun x => |adj n (index n) x - adjLimit n x|) (gibbs U ε) := by
        simpa only [Real.norm_eq_abs] using hDiff.norm
      have hpoint (x : Phase d) :
          |adj n (index n) x| ≤
            |adj n (index n) x - adjLimit n x| + |adjLimit n x| := by
        calc
          |adj n (index n) x| =
              |(adj n (index n) x - adjLimit n x) + adjLimit n x| := by
                congr 1
                ring
          _ ≤ _ := abs_add_le _ _
      have hmono := integral_mono_ae hAjAbs (hDiffAbs.add hArAbs)
        (ae_of_all (gibbs U ε) hpoint)
      have hadd := integral_add hDiffAbs hArAbs
      have hadd' :
          ∫ x, |adj n (index n) x - adjLimit n x| + |adjLimit n x| ∂gibbs U ε =
            (∫ x, |adj n (index n) x - adjLimit n x| ∂gibbs U ε) +
              ∫ x, |adjLimit n x| ∂gibbs U ε := by
        simpa only [Pi.add_apply] using hadd
      calc
        ∫ x, |adj n (index n) x| ∂gibbs U ε ≤
            ∫ x, |adj n (index n) x - adjLimit n x| + |adjLimit n x| ∂gibbs U ε := by
              simpa only [Pi.add_apply] using hmono
        _ = (∫ x, |adj n (index n) x - adjLimit n x| ∂gibbs U ε) +
              ∫ x, |adjLimit n x| ∂gibbs U ε := hadd'
        _ ≤ err n + ∫ x, |adjLimit n x| ∂gibbs U ε := by
          linarith [le_of_lt (hChosen n).2]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
      (Filter.Eventually.of_forall hbound)

end GKEK.Internal.Cauchy

end
