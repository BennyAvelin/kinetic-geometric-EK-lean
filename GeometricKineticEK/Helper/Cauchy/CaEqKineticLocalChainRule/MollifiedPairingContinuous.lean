/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionMollifiedEndpoints
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of mollified nonlinear pairings -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private instance instCauchyKineticLocalChainRuleMollifiedPairingContinuousPhaseVolumeNegInvariant
    {d : ℕ} : Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private theorem kineticLocalChainRuleMollifiedPairingContinuous_gibbsLeVolume {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hU0 : ∀ q, 0 ≤ U q) :
    GKEK.gibbs U ε ≤ volume := by
  change volume.withDensity
    (fun x : Phase d => ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤ volume
  calc
    _ ≤ volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q)
          (div_nonneg (sq_nonneg ‖x.p‖) (by positivity))
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hham) hε.le
    _ = volume := withDensity_one

/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule): the compactly supported Gibbs
pairing of a continuous nonlinearity of the spatially mollified representative is continuous on the
closed time strip. -/
theorem kineticLocalChainRuleMollifiedPairingContinuous {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (u : ℝ → Phase d → ℝ)
    (hrep : WeaklyContinuousL2OnStrip U ε T u) (χ : Phase d → ℝ)
    (hχ : GKEK.IsPhaseTest χ) (β : ℝ → ℝ) (hβ : Continuous β)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {r : ℝ // 0 < r})
    (M : ℝ)
    (hbound : ∀ t ∈ Icc 0 T,
      ∀ᵐ x ∂(volume.restrict (Metric.cthickening δ.1 (tsupport χ))),
        ‖u t x‖ ≤ M) :
    ContinuousOn
      (fun t => ∫ x, χ x * β (phaseMollify φ δ (u t) x) ∂GKEK.gibbs U ε)
      (Icc 0 T) := by
  classical
  let μ : Measure (Phase d) := GKEK.gibbs U ε
  let K : Set (Phase d) := tsupport χ
  let D : Set (Phase d) := Metric.cthickening δ.1 K
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hK : IsCompact K := by
    exact hχ.2
  have hDmeas : MeasurableSet D := by
    dsimp [D]
    exact Metric.isClosed_cthickening.measurableSet
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcont : Continuous k := by
    dsimp [k]
    exact hkernel.1.1.continuous
  have hkcompact : HasCompactSupport k := by
    dsimp [k]
    exact hkernel.1.2
  have hkNormInt : Integrable (fun y : Phase d => ‖k y‖) volume :=
    (continuous_norm.comp hkcont).integrable_of_hasCompactSupport hkcompact.norm
  let C : ℝ := max M 0
  have hCnonneg : 0 ≤ C := le_max_right _ _
  let B : ℝ := C * ∫ y, ‖k y‖ ∂volume
  have hBnonneg : 0 ≤ B := by
    apply mul_nonneg hCnonneg
    exact integral_nonneg fun y => norm_nonneg (k y)
  have hkernelInsideD (x : Phase d) (hx : x ∈ K) (y : Phase d)
      (hne : k (x - y) ≠ 0) : y ∈ D := by
    have harg : x - y ∈ tsupport k := subset_tsupport k hne
    have hball := hkernel.2.1 harg
    have hdist0 : dist (x - y) 0 ≤ δ.1 := Metric.mem_closedBall.mp hball
    have hdist : dist y x ≤ δ.1 := by
      simpa [dist_eq_norm, norm_sub_rev] using hdist0
    exact Metric.mem_cthickening_of_dist_le y x δ.1 K hx hdist
  have hshiftNormInt (x : Phase d) :
      Integrable (fun y : Phase d => ‖k (x - y)‖) volume := by
    have hcomp : Continuous (fun y : Phase d => x - y) := by fun_prop
    have hsupport : tsupport (fun y : Phase d => k (x - y)) ⊆
        Metric.closedBall x δ.1 := by
      have hpre : tsupport (fun y : Phase d => k (x - y)) ⊆
          (fun y : Phase d => x - y) ⁻¹' tsupport k :=
        tsupport_comp_subset_preimage k hcomp
      intro y hy
      have hball := hkernel.2.1 (hpre hy)
      have hnorm : ‖x - y‖ ≤ δ.1 := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp hball
      rw [Metric.mem_closedBall, dist_eq_norm]
      simpa [norm_sub_rev] using hnorm
    have hcompact : HasCompactSupport (fun y : Phase d => k (x - y)) :=
      (isCompact_closedBall x δ.1).of_isClosed_subset (isClosed_tsupport _) hsupport
    have hcont : Continuous (fun y : Phase d => ‖k (x - y)‖) :=
      continuous_norm.comp (hkcont.comp hcomp)
    exact hcont.integrable_of_hasCompactSupport hcompact.norm
  have hconvBound : ∀ t ∈ Icc 0 T, ∀ x ∈ K,
      ‖phaseMollify φ δ (u t) x‖ ≤ B := by
    intro t ht x hx
    have hboundVol : ∀ᵐ y ∂volume, y ∈ D → ‖u t y‖ ≤ M :=
      (ae_restrict_iff' hDmeas).mp (hbound t ht)
    have hdom : ∀ᵐ y ∂volume,
        ‖u t y * k (x - y)‖ ≤ C * ‖k (x - y)‖ := by
      filter_upwards [hboundVol] with y hy
      by_cases hyD : y ∈ D
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          (le_trans (hy hyD) (le_max_left M 0)) (norm_nonneg _)
      · have hkzero : k (x - y) = 0 := by
          by_contra hkzero
          exact hyD (hkernelInsideD x hx y hkzero)
        simp [hkzero]
    change ‖∫ y, u t y * k (x - y) ∂volume‖ ≤ B
    calc
      ‖∫ y, u t y * k (x - y) ∂volume‖ ≤
          ∫ y, C * ‖k (x - y)‖ ∂volume :=
        norm_integral_le_of_norm_le ((hshiftNormInt x).const_mul C) hdom
      _ = C * ∫ y, ‖k (x - y)‖ ∂volume := by rw [integral_const_mul]
      _ = B := by
        dsimp [B]
        congr 1
        exact integral_sub_left_eq_self (fun y : Phase d => ‖k y‖) volume x
  obtain ⟨Bβ₀, hBβ₀⟩ :=
    (isCompact_Icc : IsCompact (Icc (-B) B)).exists_bound_of_continuousOn
      hβ.continuousOn
  let Bβ : ℝ := max Bβ₀ 0
  have hBβnonneg : 0 ≤ Bβ := le_max_right _ _
  have hβBound : ∀ y ∈ Icc (-B) B, ‖β y‖ ≤ Bβ := by
    intro y hy
    exact le_trans (hBβ₀ y hy) (le_max_left _ _)
  obtain ⟨Cχ₀, hCχ₀⟩ := hK.exists_bound_of_continuousOn hχ.1.continuous.continuousOn
  let Cχ : ℝ := max Cχ₀ 0
  have hCχnonneg : 0 ≤ Cχ := le_max_right _ _
  have hχBound : ∀ x ∈ K, ‖χ x‖ ≤ Cχ := by
    intro x hx
    exact le_trans (hCχ₀ x hx) (le_max_left _ _)
  let bound : Phase d → ℝ := fun x => ‖χ x‖ * Bβ
  have hGibbsLeVolume : GKEK.gibbs U ε ≤ volume :=
    kineticLocalChainRuleMollifiedPairingContinuous_gibbsLeVolume U ε hε hU0
  have hboundVolume : Integrable bound volume := by
    have hχnormCont : Continuous (fun x : Phase d => ‖χ x‖) :=
      continuous_norm.comp hχ.1.continuous
    have hχnormCompact : HasCompactSupport (fun x : Phase d => ‖χ x‖) := hχ.2.norm
    exact (hχnormCont.mul continuous_const).integrable_of_hasCompactSupport
      hχnormCompact.mul_right
  have hboundGibbs : Integrable bound μ := by
    dsimp [μ]
    exact hboundVolume.mono_measure hGibbsLeVolume
  have hpairBound : ∀ t ∈ Icc 0 T, ∀ x,
      ‖χ x * β (phaseMollify φ δ (u t) x)‖ ≤ bound x := by
    intro t ht x
    by_cases hx : x ∈ K
    · have hval : phaseMollify φ δ (u t) x ∈ Icc (-B) B := by
        apply abs_le.mp
        simpa [Real.norm_eq_abs] using hconvBound t ht x hx
      have hβx := hβBound _ hval
      change ‖χ x * β (phaseMollify φ δ (u t) x)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hβx (norm_nonneg _)
    · have hχx : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [bound, hχx]
  let F : ℝ → Phase d → ℝ := fun t x => χ x * β (phaseMollify φ δ (u t) x)
  have htimeContinuous (t : ℝ) (ht : t ∈ Icc 0 T) (x : Phase d) :
      ContinuousWithinAt (fun s => F s x) (Icc 0 T) t := by
    change ContinuousWithinAt
      (fun s => χ x * β (phaseMollify φ δ (u s) x)) (Icc 0 T) t
    have hmoll : ContinuousWithinAt
        (fun s => phaseMollify φ δ (u s) x) (Icc 0 T) t :=
      (pdeKineticEvolutionMollifiedEndpoints_sliceTimeContinuous
        U ε T hε hLip u hrep φ hφ δ x).continuousWithinAt ht
    have hβmoll : ContinuousWithinAt
        (fun s => β (phaseMollify φ δ (u s) x)) (Icc 0 T) t :=
      hβ.continuousWithinAt.comp hmoll (by
        intro s hs
        exact Set.mem_univ _)
    exact continuousWithinAt_const.mul hβmoll
  have hspaceContinuous (t : ℝ) (ht : t ∈ Icc 0 T) : Continuous (F t) := by
    change Continuous (fun x => χ x * β (phaseMollify φ δ (u t) x))
    have hsmooth := pdeKineticEvolutionMollifiedEndpoints_sliceSmooth
      U ε T hε hLip hU0 u hrep φ hφ δ t ht
    exact hχ.1.continuous.mul (hβ.comp hsmooth.continuous)
  refine ?_
  intro t ht
  change Tendsto (fun s => ∫ x, F s x ∂μ) (𝓝[Icc 0 T] t)
    (𝓝 (∫ x, F t x ∂μ))
  have hFmeas : ∀ᶠ s in 𝓝[Icc 0 T] t, AEStronglyMeasurable (F s) μ := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hspaceContinuous s hs).measurable.aestronglyMeasurable
  have hboundEvent : ∀ᶠ s in 𝓝[Icc 0 T] t,
      ∀ᵐ x ∂μ, ‖F s x‖ ≤ bound x := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ (hpairBound s hs)
  have hpointwise : ∀ᵐ x ∂μ,
      Tendsto (fun s => F s x) (𝓝[Icc 0 T] t) (𝓝 (F t x)) :=
    ae_of_all _ fun x => (htimeContinuous t ht x).tendsto
  exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound
    hFmeas hboundEvent hboundGibbs hpointwise

end GKEK.Internal.Cauchy

end
