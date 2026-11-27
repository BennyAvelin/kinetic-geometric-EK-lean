/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemRenormSmoothConvexLimit
public import GeometricKineticEK.Helper.Regularity.KrSecSettingFluxOperations
public import GeometricKineticEK.Helper.Std.StdSobolevChainRule

/-! # Positive-part renormalization limit

The positive part step in the proof of the renormalization lemma. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace Metric TestFunction
open scoped ContDiff ENNReal Convolution Distributions

namespace GKEK.Internal.Regularity

private def positivePartTransitionApprox (δ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)

private theorem positivePartTransitionApprox_hasDerivAt (δ t : ℝ) :
    HasDerivAt (positivePartTransitionApprox δ)
      (Real.smoothTransition (t / δ)) t := by
  apply intervalIntegral.integral_hasDerivAt_right
  · change IntervalIntegrable (fun s : ℝ => Real.smoothTransition (s / δ)) volume 0 t
    exact (Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).intervalIntegrable 0 t
  · exact Continuous.stronglyMeasurableAtFilter
      (f := fun s : ℝ => Real.smoothTransition (s / δ))
      (Real.smoothTransition.continuous.comp (continuous_id.div_const δ)) volume (𝓝 t)
  · exact (Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).continuousAt

private theorem positivePartTransitionApprox_deriv (δ : ℝ) :
    deriv (positivePartTransitionApprox δ) = fun t => Real.smoothTransition (t / δ) := by
  funext t
  exact (positivePartTransitionApprox_hasDerivAt δ t).deriv

private theorem positivePartTransitionApprox_contDiff_two (δ : ℝ) :
    ContDiff ℝ 2 (positivePartTransitionApprox δ) := by
  have hderiv : ContDiff ℝ 1 (deriv (positivePartTransitionApprox δ)) := by
    rw [positivePartTransitionApprox_deriv]
    exact Real.smoothTransition.contDiff.comp (contDiff_id.div_const δ)
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨?_, ?_, hderiv⟩
  · exact fun t => (positivePartTransitionApprox_hasDerivAt δ t).differentiableAt
  · norm_num

private theorem positivePartTransitionApprox_mono (δ : ℝ) (_hδ : 0 < δ) :
    Monotone (positivePartTransitionApprox δ) := by
  intro x y hxy
  have hnonneg : 0 ≤ ∫ t in x..y, Real.smoothTransition (t / δ) :=
    intervalIntegral.integral_nonneg hxy (fun _ _ => Real.smoothTransition.nonneg _)
  have hsplit : (∫ t in (0 : ℝ)..x, Real.smoothTransition (t / δ)) +
      ∫ t in x..y, Real.smoothTransition (t / δ) =
        ∫ t in (0 : ℝ)..y, Real.smoothTransition (t / δ) :=
    intervalIntegral.integral_add_adjacent_intervals
      ((Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).intervalIntegrable 0 x)
      ((Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).intervalIntegrable x y)
  change (∫ t in (0 : ℝ)..x, Real.smoothTransition (t / δ)) ≤
    ∫ t in (0 : ℝ)..y, Real.smoothTransition (t / δ)
  linarith

private theorem positivePartTransitionApprox_derivativeMono (δ : ℝ) (hδ : 0 < δ) :
    Monotone (deriv (positivePartTransitionApprox δ)) := by
  rw [positivePartTransitionApprox_deriv]
  exact Real.smoothTransition.monotone.comp (fun _ _ hxy => div_le_div_of_nonneg_right hxy hδ.le)

private theorem positivePartTransitionApprox_convex (δ : ℝ) (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (positivePartTransitionApprox δ) := by
  apply Monotone.convexOn_univ_of_deriv
  · intro x
    exact (positivePartTransitionApprox_hasDerivAt δ x).differentiableAt
  · exact positivePartTransitionApprox_derivativeMono δ hδ

private theorem positivePartTransitionApprox_deriv_nonneg (δ t : ℝ) :
    0 ≤ deriv (positivePartTransitionApprox δ) t := by
  rw [positivePartTransitionApprox_deriv]
  exact Real.smoothTransition.nonneg _

private theorem positivePartTransitionApprox_deriv_le_one (δ t : ℝ) :
    deriv (positivePartTransitionApprox δ) t ≤ 1 := by
  rw [positivePartTransitionApprox_deriv]
  exact Real.smoothTransition.le_one _

private theorem deriv_smoothTransition_eq_zero_of_neg {x : ℝ} (hx : x < 0) :
    deriv Real.smoothTransition x = 0 := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact Real.smoothTransition.zero_of_nonpos hy.le
  have hderiv : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hτ.differentiable (by simp) x).hasDerivAt
  exact (hderiv.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const x 0)

private theorem deriv_smoothTransition_eq_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    deriv Real.smoothTransition x = 0 := by
  have hτ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have heq : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.smoothTransition.one_of_one_le hy.le
  have hderiv : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x :=
    (hτ.differentiable (by simp) x).hasDerivAt
  exact (hderiv.congr_of_eventuallyEq heq.symm).unique (hasDerivAt_const x 1)

private theorem smoothTransition_deriv_hasCompactSupport :
    HasCompactSupport (deriv Real.smoothTransition) := by
  exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc (by
    intro x hx
    by_contra hxI
    have hxout : x < 0 ∨ 1 < x := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hxI
      exact hxI
    rcases hxout with hneg | hone
    · exact (Function.mem_support.mp hx) (deriv_smoothTransition_eq_zero_of_neg hneg)
    · exact (Function.mem_support.mp hx) (deriv_smoothTransition_eq_zero_of_one_lt hone))

private theorem smoothTransition_deriv_bounded :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).continuous_deriv
      (by norm_num)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support smoothTransition_deriv_hasCompactSupport
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have h := hC x
  simpa [Real.norm_eq_abs] using h.trans (le_max_left C 0)

private theorem positivePartTransitionApprox_deriv2_formula (δ t : ℝ) :
    deriv (deriv (positivePartTransitionApprox δ)) t =
      deriv Real.smoothTransition (t / δ) / δ := by
  rw [positivePartTransitionApprox_deriv]
  have hτ : DifferentiableAt ℝ Real.smoothTransition (t / δ) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).differentiable
      (by simp) _
  have hcomp := hτ.hasDerivAt.comp t (hasDerivAt_id t |>.div_const δ)
  convert hcomp.deriv using 1 <;> simp [Function.comp_def, div_eq_mul_inv]

private theorem positivePartTransitionApprox_deriv2_nonneg (δ : ℝ) (hδ : 0 < δ)
    (t : ℝ) : 0 ≤ deriv (deriv (positivePartTransitionApprox δ)) t := by
  rw [positivePartTransitionApprox_deriv2_formula]
  exact div_nonneg (Real.smoothTransition.monotone.deriv_nonneg (x := t / δ)) hδ.le

private theorem positivePartTransitionApprox_deriv2_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      |deriv (deriv (positivePartTransitionApprox δ)) t| ≤ C := by
  obtain ⟨C, hC, hCb⟩ := smoothTransition_deriv_bounded
  refine ⟨C / δ, div_nonneg hC hδ.le, fun t => ?_⟩
  rw [positivePartTransitionApprox_deriv2_formula]
  rw [abs_div, abs_of_pos hδ]
  exact div_le_div_of_nonneg_right (hCb (t / δ)) hδ.le

private theorem positivePartTransitionApprox_value_error (δ : ℝ) (hδ : 0 < δ)
    (t : ℝ) :
    |positivePartTransitionApprox δ t - max t 0| ≤ δ := by
  rcases le_or_gt t 0 with ht | ht
  · have hzero : positivePartTransitionApprox δ t = 0 := by
      unfold positivePartTransitionApprox
      rw [intervalIntegral.integral_congr]
      · rw [intervalIntegral.integral_zero]
      · intro s hs
        rw [Set.uIcc_of_ge ht] at hs
        exact Real.smoothTransition.zero_of_nonpos
          (div_nonpos_iff.mpr (Or.inr ⟨hs.2, hδ.le⟩))
    rw [hzero, max_eq_right ht]
    simpa using hδ.le
  · rw [max_eq_left ht.le]
    have hcontInt : IntervalIntegrable (fun s => Real.smoothTransition (s / δ)) volume 0 t :=
      (Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).intervalIntegrable 0 t
    have hupper : positivePartTransitionApprox δ t ≤ t := by
      unfold positivePartTransitionApprox
      calc
        ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ) ≤
            ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht.le hcontInt (intervalIntegrable_const)
            (fun _ _ => Real.smoothTransition.le_one _)
        _ = t := by simp
    have hlower : t - δ ≤ positivePartTransitionApprox δ t := by
      by_cases htd : t ≤ δ
      · have hnonneg : 0 ≤ positivePartTransitionApprox δ t := by
          unfold positivePartTransitionApprox
          exact intervalIntegral.integral_nonneg ht.le (fun _ _ => Real.smoothTransition.nonneg _)
        linarith
      · have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).intervalIntegrable
            (μ := volume) 0 δ)
          ((Real.smoothTransition.continuous.comp (continuous_id.div_const δ)).intervalIntegrable
            (μ := volume) δ t)
        have hone : (∫ s in δ..t, Real.smoothTransition (s / δ)) = t - δ := by
          calc
            ∫ s in δ..t, Real.smoothTransition (s / δ) = ∫ _s in δ..t, (1 : ℝ) := by
              apply intervalIntegral.integral_congr
              intro s hs
              rw [Set.uIcc_of_le (le_of_lt (lt_of_not_ge htd))] at hs
              exact Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hs.1)
            _ = t - δ := by simp
        have hfirst : 0 ≤ ∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ) :=
          intervalIntegral.integral_nonneg hδ.le (fun _ _ => Real.smoothTransition.nonneg _)
        change t - δ ≤ ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ)
        calc
          t - δ = ∫ s in δ..t, Real.smoothTransition (s / δ) := hone.symm
          _ ≤ (∫ s in (0 : ℝ)..δ, Real.smoothTransition (s / δ)) +
              ∫ s in δ..t, Real.smoothTransition (s / δ) := by linarith
          _ = ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / δ) := hsplit
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩

private abbrev positivePartDelta (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem positivePartDelta_pos (n : ℕ) : 0 < positivePartDelta n := by
  change 0 < 1 / (n + 1 : ℝ)
  positivity

private theorem positivePartDelta_tendsto_zero :
    Tendsto positivePartDelta atTop (𝓝 0) := by
  simpa only [positivePartDelta] using tendsto_one_div_add_atTop_nhds_zero_nat

private def positivePartApprox (n : ℕ) : ℝ → ℝ :=
  positivePartTransitionApprox (positivePartDelta n)

private theorem positivePartApprox_contDiff_two (n : ℕ) :
    ContDiff ℝ 2 (positivePartApprox n) :=
  positivePartTransitionApprox_contDiff_two _

private theorem positivePartApprox_convex (n : ℕ) :
    ConvexOn ℝ Set.univ (positivePartApprox n) :=
  positivePartTransitionApprox_convex _ (positivePartDelta_pos n)

private theorem positivePartApprox_monotone (n : ℕ) : Monotone (positivePartApprox n) :=
  positivePartTransitionApprox_mono _ (positivePartDelta_pos n)

private theorem positivePartApprox_deriv_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ deriv (positivePartApprox n) t :=
  positivePartTransitionApprox_deriv_nonneg _ _

private theorem positivePartApprox_deriv_le_one (n : ℕ) (t : ℝ) :
    deriv (positivePartApprox n) t ≤ 1 :=
  positivePartTransitionApprox_deriv_le_one _ _

private theorem positivePartApprox_deriv2_nonneg (n : ℕ) (t : ℝ) :
    0 ≤ deriv (deriv (positivePartApprox n)) t :=
  positivePartTransitionApprox_deriv2_nonneg _ (positivePartDelta_pos n) _

private theorem positivePartApprox_deriv2_bound (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
      |deriv (deriv (positivePartApprox n)) t| ≤ C :=
  positivePartTransitionApprox_deriv2_bound _ (positivePartDelta_pos n)

private theorem positivePartApprox_value_error (n : ℕ) (t : ℝ) :
    |positivePartApprox n t - max t 0| ≤ positivePartDelta n :=
  positivePartTransitionApprox_value_error _ (positivePartDelta_pos n) _

private theorem positivePartApprox_deriv_tendsto (t : ℝ) :
    Tendsto (fun n => deriv (positivePartApprox n) t) atTop
      (𝓝 (if 0 < t then 1 else 0)) := by
  rw [show (fun n => deriv (positivePartApprox n) t) =
      fun n => Real.smoothTransition (t / positivePartDelta n) by
        funext n
        exact congrFun (positivePartTransitionApprox_deriv _) t]
  by_cases ht : t ≤ 0
  · have hzero : (if 0 < t then (1 : ℝ) else 0) = 0 := by simp [not_lt.mpr ht]
    rw [hzero]
    refine tendsto_const_nhds.congr fun n => ?_
    exact (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_iff.mpr (Or.inr ⟨ht, (positivePartDelta_pos n).le⟩))).symm
  · have ht : 0 < t := lt_of_not_ge ht
    have hone : (if 0 < t then (1 : ℝ) else 0) = 1 := by simp [ht]
    rw [hone]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [positivePartDelta_tendsto_zero.eventually (gt_mem_nhds ht)] with n hn
    exact (Real.smoothTransition.one_of_one_le
      ((one_le_div (positivePartDelta_pos n)).2 hn.le)).symm

set_option linter.style.haveILetI false in
private theorem locallyIntegrableOfPositivePartLocalMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {f : ℝ × GKEK.Phase d → ℝ}
    (hU : IsOpen U) (hf : GKEK.LocallyMemLpOn volume U f) :
    LocallyIntegrableOn f U volume := by
  apply (locallyIntegrableOn_iff
    (hs := ⟨U, Set.univ, hU, isClosed_univ, by simp⟩)).2
  intro K hKU hK
  letI positivePartFiniteRestrict : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  exact (hf K hK hKU).integrable (by norm_num)

private def positivePartMomentumDirection {d : ℕ} (i : Fin d) :
    ℝ × GKEK.Phase d :=
  (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem positivePartSpacetimePartialEqLineDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hφ : ContDiffAt ℝ 1 φ z) (i : Fin d) :
    lineDeriv ℝ φ z (positivePartMomentumDirection i) =
      GKEK.spacetimeMomentumPartial φ i z := by
  let ψ : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hPhase : ContDiff ℝ 1
      (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    change ContDiff ℝ 1 (e.symm ∘ fun p : GKEK.Pos d => (z.2.q, p))
    exact e.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
  have hmap : ContDiff ℝ 1
      (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
    contDiff_const.prodMk hPhase
  have hphaseAt : GKEK.Phase.mk z.2.q z.2.p = z.2 := by
    change WithLp.toLp 2 (WithLp.ofLp z.2) = z.2
    exact WithLp.toLp_ofLp 2 z.2
  have hmapAt : (z.1, GKEK.Phase.mk z.2.q z.2.p) = z :=
    Prod.ext rfl hphaseAt
  have hφAt : ContDiffAt ℝ 1 φ (z.1, GKEK.Phase.mk z.2.q z.2.p) := by
    simpa [hmapAt] using hφ
  have hψ : DifferentiableAt ℝ ψ z.2.p :=
    (ContDiffAt.comp z.2.p hφAt hmap.contDiffAt).differentiableAt (by norm_num)
  have hpath : (fun t : ℝ => z + t • positivePartMomentumDirection i) =
      (fun t => (z.1, GKEK.Phase.mk z.2.q
        (z.2.p + t • EuclideanSpace.single i 1))) := by
    funext t
    apply Prod.ext
    · simp [positivePartMomentumDirection]
    · let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
      apply e.injective
      simp only [positivePartMomentumDirection, GKEK.Phase.mk, e,
        WithLp.prodContinuousLinearEquiv_apply, GKEK.Phase.q, GKEK.Phase.p]
      change (z.2 + t • GKEK.Phase.mk 0 (EuclideanSpace.single i 1)).ofLp = _
      rw [WithLp.ofLp_add, WithLp.ofLp_smul]
      simp only [GKEK.Phase.mk, WithLp.ofLp_toLp]
      apply Prod.ext <;> simp [Prod.smul_mk]
  have hcomp : (fun t : ℝ => φ (z + t • positivePartMomentumDirection i)) =
      (fun t => ψ (z.2.p + t • EuclideanSpace.single i 1)) := by
    funext t
    simp only [ψ]
    rw [congrFun hpath t]
  change deriv (fun t : ℝ => φ (z + t • positivePartMomentumDirection i)) 0 = _
  rw [hcomp]
  change lineDeriv ℝ ψ z.2.p (EuclideanSpace.single i 1) = _
  exact hψ.lineDeriv_eq_fderiv

private instance instPositivePartSpacetimeVolumeHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private instance instPositivePartSpacetimeBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r z => norm_smul_le r z)

private instance instPositivePartSpacetimeContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private theorem positivePartWeakMomentumComponentLine {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩ f (fun z => G z i)
      (positivePartMomentumDirection i) := by
  have hfLoc := locallyIntegrableOfPositivePartLocalMemLp hU hweak.2.2.1
  have hGCoord : GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
    intro K hK hKU
    let coord : GKEK.Pos d →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    have hproj := (hweak.2.2.2.1 K hK hKU).continuousLinearMap_comp coord
    simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
  have hGLoc := locallyIntegrableOfPositivePartLocalMemLp hU hGCoord
  apply (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨U, hU⟩) (u := f) (u' := fun z => G z i)
    (v := positivePartMomentumDirection i)).2
  refine ⟨inferInstance, hfLoc, hGLoc, ?_⟩
  intro φ
  have hφ : GKEK.IsSmoothCompactTimePhaseTest (φ : ℝ × GKEK.Phase d → ℝ) :=
    ⟨φ.contDiff, φ.hasCompactSupport⟩
  have hid := hweak.2.2.2.2 φ hφ φ.tsupport_subset i
  have hid' :
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (positivePartMomentumDirection i) * f z ∂volume =
        -∫ z in U, φ z * G z i ∂volume := by
    calc
      ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (positivePartMomentumDirection i) * f z ∂volume =
          ∫ z in U, f z * GKEK.spacetimeMomentumPartial
            (φ : ℝ × GKEK.Phase d → ℝ) i z ∂volume := by
              apply setIntegral_congr_fun hU.measurableSet
              intro z hz
              change lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
                  (positivePartMomentumDirection i) * f z =
                f z * GKEK.spacetimeMomentumPartial
                  (φ : ℝ × GKEK.Phase d → ℝ) i z
              rw [positivePartSpacetimePartialEqLineDeriv
                (φ : ℝ × GKEK.Phase d → ℝ) z
                (φ.contDiff.contDiffAt.of_le (by norm_num)) i]
              ring
      _ = -∫ z in U, G z i * φ z ∂volume := hid
      _ = -∫ z in U, φ z * G z i ∂volume := by
          congr 1
          apply setIntegral_congr_fun hU.measurableSet
          intro z hz
          ring
  calc
    ∫ z, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
        (positivePartMomentumDirection i) • f z ∂volume =
        ∫ z in U, lineDeriv ℝ (φ : ℝ × GKEK.Phase d → ℝ) z
          (positivePartMomentumDirection i) • f z ∂volume := by
            symm
            exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
              φ (positivePartMomentumDirection i)
    _ = -∫ z in U, φ z • (G z i) ∂volume := by simpa only [smul_eq_mul] using hid'
    _ = -∫ z, φ z • (G z i) ∂volume := by
        congr 1
        exact TauCeti.setIntegral_smul_eq_integral_smul
          (μ := volume) (Ω := ⟨U, hU⟩) (w := fun z => G z i) φ

/- The compact-local limit proof unfolds the local Sobolev predicates and uses Tau Ceti's
integral convergence criterion; the additional reduction depth is localized here. -/
set_option maxHeartbeats 300000 in
-- The compact-neighborhood limit needs the unfolded local Sobolev clauses and the integral
-- convergence criterion, whose elaboration exceeds the default reduction budget.
set_option linter.style.haveILetI false in
private theorem positivePartWeakMomentumGradient {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hweak : GKEK.HasWeakMomentumGradientSpacetimeOn U f G) :
    GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => max (f z) 0)
      (fun z => if 0 < f z then G z else 0) := by
  let Gplus : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if 0 < f z then G z else 0
  have hfLoc := hweak.2.2.1
  have hGLoc := hweak.2.2.2.1
  have hfIntLoc := locallyIntegrableOfPositivePartLocalMemLp hU hfLoc
  have hfMeas : AEStronglyMeasurable f (volume.restrict U) := hfIntLoc.aestronglyMeasurable
  have hposSet : NullMeasurableSet {z | 0 < f z} (volume.restrict U) :=
    nullMeasurableSet_lt (aestronglyMeasurable_const : AEStronglyMeasurable
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) (volume.restrict U)).aemeasurable
      hfMeas.aemeasurable
  have hGplusMeas : AEStronglyMeasurable Gplus (volume.restrict U) := by
    have h := hweak.2.1.indicator₀ hposSet
    have heq : ({z | 0 < f z}.indicator G) = Gplus := by
      funext z
      by_cases hz : 0 < f z <;> simp [Gplus, hz]
    exact heq ▸ h
  have hplusLoc : GKEK.LocallyMemLpOn volume U (fun z => max (f z) 0) := by
    intro K hK hKU
    simpa using (hfLoc K hK hKU).pos_part
  have hGplusLoc : GKEK.LocallyMemLpOn volume U Gplus := by
    intro K hK hKU
    letI positivePartCompactRestrict : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    have hfK := hfLoc K hK hKU
    have hset : NullMeasurableSet {z | 0 < f z} (volume.restrict K) :=
      nullMeasurableSet_lt (aestronglyMeasurable_const : AEStronglyMeasurable
        (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) (volume.restrict K)).aemeasurable
        hfK.aestronglyMeasurable.aemeasurable
    have h := (hGLoc K hK hKU).indicator hset
    have heq : ({z | 0 < f z}.indicator G) = Gplus := by
      funext z
      by_cases hz : 0 < f z <;> simp [Gplus, hz]
    exact heq ▸ h
  have hplusLocInt := locallyIntegrableOfPositivePartLocalMemLp hU hplusLoc
  have hline (i : Fin d) := positivePartWeakMomentumComponentLine hU hweak i
  have hnewLine (i : Fin d) :
      TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩
        (fun z => max (f z) 0) (fun z => if 0 < f z then G z i else 0)
        (positivePartMomentumDirection i) := by
    rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
    intro V hVc hVΩ
    let ν := volume.restrict (V : Set (ℝ × GKEK.Phase d))
    have hVmeasure : volume (V : Set (ℝ × GKEK.Phase d)) < (∞ : ℝ≥0∞) :=
      (measure_mono subset_closure).trans_lt hVc.measure_lt_top
    letI positivePartNeighborhoodFinite : IsFiniteMeasure ν :=
      isFiniteMeasure_restrict.2 hVmeasure.ne
    have hVΩ' : (V : Set (ℝ × GKEK.Phase d)) ⊆ U := subset_closure.trans hVΩ
    have hfClosure : IntegrableOn f (closure (V : Set (ℝ × GKEK.Phase d))) volume :=
      hfIntLoc.integrableOn_compact_subset hVΩ hVc
    have hGCoordLocal : GKEK.LocallyMemLpOn volume U (fun z => G z i) := by
      intro K hK hKU
      let coord : GKEK.Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have hproj := (hGLoc K hK hKU).continuousLinearMap_comp coord
      simpa [coord, EuclideanSpace.proj, PiLp.proj_apply] using hproj
    have hGCoordIntLocal := locallyIntegrableOfPositivePartLocalMemLp hU hGCoordLocal
    have hGClosure : IntegrableOn (fun z => G z i)
        (closure (V : Set (ℝ × GKEK.Phase d))) volume :=
      hGCoordIntLocal.integrableOn_compact_subset hVΩ hVc
    have hGplusCoordLoc : GKEK.LocallyMemLpOn volume U
        (fun z => if 0 < f z then G z i else 0) := by
      intro K hK hKU
      let coord : GKEK.Pos d →L[ℝ] ℝ :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
      have hproj := (hGplusLoc K hK hKU).continuousLinearMap_comp coord
      have heq : (fun z => coord (Gplus z)) =
          (fun z => if 0 < f z then G z i else 0) := by
        funext z
        by_cases hz : 0 < f z <;> simp [coord, Gplus, EuclideanSpace.proj,
          PiLp.proj_apply, hz]
      exact heq ▸ hproj
    have hGplusCoordLocInt := locallyIntegrableOfPositivePartLocalMemLp hU hGplusCoordLoc
    have hfV : Integrable f ν := by
      change Integrable f (volume.restrict (closure (V : Set (ℝ × GKEK.Phase d)))) at hfClosure
      exact hfClosure.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hGV : Integrable (fun z => G z i) ν := by
      change Integrable (fun z => G z i)
        (volume.restrict (closure (V : Set (ℝ × GKEK.Phase d)))) at hGClosure
      exact hGClosure.mono_measure (Measure.restrict_mono_set volume subset_closure)
    have hVfinite : ν Set.univ ≠ (∞ : ℝ≥0∞) := by
      simpa [ν] using hVmeasure.ne
    have hvalConv : Tendsto
        (fun n => ∫⁻ z in (V : Set (ℝ × GKEK.Phase d)),
          ‖positivePartApprox n (f z) - max (f z) 0‖ₑ ∂volume)
        atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [ν] using (ENNReal.Tendsto.mul_const
          (ENNReal.tendsto_ofReal positivePartDelta_tendsto_zero) (Or.inr hVfinite)))
        (fun _ => zero_le) fun n => ?_
      rw [← setLIntegral_const]
      refine lintegral_mono fun z => ?_
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa [Real.norm_eq_abs] using positivePartApprox_value_error n (f z)
    have hcoeffMeas (n : ℕ) : AEStronglyMeasurable
        (fun z => deriv (positivePartApprox n) (f z)) ν :=
      ((positivePartApprox_contDiff_two n).of_le (by norm_num)).continuous_deriv le_rfl
        |>.comp_aestronglyMeasurable hfV.aestronglyMeasurable
    have hcoeffBound (n : ℕ) : ∀ᵐ z ∂ν,
        ‖deriv (positivePartApprox n) (f z)‖₊ ≤ 1 := by
      filter_upwards with z
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (positivePartApprox_deriv_nonneg n (f z))]
      exact positivePartApprox_deriv_le_one n (f z)
    have hcoeffLimit : ∀ᵐ z ∂ν,
        Tendsto (fun n => deriv (positivePartApprox n) (f z)) atTop
          (𝓝 (if 0 < f z then 1 else 0)) := by
      filter_upwards with z
      exact positivePartApprox_deriv_tendsto (f z)
    have hGfinite : ∫⁻ z, ‖G z i‖ₑ ∂ν ≠ (∞ : ℝ≥0∞) :=
      ne_of_lt hGV.hasFiniteIntegral
    have hcoefProduct : Tendsto
        (fun n => ∫⁻ z, ‖deriv (positivePartApprox n) (f z) * G z i -
          (if 0 < f z then G z i else 0)‖ₑ ∂ν) atTop (𝓝 0) := by
      simpa [smul_eq_mul] using TauCeti.tendsto_lintegral_enorm_smul_sub
        (ν := ν) (M := 1) hcoeffMeas hGV.aestronglyMeasurable hcoeffBound hcoeffLimit
        hGfinite (by simp)
    have hweakn (n : ℕ) : TauCeti.HasWeakLineDerivOn volume ⟨U, hU⟩
        (fun z => positivePartApprox n (f z))
        (fun z => deriv (positivePartApprox n) (f z) * G z i)
        (positivePartMomentumDirection i) := by
      have hβ₁ : ContDiff ℝ 1 (positivePartApprox n) :=
        (positivePartApprox_contDiff_two n).of_le (by norm_num)
      have hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ t,
          |deriv (positivePartApprox n) t| ≤ C := by
        refine ⟨1, zero_le_one, fun t => ?_⟩
        rw [abs_of_nonneg (positivePartApprox_deriv_nonneg n t)]
        exact positivePartApprox_deriv_le_one n t
      have hchain := GKEK.Internal.Regularity.smoothConvexWeakMomentumGradient
        hU hweak (β := positivePartApprox n) (positivePartApprox_contDiff_two n) hβb
      have hcomponent := positivePartWeakMomentumComponentLine hU hchain i
      simpa [Pi.smul_apply, smul_eq_mul, positivePartMomentumDirection] using hcomponent
    exact TauCeti.hasWeakLineDerivOn_of_tendsto_lintegral_enorm_sub
      (hplusLocInt.mono_set hVΩ')
      (hGplusCoordLocInt.mono_set hVΩ') (fun n => (hweakn n).mono hVΩ')
      hvalConv hcoefProduct
  refine ⟨hU, hGplusMeas, hplusLoc, hGplusLoc, ?_⟩
  intro φ hφ hφU i
  have hraw := (TauCeti.hasWeakLineDerivOn_iff_testFunction
    (μ := volume) (Ω := ⟨U, hU⟩)
    (u := fun z => max (f z) 0)
    (u' := fun z => if 0 < f z then G z i else 0)
    (v := positivePartMomentumDirection i)).1 (hnewLine i)
  let φD : 𝓓(⟨U, hU⟩, ℝ) := ⟨φ, hφ.1, hφ.2, hφU⟩
  have hid := hraw.2.2.2 φD
  have hidSet :
      ∫ z in U, lineDeriv ℝ φ z (positivePartMomentumDirection i) * max (f z) 0 ∂volume =
        -∫ z in U, φ z * (if 0 < f z then G z i else 0) ∂volume := by
    calc
      ∫ z in U, lineDeriv ℝ φ z (positivePartMomentumDirection i) • max (f z) 0 ∂volume =
          ∫ z, lineDeriv ℝ φD z (positivePartMomentumDirection i) • max (f z) 0 ∂volume :=
        TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
          φD (positivePartMomentumDirection i)
      _ = -∫ z, φD z • (if 0 < f z then G z i else 0) ∂volume := hid
      _ = -∫ z in U, φ z • (if 0 < f z then G z i else 0) ∂volume := by
          congr 1
          exact (TauCeti.setIntegral_smul_eq_integral_smul
            (μ := volume) (Ω := ⟨U, hU⟩)
            (w := fun z => if 0 < f z then G z i else 0) φD).symm
  have hidSet' :
      ∫ z in U, lineDeriv ℝ φ z (positivePartMomentumDirection i) * max (f z) 0 ∂volume =
        -∫ z in U, φ z * (if 0 < f z then G z i else 0) ∂volume := by
    simpa only [smul_eq_mul] using hidSet
  calc
    ∫ z in U, max (f z) 0 * GKEK.spacetimeMomentumPartial φ i z ∂volume =
        ∫ z in U, lineDeriv ℝ φ z (positivePartMomentumDirection i) * max (f z) 0
          ∂volume := by
        apply setIntegral_congr_fun hU.measurableSet
        intro z hz
        change max (f z) 0 * GKEK.spacetimeMomentumPartial φ i z =
          lineDeriv ℝ φ z (positivePartMomentumDirection i) * max (f z) 0
        rw [← positivePartSpacetimePartialEqLineDeriv φ z
          (hφ.1.contDiffAt.of_le (by norm_num)) i]
        ring
    _ = -∫ z in U, (if 0 < f z then G z i else 0) * φ z ∂volume := by
          simpa only [smul_eq_mul, mul_comm] using hidSet'
    _ = -∫ z in U, Gplus z i * φ z ∂volume := by
          congr 1
          apply setIntegral_congr_fun hU.measurableSet
          intro z hz
          by_cases h : 0 < f z <;> simp [Gplus, h]

set_option linter.style.haveILetI false in
private theorem positivePartLocallyMemLpMulCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (u g : ℝ × GKEK.Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume U u)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => u z * g z) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI positivePartProductFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hproductK : IntegrableOn (fun z => u z * g z) K volume := by
    change Integrable (fun z => u z * g z) (volume.restrict K)
    exact huK.integrable_mul hgLpK
  have hsupport : Function.support (fun z => u z * g z) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : u z * g z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => u z * g z) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

set_option linter.style.haveILetI false in
private theorem positivePartLocallyMemLpInnerCompactContinuous {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d))
    (u : ℝ × GKEK.Phase d → GKEK.Pos d)
    (g : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hu : GKEK.LocallyMemLpOn volume U u)
    (hg : Continuous g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ U) :
    IntegrableOn (fun z => inner ℝ (u z) (g z)) U volume := by
  let K := tsupport g
  have huK : MemLp u 2 (volume.restrict K) := hu K hgc hgU
  have hKfinite : volume K < ⊤ := hgc.measure_lt_top
  letI positivePartInnerFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  have hgLp : MemLp g ⊤ volume := hg.memLp_of_hasCompactSupport hgc
  have hgLpK : MemLp g 2 (volume.restrict K) :=
    (hgLp.restrict K).mono_exponent (by norm_num)
  have hinnerK : MemLp (fun z => inner ℝ (u z) (g z)) 1 (volume.restrict K) := by
    apply MemLp.of_bilin (inner ℝ) 1 huK hgLpK continuous_inner
    exact Eventually.of_forall fun z => by
      simpa using nnNorm_inner_le_nnNorm (𝕜 := ℝ) (u z) (g z)
  have hproductK : IntegrableOn (fun z => inner ℝ (u z) (g z)) K volume :=
    (memLp_one_iff_integrable).1 hinnerK
  have hsupport : Function.support (fun z => inner ℝ (u z) (g z)) ⊆ K := by
    intro z hz
    by_contra hzK
    have hgzero : g z = 0 := image_eq_zero_of_notMem_tsupport hzK
    have hne : inner ℝ (u z) (g z) ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (by simp [hgzero])
  have hproduct : Integrable (fun z => inner ℝ (u z) (g z)) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupport).mp hproductK
  exact hproduct.integrableOn

private theorem positivePartWeakGradientAEUnique {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} (hU : IsOpen U)
    {f : ℝ × GKEK.Phase d → ℝ}
    {G₁ G₂ : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hG₁ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₁)
    (hG₂ : GKEK.HasWeakMomentumGradientSpacetimeOn U f G₂) :
    G₁ =ᵐ[volume.restrict U] G₂ := by
  have hcoord (i : Fin d) : ∀ᵐ z ∂volume.restrict U, G₁ z i = G₂ z i :=
    (positivePartWeakMomentumComponentLine hU hG₁ i).ae_eq
      (positivePartWeakMomentumComponentLine hU hG₂ i)
  have hall : ∀ᵐ z ∂volume.restrict U, ∀ i : Fin d, G₁ z i = G₂ z i :=
    ae_all_iff.2 hcoord
  filter_upwards [hall] with z hz
  ext i
  exact hz i

private theorem positivePartSourcePositiveBound {d : ℕ}
    (S : ℝ × GKEK.Phase d → ℝ) (n : ℕ) (z : ℝ × GKEK.Phase d) :
    deriv (positivePartApprox n) (S z) * S z ≤ max (S z) 0 := by
  have hp0 := positivePartApprox_deriv_nonneg n (S z)
  have hp1 := positivePartApprox_deriv_le_one n (S z)
  by_cases hS : 0 ≤ S z
  · rw [max_eq_left hS]
    nlinarith
  · rw [max_eq_right (le_of_not_ge hS)]
    nlinarith

private theorem positivePartDelta_le_one (n : ℕ) : positivePartDelta n ≤ 1 := by
  rw [positivePartDelta]
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn : 1 ≤ (n : ℝ) + 1 := by linarith
  exact (div_le_one (by positivity)).2 hn

private theorem positivePartValueErrorTendsto (x : ℝ) :
    Tendsto (fun n => positivePartApprox n x - max x 0) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    positivePartDelta_tendsto_zero (fun _ => norm_nonneg _) fun n => ?_
  simpa [Real.norm_eq_abs] using positivePartApprox_value_error n x

private theorem positivePartMemLpBoundedSmoothValue {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} {β : ℝ → ℝ}
    (hf : MemLp f 2 μ) (hβ : ContDiff ℝ 1 β)
    (hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv β x| ≤ C) :
    MemLp (fun z => β (f z)) 2 μ := by
  obtain ⟨C, hC, hCb⟩ := hβb
  let q : ℝ → ℝ := fun x => β x - β 0
  have hq : ContDiff ℝ 1 q := hβ.sub contDiff_const
  have hq0 : q 0 = 0 := by simp [q]
  have hqderiv (x : ℝ) : deriv q x = deriv β x := by simp [q]
  have hqderivBound (x : ℝ) : ‖deriv q x‖₊ ≤ C.toNNReal := by
    rw [hqderiv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
      Real.coe_toNNReal C hC]
    exact hCb x
  have hqLip : LipschitzWith C.toNNReal q :=
    lipschitzWith_of_nnNorm_deriv_le (hq.differentiable one_ne_zero) hqderivBound
  have hcomp : MemLp (fun z => q (f z)) 2 μ := hqLip.comp_memLp hq0 hf
  have hconst : MemLp (fun _ : α => β 0) 2 μ := memLp_const _
  have hsum := hcomp.add hconst
  convert hsum using 1
  ext z
  simp [q]

set_option linter.style.haveILetI false in
private theorem positivePartSmoothValuesLocalMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {f : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d} (hweak :
      GKEK.HasWeakMomentumGradientSpacetimeOn U f G) (n : ℕ) :
    GKEK.LocallyMemLpOn volume U (fun z => positivePartApprox n (f z)) := by
  have hβ₁ : ContDiff ℝ 1 (positivePartApprox n) :=
    (positivePartApprox_contDiff_two n).of_le (by norm_num)
  have hβb : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv (positivePartApprox n) x| ≤ C := by
    refine ⟨1, zero_le_one, fun x => ?_⟩
    rw [abs_of_nonneg (positivePartApprox_deriv_nonneg n x)]
    exact positivePartApprox_deriv_le_one n x
  intro K hK hKU
  letI positivePartValuesFinite : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact positivePartMemLpBoundedSmoothValue (hweak.2.2.1 K hK hKU) hβ₁ hβb

set_option linter.style.haveILetI false in
private theorem positivePartSourceLocalMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S : ℝ × GKEK.Phase d → ℝ}
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S) :
    GKEK.LocallyMemLpOn volume U S := by
  have hSBound := hcoef.2.2.2.2.2.2
  change MemLp S ⊤ (volume.restrict Set.univ) at hSBound
  have hSBound : MemLp S ⊤ volume := by simpa using hSBound
  intro K hK hKU
  letI positivePartSourceFinite : IsFiniteMeasure (volume.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hSK : MemLp S ⊤ (volume.restrict K) :=
    hSBound.mono_measure Measure.restrict_le_self
  exact hSK.mono_exponent (by norm_num)

private theorem positivePartLowerSourceLocalMemLp {d : ℕ}
    {U : Set (ℝ × GKEK.Phase d)} {lam Λ : ℝ}
    {A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d}
    {B : ℝ × GKEK.Phase d → GKEK.Pos d} {S S' : ℝ × GKEK.Phase d → ℝ}
    {G : ℝ × GKEK.Phase d → GKEK.Pos d}
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hG : GKEK.LocallyMemLpOn volume U G)
    (hS' : GKEK.LocallyMemLpOn volume U S') :
    GKEK.LocallyMemLpOn volume U (fun z => inner ℝ (B z) (G z) + S' z) := by
  obtain ⟨_, hR⟩ := kinetic_coefficient_terms_locally_memLp hcoef hG
  have hS := positivePartSourceLocalMemLp (U := U) hcoef
  intro K hK hKU
  have hsum := (hR K hK hKU).sub (hS K hK hKU) |>.add (hS' K hK hKU)
  convert hsum using 1
  ext z
  simp

/-! The positive-part conclusion is obtained by passing the smooth convex flux inequalities to
the limit against each nonnegative compactly supported test. -/

set_option maxHeartbeats 300000 in
-- The testwise flux limit combines three bounded-weight integral limits with the fixed weak
-- gradient uniqueness argument and source enlargement.
set_option linter.style.haveILetI false in
/-- **The positive part step in the proof of the renormalization lemma**. The positive part has the
strict-indicator momentum gradient and is a weak subsolution with source `max S 0`, hence with
source `|S|`. -/
theorem positivePartSubsolution {d : ℕ}
    (U : Set (ℝ × GKEK.Phase d)) (hU : IsOpen U) (lam Λ : ℝ)
    (A : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (B : ℝ × GKEK.Phase d → GKEK.Pos d)
    (S f : ℝ × GKEK.Phase d → ℝ)
    (hcoef : GKEK.Internal.Regularity.CoefficientClass lam Λ A B S)
    (hf : GKEK.IsWeakSubsolution U A B S f) :
    ∃ G Gplus : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U A B S f G ∧
      GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => max (f z) 0) Gplus ∧
      (∀ᵐ z ∂volume.restrict U, Gplus z = (if 0 < f z then G z else 0)) ∧
      GKEK.WeakSubsolutionWithGradient U A B (fun z => max (S z) 0)
        (fun z => max (f z) 0) Gplus ∧
      GKEK.IsWeakSubsolution U A B (fun z => |S z|) (fun z => max (f z) 0) := by
  obtain ⟨G, hGweak⟩ := hf
  let Gplus : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => if 0 < f z then G z else 0
  have hGplus : GKEK.HasWeakMomentumGradientSpacetimeOn U (fun z => max (f z) 0) Gplus := by
    simpa [Gplus] using positivePartWeakMomentumGradient hU hGweak.1
  have hresult (n : ℕ) :
      ∃ Gn Gβn : ℝ × GKEK.Phase d → GKEK.Pos d,
        GKEK.WeakSubsolutionWithGradient U A B S f Gn ∧
        GKEK.HasWeakMomentumGradientSpacetimeOn U
          (fun z => positivePartApprox n (f z)) Gβn ∧
        (∀ᵐ z ∂volume.restrict U,
          Gβn z = deriv (positivePartApprox n) (f z) • Gn z) ∧
        GKEK.WeakSubsolutionWithGradient U A B
          (fun z => deriv (positivePartApprox n) (f z) * S z)
          (fun z => positivePartApprox n (f z)) Gβn := by
    apply smoothConvexRenormalization U hU lam Λ A B S f hcoef ⟨G, hGweak⟩
      (positivePartApprox n) (positivePartApprox_contDiff_two n)
      (positivePartApprox_convex n) (positivePartApprox_monotone n)
    · refine ⟨1, zero_le_one, fun t => ?_⟩
      rw [abs_of_nonneg (positivePartApprox_deriv_nonneg n t)]
      exact positivePartApprox_deriv_le_one n t
    · exact positivePartApprox_deriv2_bound n
  choose Gn Gβn hGn hGβGrad hGβAe hGβWeak using hresult
  have hSLoc := positivePartSourceLocalMemLp (U := U) hcoef
  have hSplusLoc : GKEK.LocallyMemLpOn volume U (fun z => max (S z) 0) := by
    intro K hK hKU
    simpa using (hSLoc K hK hKU).pos_part
  have hSabsLoc : GKEK.LocallyMemLpOn volume U (fun z => |S z|) := by
    intro K hK hKU
    simpa [Real.norm_eq_abs] using (hSLoc K hK hKU).norm
  have hpositiveWeak : GKEK.WeakSubsolutionWithGradient U A B
      (fun z => max (S z) 0) (fun z => max (f z) 0) Gplus := by
    refine ⟨hGplus, ?_⟩
    intro φ hφ hφU hφnonneg
    have htest := kinetic_test_derivative_supports hφ.1
    let T : ℝ × GKEK.Phase d → ℝ := GKEK.kineticTransport φ
    let P : ℝ × GKEK.Phase d → GKEK.Pos d := GKEK.gradP φ
    let μ : Measure (ℝ × GKEK.Phase d) := volume.restrict U
    have hTcompact : HasCompactSupport T :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := T)) htest.1.2
    have hPcompact : HasCompactSupport P :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := P)) htest.2.2
    have hfLocal := hGweak.1.2.2.1
    have hGLocal := hGweak.1.2.2.2.1
    have hfIntLocal := locallyIntegrableOfPositivePartLocalMemLp hU hfLocal
    have hfMeas : AEStronglyMeasurable f μ := hfIntLocal.aestronglyMeasurable
    have hGplusLocal := hGplus.2.2.2.1
    have hAGLocal := (kinetic_coefficient_terms_locally_memLp hcoef hGLocal).1
    have hRLocal := (kinetic_coefficient_terms_locally_memLp hcoef hGLocal).2
    have hRplusLocal := positivePartLowerSourceLocalMemLp hcoef hGplusLocal hSplusLoc
    have hTIntOn : IntegrableOn (fun z => f z * T z) U volume :=
      positivePartLocallyMemLpMulCompactContinuous U f T hfLocal
        htest.1.1 hTcompact (htest.1.2.trans hφU)
    have hTplusIntOn : IntegrableOn (fun z => max (f z) 0 * T z) U volume :=
      positivePartLocallyMemLpMulCompactContinuous U (fun z => max (f z) 0) T
        hGplus.2.2.1 htest.1.1 hTcompact (htest.1.2.trans hφU)
    have hAIntOn : IntegrableOn (fun z => inner ℝ (A z (G z)) (P z)) U volume :=
      positivePartLocallyMemLpInnerCompactContinuous U (fun z => A z (G z)) P hAGLocal
        htest.2.1 hPcompact (htest.2.2.trans hφU)
    have hRIntOn : IntegrableOn
        (fun z => (inner ℝ (B z) (G z) + S z) * φ z) U volume :=
      positivePartLocallyMemLpMulCompactContinuous U
        (fun z => inner ℝ (B z) (G z) + S z) φ hRLocal hφ.1.continuous
        hφ.2 hφU
    have hRplusIntOn : IntegrableOn
        (fun z => (inner ℝ (B z) (Gplus z) + max (S z) 0) * φ z) U volume :=
      positivePartLocallyMemLpMulCompactContinuous U
        (fun z => inner ℝ (B z) (Gplus z) + max (S z) 0) φ hRplusLocal
        hφ.1.continuous hφ.2 hφU
    have hTIntμ : Integrable T μ := by
      change Integrable T (volume.restrict U)
      exact (htest.1.1.integrable_of_hasCompactSupport hTcompact).integrableOn
    have hbaseTIntμ : Integrable (fun z => f z * T z) μ := by
      change Integrable (fun z => f z * T z) (volume.restrict U) at hTIntOn
      exact hTIntOn
    have hplusTIntμ : Integrable (fun z => max (f z) 0 * T z) μ := by
      change Integrable (fun z => max (f z) 0 * T z) (volume.restrict U) at hTplusIntOn
      exact hTplusIntOn
    have hAInt : Integrable (fun z => inner ℝ (A z (G z)) (P z)) μ := by
      change Integrable (fun z => inner ℝ (A z (G z)) (P z)) (volume.restrict U) at hAIntOn
      exact hAIntOn
    have hRInt : Integrable (fun z => (inner ℝ (B z) (G z) + S z) * φ z) μ := by
      change Integrable (fun z => (inner ℝ (B z) (G z) + S z) * φ z)
        (volume.restrict U) at hRIntOn
      exact hRIntOn
    have hRplusInt : Integrable
        (fun z => (inner ℝ (B z) (Gplus z) + max (S z) 0) * φ z) μ := by
      change Integrable
        (fun z => (inner ℝ (B z) (Gplus z) + max (S z) 0) * φ z)
        (volume.restrict U) at hRplusIntOn
      exact hRplusIntOn
    let p : ℕ → (ℝ × GKEK.Phase d) → ℝ :=
      fun n z => deriv (positivePartApprox n) (f z)
    let p₀ : (ℝ × GKEK.Phase d) → ℝ := fun z => if 0 < f z then 1 else 0
    let vD : (ℝ × GKEK.Phase d) → ℝ := fun z => inner ℝ (A z (G z)) (P z)
    let vR : (ℝ × GKEK.Phase d) → ℝ :=
      fun z => (inner ℝ (B z) (G z) + S z) * φ z
    have hpMeas (n : ℕ) : AEStronglyMeasurable (p n) μ := by
      exact ((positivePartApprox_contDiff_two n).of_le (by norm_num)).continuous_deriv le_rfl
        |>.comp_aestronglyMeasurable hfMeas
    have hpBound (n : ℕ) : ∀ᵐ z ∂μ, ‖p n z‖₊ ≤ 1 := by
      filter_upwards with z
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
        abs_of_nonneg (positivePartApprox_deriv_nonneg n (f z))]
      exact positivePartApprox_deriv_le_one n (f z)
    have hpLimit : ∀ᵐ z ∂μ, Tendsto (fun n => p n z) atTop (𝓝 (p₀ z)) := by
      filter_upwards with z
      exact positivePartApprox_deriv_tendsto (f z)
    have hDLimit : Tendsto (fun n => ∫ z, p n z * vD z ∂μ) atTop
        (𝓝 (∫ z, p₀ z * vD z ∂μ)) := by
      exact GKEK.Internal.Regularity.tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
        (μ := μ) (c := p) (v := fun _ => vD) (c₀ := p₀) (v₀ := vD) (M := 1)
        hpMeas hpBound hpLimit (fun _ => hAInt) hAInt (by simp)
    have hRLimit : Tendsto (fun n => ∫ z, p n z * vR z ∂μ) atTop
        (𝓝 (∫ z, p₀ z * vR z ∂μ)) := by
      exact GKEK.Internal.Regularity.tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
        (μ := μ) (c := p) (v := fun _ => vR) (c₀ := p₀) (v₀ := vR) (M := 1)
        hpMeas hpBound hpLimit (fun _ => hRInt) hRInt (by simp)
    have hplusMeas : AEStronglyMeasurable (fun z => max (f z) 0) μ := by
      have hmax : Continuous (fun x : ℝ => max x 0) := continuous_id.max continuous_const
      exact hmax.comp_aestronglyMeasurable hfMeas
    have hvalMeas (n : ℕ) : AEStronglyMeasurable
        (fun z => positivePartApprox n (f z) - max (f z) 0) μ := by
      exact (((positivePartApprox_contDiff_two n).continuous).comp_aestronglyMeasurable
        hfMeas).sub hplusMeas
    have hvalBound (n : ℕ) : ∀ᵐ z ∂μ,
        ‖positivePartApprox n (f z) - max (f z) 0‖₊ ≤ 1 := by
      filter_upwards with z
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
      exact (positivePartApprox_value_error n (f z)).trans (positivePartDelta_le_one n)
    have hvalLimit : ∀ᵐ z ∂μ, Tendsto
        (fun n => positivePartApprox n (f z) - max (f z) 0) atTop (𝓝 0) := by
      filter_upwards with z
      exact positivePartValueErrorTendsto (f z)
    have hTResidualLimit : Tendsto
        (fun n => ∫ z,
          (positivePartApprox n (f z) - max (f z) 0) * T z ∂μ) atTop (𝓝 0) := by
      simpa using
        (GKEK.Internal.Regularity.tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
          (μ := μ) (c := fun n z => positivePartApprox n (f z) - max (f z) 0)
          (v := fun _ => T) (c₀ := fun _ => 0) (v₀ := T) (M := 1)
          hvalMeas hvalBound hvalLimit (fun _ => hTIntμ) hTIntμ (by simp))
    have hTResidualInt (n : ℕ) : Integrable
        (fun z => (positivePartApprox n (f z) - max (f z) 0) * T z) μ := by
      have hbound : ∀ᵐ z ∂μ,
          ‖positivePartApprox n (f z) - max (f z) 0‖ ≤ 1 := by
        filter_upwards [hvalBound n] with z hz
        exact_mod_cast hz
      exact hTIntμ.bdd_smul 1 (hvalMeas n) hbound
    have hTseqSum (n : ℕ) :
        ∫ z, positivePartApprox n (f z) * T z ∂μ =
          (∫ z, max (f z) 0 * T z ∂μ) +
            ∫ z, (positivePartApprox n (f z) - max (f z) 0) * T z ∂μ := by
      rw [← integral_add hplusTIntμ (hTResidualInt n)]
      congr 1
      funext z
      ring
    have hTLimit : Tendsto
        (fun n => ∫ z, positivePartApprox n (f z) * T z ∂μ) atTop
        (𝓝 (∫ z, max (f z) 0 * T z ∂μ)) := by
      have hshift := hTResidualLimit.const_add (∫ z, max (f z) 0 * T z ∂μ)
      have hshift' := hshift.congr' (Eventually.of_forall fun n => (hTseqSum n).symm)
      simpa using hshift'
    have hp₀Meas : AEStronglyMeasurable p₀ μ :=
      aestronglyMeasurable_of_tendsto_ae atTop hpMeas hpLimit
    have hp₀BoundReal : ∀ᵐ z ∂μ, ‖p₀ z‖ ≤ 1 := by
      filter_upwards with z
      by_cases hz : 0 < f z <;> simp [p₀, hz]
    have hR₀WeightedInt : Integrable (fun z => p₀ z * vR z) μ :=
      hRInt.bdd_smul 1 hp₀Meas hp₀BoundReal
    have hsourceOrder :
        ∫ z, p₀ z * vR z ∂μ ≤
          ∫ z, (inner ℝ (B z) (Gplus z) + max (S z) 0) * φ z ∂μ := by
      apply integral_mono_ae hR₀WeightedInt hRplusInt
      filter_upwards with z
      by_cases hz : 0 < f z
      · change (if 0 < f z then 1 else 0) *
          ((inner ℝ (B z) (G z) + S z) * φ z) ≤ _
        have hp₀ : (if 0 < f z then (1 : ℝ) else 0) = 1 := by simp [hz]
        rw [hp₀, one_mul]
        have hS : S z ≤ max (S z) 0 := le_max_left _ _
        have hGplusz : Gplus z = G z := by simp [Gplus, hz]
        rw [hGplusz]
        change (inner ℝ (B z) (G z) + S z) * φ z ≤
          (inner ℝ (B z) (G z) + max (S z) 0) * φ z
        nlinarith [mul_le_mul_of_nonneg_right hS (hφnonneg z)]
      · change (if 0 < f z then 1 else 0) *
          ((inner ℝ (B z) (G z) + S z) * φ z) ≤ _
        have hp₀ : (if 0 < f z then (1 : ℝ) else 0) = 0 := by simp [hz]
        rw [hp₀, zero_mul]
        have hS : 0 ≤ max (S z) 0 := le_max_right _ _
        have hGplusz : Gplus z = 0 := by simp [Gplus, hz]
        rw [hGplusz]
        change 0 ≤ (inner ℝ (B z) 0 + max (S z) 0) * φ z
        simp only [inner_zero_right, zero_add]
        exact mul_nonneg hS (hφnonneg z)
    have hDLimitEq :
        ∫ z, p₀ z * vD z ∂μ =
          ∫ z, inner ℝ (A z (Gplus z)) (P z) ∂μ := by
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : 0 < f z <;> simp [p₀, vD, Gplus, hz]
    have hseqLe (n : ℕ) :
        -(∫ z in U, positivePartApprox n (f z) * T z ∂volume) ≤
          -(∫ z in U, p n z * vD z ∂volume) +
            ∫ z in U, p n z * vR z ∂volume := by
      have hgradAE : Gβn n =ᵐ[μ] fun z => p n z • G z := by
        filter_upwards [hGβAe n,
          positivePartWeakGradientAEUnique hU hGweak.1 (hGn n).1] with z hβ hbase
        rw [hβ, hbase]
      have hdiffEq :
          ∫ z in U, inner ℝ (A z (Gβn n z)) (P z) ∂volume =
            ∫ z in U, p n z * vD z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hgradAE] with z hz
        simp [vD, hz, real_inner_smul_left]
      have hlowerEq :
          ∫ z in U, (inner ℝ (B z) (Gβn n z) +
            deriv (positivePartApprox n) (f z) * S z) * φ z ∂volume =
              ∫ z in U, p n z * vR z ∂volume := by
        apply integral_congr_ae
        filter_upwards [hgradAE] with z hz
        simp [vR, p, hz, real_inner_smul_right]
        ring
      have hineq := (hGβWeak n).2 φ hφ hφU hφnonneg
      rw [hdiffEq, hlowerEq] at hineq
      change -(∫ z in U, positivePartApprox n (f z) * T z ∂volume) ≤
        -(∫ z in U, p n z * vD z ∂volume) +
          ∫ z in U, p n z * vR z ∂volume
      linarith
    have hleftLimit : Tendsto
        (fun n => -(∫ z in U, positivePartApprox n (f z) * T z ∂volume)) atTop
        (𝓝 (-(∫ z in U, max (f z) 0 * T z ∂volume))) := by
      simpa [μ] using hTLimit.neg
    have hrightLimit : Tendsto
        (fun n => -(∫ z in U, p n z * vD z ∂volume) +
          ∫ z in U, p n z * vR z ∂volume) atTop
        (𝓝 (-(∫ z in U, inner ℝ (A z (Gplus z)) (P z) ∂volume) +
          ∫ z, p₀ z * vR z ∂μ)) := by
      have hD := hDLimit.neg
      have hsum := hD.add hRLimit
      simpa [μ, p, vD, vR, hDLimitEq] using hsum
    have hlimitIneq := le_of_tendsto_of_tendsto' hleftLimit hrightLimit hseqLe
    have hsourceSet :
        ∫ z, p₀ z * vR z ∂μ ≤
          ∫ z in U, (inner ℝ (B z) (Gplus z) + max (S z) 0) * φ z ∂volume := by
      simpa [μ, vR] using hsourceOrder
    linarith
  have hpair : ∀ G' : ℝ × GKEK.Phase d → GKEK.Pos d,
      GKEK.WeakSubsolutionWithGradient U A B (fun z => max (S z) 0)
        (fun z => max (f z) 0) G' →
      ∀ φ, GKEK.IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U →
        IntegrableOn (fun z => max (f z) 0 * GKEK.kineticTransport φ z) U volume ∧
        IntegrableOn (fun z => inner ℝ (A z (G' z)) (GKEK.gradP φ z)) U volume ∧
        IntegrableOn (fun z => (inner ℝ (B z) (G' z) + max (S z) 0) * φ z)
          U volume := by
    intro G' hweak' φ hφ hφU
    have htest := kinetic_test_derivative_supports hφ.1
    let T : ℝ × GKEK.Phase d → ℝ := GKEK.kineticTransport φ
    let P : ℝ × GKEK.Phase d → GKEK.Pos d := GKEK.gradP φ
    have hTcompact : HasCompactSupport T :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := T)) htest.1.2
    have hPcompact : HasCompactSupport P :=
      hφ.2.of_isClosed_subset (isClosed_tsupport (f := P)) htest.2.2
    have hG'local := hweak'.1.2.2.2.1
    have hterms := kinetic_coefficient_terms_locally_memLp hcoef hG'local
    have hR'local := positivePartLowerSourceLocalMemLp hcoef hG'local hSplusLoc
    exact ⟨positivePartLocallyMemLpMulCompactContinuous U
        (fun z => max (f z) 0) T hweak'.1.2.2.1 htest.1.1 hTcompact
        (htest.1.2.trans hφU),
      positivePartLocallyMemLpInnerCompactContinuous U (fun z => A z (G' z)) P
        hterms.1 htest.2.1 hPcompact (htest.2.2.trans hφU),
      positivePartLocallyMemLpMulCompactContinuous U
        (fun z => inner ℝ (B z) (G' z) + max (S z) 0) φ hR'local
        hφ.1.continuous hφ.2 hφU⟩
  have hSplusInt := locallyIntegrableOfPositivePartLocalMemLp hU hSplusLoc
  have hSabsInt := locallyIntegrableOfPositivePartLocalMemLp hU hSabsLoc
  have hsourceAbs : ∀ᵐ z ∂volume.restrict U, max (S z) 0 ≤ |S z| := by
    filter_upwards with z
    by_cases hs : 0 ≤ S z
    · rw [max_eq_left hs, abs_of_nonneg hs]
    · have hsneg : S z < 0 := lt_of_not_ge hs
      rw [max_eq_right (le_of_not_ge hs), abs_of_neg hsneg]
      linarith
  obtain ⟨_, _, henlarge⟩ := GKEK.Internal.Regularity.fluxOperations U A B
    (fun z => max (S z) 0) (fun z => max (f z) 0) ⟨Gplus, hpositiveWeak⟩ hpair
    (fun _ => 0) contDiff_const 1 one_pos (fun z => |S z|) hSabsInt hsourceAbs
  have habs := henlarge hSplusInt
  refine ⟨G, Gplus, hGweak, hGplus, ?_, hpositiveWeak, habs⟩
  filter_upwards with z
  rfl

end GKEK.Internal.Regularity

end

