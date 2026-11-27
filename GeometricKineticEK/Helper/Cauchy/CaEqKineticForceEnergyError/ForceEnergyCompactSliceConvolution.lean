/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# Compactly supported slice convolution for the force-energy estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal ContDiff Convolution Pointwise

namespace GKEK.Internal.Cauchy

private instance instCauchyForceEnergyVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private instance instCauchyForceEnergyPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (Phase d) where
  continuous_smul := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change Continuous (e.symm ∘ fun z : ℝ × Phase d => z.1 • e z.2)
    apply e.symm.continuous.comp
    exact continuous_smul.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))

private theorem forceEnergyCompactSliceMemLp {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ × Phase d → E) (hf : MemLp f 2 (volume.prod volume))
    (hfK : HasCompactSupport f) (k : Phase d → ℝ) (hk : Continuous k)
    (hkK : HasCompactSupport k) :
    MemLp (fun z : ℝ × Phase d => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume)
      2 (volume.prod volume) := by
  classical
  let Kx : Set (Phase d) := Prod.snd '' tsupport f
  have hKx : IsCompact Kx := hfK.isCompact.image continuous_snd
  have hzero (t : ℝ) (y : Phase d) (hy : y ∉ Kx) : f (t, y) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hty
    exact hy ⟨(t, y), hty, rfl⟩
  let c : ℝ × Phase d → E := fun z => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let L' : E →L[ℝ] ℝ →L[ℝ] E := L.flip
  let F : ℝ → ℝ := fun t => ∫ y, ‖f (t, y)‖ ^ (2 : ℝ) ∂volume
  let Kout : Set (Phase d) := Kx + tsupport k
  have hKout : IsCompact Kout := by
    simpa [Kout] using hKx.add hkK.isCompact
  have hsq : Integrable (fun z : ℝ × Phase d => ‖f z‖ ^ 2) (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hF : Integrable F volume := by
    simpa [F, Real.rpow_natCast] using hsq.integral_prod_left
  have hFnonneg (t : ℝ) : 0 ≤ F t := by
    apply integral_nonneg
    intro y
    positivity
  have hsections := hf.aestronglyMeasurable.prodMk_left
  have hsquares := hsq.prod_right_ae
  have hslice : ∀ᵐ t ∂volume, MemLp (fun y : Phase d => f (t, y)) 2 volume := by
    filter_upwards [hsections, hsquares] with t ht hsq_t
    exact (memLp_two_iff_integrable_sq_norm ht).2 hsq_t
  obtain ⟨C, hC⟩ := hk.bounded_above_of_compact_support hkK
  have hC_nonneg : 0 ≤ C := le_trans (norm_nonneg _) (hC 0)
  have hKxfinite : volume Kx ≠ (⊤ : ℝ≥0∞) := hKx.measure_ne_top
  have hindicator :
      MemLp (Kx.indicator (fun _ : Phase d => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hKx.measurableSet.nullMeasurableSet 1
      (Or.inr hKxfinite)
  have hkernelrep : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d =>
        k (z.1.2 - z.2) • (hf.aestronglyMeasurable.mk f) (z.1.1, z.2))
      ((volume.prod volume).prod volume) := by
    have hkmeas : StronglyMeasurable
        (fun z : (ℝ × Phase d) × Phase d => k (z.1.2 - z.2)) :=
      hk.stronglyMeasurable.comp_measurable (by fun_prop)
    have hfmeas : StronglyMeasurable
        (fun z : (ℝ × Phase d) × Phase d =>
          (hf.aestronglyMeasurable.mk f) (z.1.1, z.2)) :=
      hf.aestronglyMeasurable.stronglyMeasurable_mk.comp_measurable (by fun_prop)
    exact hkmeas.smul hfmeas |>.aestronglyMeasurable
  have hc0 : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        ∫ y, k (z.2 - y) • (hf.aestronglyMeasurable.mk f) (z.1, y) ∂volume)
      (volume.prod volume) := hkernelrep.integral_prod_right'
  have hsliceEq : ∀ᵐ t ∂volume, ∀ᵐ y ∂volume,
      (hf.aestronglyMeasurable.mk f) (t, y) = f (t, y) :=
    (Measure.ae_ae_of_ae_prod hf.aestronglyMeasurable.ae_eq_mk).mono fun t ht =>
      ht.mono fun y hy => hy.symm
  have hsliceEq' : ∀ᵐ z ∂(volume.prod volume), ∀ᵐ y ∂volume,
      (hf.aestronglyMeasurable.mk f) (z.1, y) = f (z.1, y) :=
    (Measure.quasiMeasurePreserving_fst (α := ℝ) (β := Phase d)
      (μ := volume) (ν := volume)).ae hsliceEq
  have hcEq : c =ᵐ[volume.prod volume]
      (fun z : ℝ × Phase d =>
        ∫ y, k (z.2 - y) • (hf.aestronglyMeasurable.mk f) (z.1, y) ∂volume) := by
    rw [Filter.EventuallyEq]
    filter_upwards [hsliceEq'] with z hz
    apply integral_congr_ae
    filter_upwards [hz] with y hy
    rw [hy]
  have hcmeas : AEStronglyMeasurable c (volume.prod volume) := hc0.congr hcEq.symm
  have hsqmeas : AEStronglyMeasurable (fun z => ‖c z‖ ^ 2) (volume.prod volume) :=
    (hcmeas.norm.aemeasurable.pow_const 2).aestronglyMeasurable
  have hKoutConst : Integrable
      (Kout.indicator (fun _ : Phase d => C ^ 2 * (volume Kx).toReal)) volume := by
    rw [integrable_indicator_iff hKout.measurableSet]
    exact integrableOn_const hKout.measure_ne_top
  have hmajor : Integrable
      (fun z : ℝ × Phase d => F z.1 *
        (Kout.indicator (fun _ : Phase d => C ^ 2 * (volume Kx).toReal)) z.2)
      (volume.prod volume) := hF.mul_prod hKoutConst
  have hboundT : ∀ᵐ t ∂volume, ∀ x,
      ‖‖c (t, x)‖ ^ 2‖ ≤ F t *
        (Kout.indicator (fun _ : Phase d => C ^ 2 * (volume Kx).toReal)) x := by
    filter_upwards [hslice] with t ht
    intro x
    have ht1 : MemLp (fun y : Phase d => f (t, y)) 1 volume :=
      ht.mono_exponent_of_measure_support_ne_top
        (fun y hy => hzero t y hy) hKxfinite (by norm_num)
    have hfsInt : Integrable (fun y : Phase d => f (t, y)) volume :=
      memLp_one_iff_integrable.mp ht1
    have hfsLocal : LocallyIntegrable (fun y : Phase d => f (t, y)) volume :=
      hfsInt.locallyIntegrable
    let fs : Phase d → E := fun y => f (t, y)
    have hfsCompact : HasCompactSupport fs := by
      apply HasCompactSupport.of_support_subset_isCompact hKx
      intro y hy
      have hne : fs y ≠ 0 := by simpa [Function.mem_support, fs] using hy
      by_contra hyx
      exact hne (by simpa [fs] using hzero t y hyx)
    have hconvExists : ConvolutionExists fs k L' volume :=
      hkK.convolutionExists_right L' hfsLocal hk
    have hconvEq (x : Phase d) : c (t, x) = (fs ⋆[L', volume] k) x := by
      change (∫ y, k (x - y) • fs y ∂volume) = _
      rw [convolution_def]
      rfl
    have hfsNorm : MemLp (fun y : Phase d => ‖fs y‖) 2 volume := ht.norm
    have hIndicatorInt :
        (∫ y, (Kx.indicator (fun _ : Phase d => (1 : ℝ)) y) ^ 2 ∂volume) =
          (volume Kx).toReal := by
      have heq : (fun y : Phase d =>
          (Kx.indicator (fun _ : Phase d => (1 : ℝ)) y) ^ 2) =
          Kx.indicator (fun _ : Phase d => (1 : ℝ)) := by
        funext y
        by_cases hy : y ∈ Kx <;> simp [hy]
      rw [heq, integral_indicator hKx.measurableSet, setIntegral_const]
      simp [Measure.real_def]
    have hIndicatorIntR :
        (∫ y, (Kx.indicator (fun _ : Phase d => (1 : ℝ)) y) ^ (2 : ℝ) ∂volume) =
          (volume Kx).toReal := by
      have heq : (fun y : Phase d =>
          (Kx.indicator (fun _ : Phase d => (1 : ℝ)) y) ^ (2 : ℝ)) =
          fun y => (Kx.indicator (fun _ : Phase d => (1 : ℝ)) y) ^ 2 := by
        funext y
        by_cases hy : y ∈ Kx <;> simp [hy]
      rw [heq, hIndicatorInt]
    have hIntegralReplace :
        (∫ y, ‖fs y‖ ∂volume) =
          ∫ y, ‖fs y‖ * Kx.indicator (fun _ : Phase d => (1 : ℝ)) y ∂volume := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : y ∈ Kx
      · simp [hy]
      · have hnorm : ‖fs y‖ = 0 := by simp [fs, hzero t y hy]
        simp [hy, hnorm]
    have hfsNormR : MemLp (fun y : Phase d => ‖fs y‖) (ENNReal.ofReal 2) volume := by
      simpa using hfsNorm
    have hindicatorR :
        MemLp (Kx.indicator (fun _ : Phase d => (1 : ℝ))) (ENNReal.ofReal 2) volume := by
      simpa using hindicator
    have hHolder := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
      hfsNormR hindicatorR
    have hL1 :
        (∫ y, ‖fs y‖ ∂volume) ≤
          Real.sqrt (F t) * Real.sqrt (volume Kx).toReal := by
      rw [hIntegralReplace]
      have hHolder' :
          (∫ y, ‖fs y‖ * Kx.indicator (fun _ : Phase d => (1 : ℝ)) y ∂volume) ≤
            (∫ y, ‖fs y‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
              (∫ y, (Kx.indicator (fun _ : Phase d => (1 : ℝ)) y) ^ (2 : ℝ) ∂volume) ^
                (1 / 2 : ℝ) := by
        have hindicator_nonneg (y : Phase d) :
            0 ≤ Kx.indicator (fun _ : Phase d => (1 : ℝ)) y := by
          by_cases hy : y ∈ Kx <;> simp [hy]
        simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (hindicator_nonneg _)] using hHolder
      calc
        (∫ y, ‖fs y‖ * Kx.indicator (fun _ : Phase d => (1 : ℝ)) y ∂volume) ≤
            (∫ y, ‖fs y‖ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) *
              (∫ y, (Kx.indicator (fun _ : Phase d => (1 : ℝ)) y) ^ (2 : ℝ) ∂volume) ^
                (1 / 2 : ℝ) := hHolder'
        _ = Real.sqrt (F t) * Real.sqrt (volume Kx).toReal := by
          rw [hIndicatorIntR, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hconvNorm (x : Phase d) : ‖c (t, x)‖ ≤ C * ∫ y, ‖fs y‖ ∂volume := by
      rw [hconvEq x]
      rw [convolution_def]
      calc
        ‖∫ y, L' (fs y) (k (x - y)) ∂volume‖ ≤
            ∫ y, ‖L' (fs y) (k (x - y))‖ ∂volume := norm_integral_le_integral_norm _
        _ ≤ ∫ y, C * ‖fs y‖ ∂volume := by
          apply integral_mono_ae (hconvExists x).norm (hfsInt.norm.const_mul C)
          filter_upwards with y
          calc
            ‖L' (fs y) (k (x - y))‖ = |k (x - y)| * ‖fs y‖ := by
              change ‖k (x - y) • fs y‖ = |k (x - y)| * ‖fs y‖
              rw [norm_smul, Real.norm_eq_abs]
            _ ≤ C * ‖fs y‖ := by
              apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
              simpa [Real.norm_eq_abs] using hC (x - y)
        _ = C * ∫ y, ‖fs y‖ ∂volume := by rw [integral_const_mul]
    have hpoint : ‖c (t, x)‖ ≤
        C * (Real.sqrt (F t) * Real.sqrt (volume Kx).toReal) :=
      hconvNorm x |>.trans (mul_le_mul_of_nonneg_left hL1 hC_nonneg)
    have hFnonneg_t : 0 ≤ F t := hFnonneg t
    have hMeasureNonneg : 0 ≤ (volume Kx).toReal := ENNReal.toReal_nonneg
    have hpointSq : ‖c (t, x)‖ ^ 2 ≤ C ^ 2 * F t * (volume Kx).toReal := by
      have hRnonneg : 0 ≤ C * (Real.sqrt (F t) * Real.sqrt (volume Kx).toReal) := by
        positivity
      calc
        ‖c (t, x)‖ ^ 2 ≤
            (C * (Real.sqrt (F t) * Real.sqrt (volume Kx).toReal)) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) hRnonneg).2 hpoint
        _ = C ^ 2 * F t * (volume Kx).toReal := by
          calc
            (C * (Real.sqrt (F t) * Real.sqrt (volume Kx).toReal)) ^ 2 =
                C ^ 2 * (Real.sqrt (F t)) ^ 2 * (Real.sqrt (volume Kx).toReal) ^ 2 := by ring
            _ = C ^ 2 * F t * (volume Kx).toReal := by
              rw [Real.sq_sqrt hFnonneg_t, Real.sq_sqrt hMeasureNonneg]
    by_cases hx : x ∈ Kout
    · simpa [Kout, hx, indicator_of_mem] using
        (show ‖c (t, x)‖ ^ 2 ≤ F t * (C ^ 2 * (volume Kx).toReal) from by nlinarith [hpointSq])
    · have hconvSupport : Function.support (fs ⋆[L', volume] k) ⊆ Kout := by
        calc
          Function.support (fs ⋆[L', volume] k) ⊆ Function.support fs + Function.support k :=
            support_convolution_subset L'
          _ ⊆ Kout := add_subset_add
            (by
              intro y hy
              have hne : fs y ≠ 0 := by simpa [Function.mem_support] using hy
              by_contra hyK
              exact hne (by simp [fs, hzero t y hyK]))
            (subset_tsupport k)
      have hzeroConv : (fs ⋆[L', volume] k) x = 0 := by
        by_contra hne
        exact hx (hconvSupport (by simpa [Function.mem_support] using hne))
      have hzeroC : c (t, x) = 0 := by rw [hconvEq x, hzeroConv]
      simp [hzeroC, hx]
  have hbound : ∀ᵐ z ∂(volume.prod volume),
      ‖‖c z‖ ^ 2‖ ≤ F z.1 *
        (Kout.indicator (fun _ : Phase d => C ^ 2 * (volume Kx).toReal)) z.2 := by
    filter_upwards [
      (Measure.quasiMeasurePreserving_fst (α := ℝ) (β := Phase d)
        (μ := volume) (ν := volume)).ae hboundT]
      with z hz
    exact hz z.2
  have hsqint : Integrable (fun z : ℝ × Phase d => ‖c z‖ ^ 2) (volume.prod volume) :=
    hmajor.mono' hsqmeas hbound
  exact (memLp_two_iff_integrable_sq_norm hcmeas).2 hsqint

/-- The compact-slice convolution and each of its momentum derivatives are square integrable, and
almost every time slice is smooth (a step in the proof of equation
(ca:eq:kinetic-force-energy-error), supporting the force-energy estimate). -/
theorem forceEnergyCompactSliceConvolution {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℝ × Phase d → E) (hf : MemLp f 2 (volume.prod volume))
    (hfK : HasCompactSupport f) (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k)
    (hkK : HasCompactSupport k) :
    let c : ℝ × Phase d → E := fun z => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume
    MemLp c 2 (volume.prod volume) ∧
      (∀ v : Phase d, MemLp (fun z => fderiv ℝ (fun x => c (z.1, x)) z.2 v)
        2 (volume.prod volume)) ∧
      (∀ᵐ t ∂volume, ContDiff ℝ ∞ (fun x => c (t, x))) := by
  dsimp only
  let c : ℝ × Phase d → E := fun z => ∫ y, k (z.2 - y) • f (z.1, y) ∂volume
  change MemLp c 2 (volume.prod volume) ∧
    (∀ v : Phase d, MemLp (fun z => fderiv ℝ (fun x => c (z.1, x)) z.2 v)
      2 (volume.prod volume)) ∧
    (∀ᵐ t ∂volume, ContDiff ℝ ∞ (fun x => c (t, x)))
  have hc : MemLp c 2 (volume.prod volume) :=
    forceEnergyCompactSliceMemLp f hf hfK k hk.continuous hkK
  have hkvMem (v : Phase d) :
      MemLp (fun z : ℝ × Phase d =>
        ∫ y, (fderiv ℝ k (z.2 - y) v) • f (z.1, y) ∂volume)
        2 (volume.prod volume) := by
    have hkv : Continuous (fun y : Phase d => fderiv ℝ k y v) :=
      (hk.continuous_fderiv_apply (by simp)).comp
        (continuous_id.prodMk continuous_const)
    exact forceEnergyCompactSliceMemLp f hf hfK _ hkv (hkK.fderiv_apply ℝ v)
  have hderivEq : ∀ v : Phase d,
      (fun z : ℝ × Phase d => fderiv ℝ (fun x => c (z.1, x)) z.2 v) =ᵐ[volume.prod volume]
        (fun z => ∫ y, (fderiv ℝ k (z.2 - y) v) • f (z.1, y) ∂volume) := by
    intro v
    have hslice := (hf.aestronglyMeasurable.prodMk_left)
    have hsquare :=
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).prod_right_ae
    have hsliceLp : ∀ᵐ t ∂volume, MemLp (fun y : Phase d => f (t, y)) 2 volume := by
      filter_upwards [hslice, hsquare] with t ht hs
      exact (memLp_two_iff_integrable_sq_norm ht).2 hs
    have hderivT : ∀ᵐ t ∂volume, ∀ x : Phase d,
        fderiv ℝ (fun x => c (t, x)) x v =
          ∫ y, (fderiv ℝ k (x - y) v) • f (t, y) ∂volume := by
      filter_upwards [hsliceLp] with t ht
      have ht1 : MemLp (fun y : Phase d => f (t, y)) 1 volume :=
        ht.mono_exponent_of_measure_support_ne_top
          (fun y hy => by
            let Kx : Set (Phase d) := Prod.snd '' tsupport f
            have hzero : f (t, y) = 0 := by
              apply image_eq_zero_of_notMem_tsupport
              intro hty
              exact hy ⟨(t, y), hty, rfl⟩
            exact hzero)
          (hfK.isCompact.image continuous_snd).measure_ne_top (by norm_num)
      have hfsInt : Integrable (fun y : Phase d => f (t, y)) volume :=
        memLp_one_iff_integrable.mp ht1
      have hfsLocal : LocallyIntegrable (fun y : Phase d => f (t, y)) volume :=
        hfsInt.locallyIntegrable
      let fs : Phase d → E := fun y => f (t, y)
      let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
      let L' : E →L[ℝ] ℝ →L[ℝ] E := L.flip
      have hcfun : (fun x => c (t, x)) = fs ⋆[L', volume] k := by
        funext x
        change (∫ y, k (x - y) • fs y ∂volume) = _
        rw [convolution_def]
        rfl
      have hk1 : ContDiff ℝ 1 k := hk.of_le (by norm_num)
      intro x
      rw [hcfun]
      have hder := hkK.hasFDerivAt_convolution_right L' hfsLocal hk1 x
      rw [hder.fderiv]
      rw [convolution_precompR_apply L' hfsLocal (hkK.fderiv ℝ)
        (hk.continuous_fderiv (by simp)) x v]
      rfl
    have hderivEq' : ∀ᵐ z : ℝ × Phase d ∂(volume.prod volume), ∀ x : Phase d,
        fderiv ℝ (fun x => c (z.1, x)) x v =
          ∫ y, (fderiv ℝ k (x - y) v) • f (z.1, y) ∂volume :=
      (Measure.quasiMeasurePreserving_fst (α := ℝ) (β := Phase d)
        (μ := volume) (ν := volume)).ae hderivT
    filter_upwards [hderivEq'] with z hz
    exact hz z.2
  have hsmooth : ∀ᵐ t ∂volume, ContDiff ℝ ∞ (fun x => c (t, x)) := by
    have hsquare :=
      ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).prod_right_ae
    have hslice := hf.aestronglyMeasurable.prodMk_left
    have hsliceLp : ∀ᵐ t ∂volume, MemLp (fun y : Phase d => f (t, y)) 2 volume := by
      filter_upwards [hslice, hsquare] with t ht hs
      exact (memLp_two_iff_integrable_sq_norm ht).2 hs
    filter_upwards [hsliceLp] with t ht
    have ht1 : MemLp (fun y : Phase d => f (t, y)) 1 volume :=
      ht.mono_exponent_of_measure_support_ne_top
        (fun y hy => by
          apply image_eq_zero_of_notMem_tsupport
          intro hty
          exact hy ⟨(t, y), hty, rfl⟩)
        (hfK.isCompact.image continuous_snd).measure_ne_top (by norm_num)
    have hfsInt : Integrable (fun y : Phase d => f (t, y)) volume :=
      memLp_one_iff_integrable.mp ht1
    have hfsLocal : LocallyIntegrable (fun y : Phase d => f (t, y)) volume :=
      hfsInt.locallyIntegrable
    let fs : Phase d → E := fun y => f (t, y)
    let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
    let L' : E →L[ℝ] ℝ →L[ℝ] E := L.flip
    have hcfun : (fun x => c (t, x)) = fs ⋆[L', volume] k := by
      funext x
      change (∫ y, k (x - y) • fs y ∂volume) = _
      rw [convolution_def]
      rfl
    rw [hcfun]
    exact hkK.contDiff_convolution_right L' hfsLocal hk
  refine ⟨hc, ?_, hsmooth⟩
  intro v
  exact (memLp_congr_ae (hderivEq v)).2 (hkvMem v)

end GKEK.Internal.Cauchy
