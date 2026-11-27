/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemGroup
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.RetardedRegularity
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.DerivativeRegularity
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.BandIntegrable
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.TruncatedIntegrable
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.CutoffDerivative
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.LongDerivatives
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.IntegratedSegment
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.SplitShift

import TauCeti.MeasureTheory.Integral.SchurTest

/-! # Shift bounds for truncated retarded kernels

The shift bound step in the proof of the whole-space translation estimate. -/

@[expose] public section

open MeasureTheory
open intervalIntegral
open scoped ENNReal ContDiff

namespace GKEK.Internal.Regularity

private lemma positionShiftByDerivative {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : GKEK.Pos d → E) (hf : ContDiff ℝ 1 f)
    (x a : GKEK.Pos d) :
    ‖f (x + a) - f x‖ ≤ ‖a‖ * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (x + s • a)‖ := by
  let path : ℝ → E := fun s => f (x + s • a)
  have hpath (s : ℝ) : HasDerivAt path (fderiv ℝ f (x + s • a) a) s := by
    have hline : HasDerivAt (fun r : ℝ => x + r • a) a s := by
      simpa [smul_eq_mul, mul_comm] using (hasDerivAt_id s).smul_const a |>.const_add x
    have hf' : HasFDerivAt f (fderiv ℝ f (x + s • a)) (x + s • a) :=
      (hf.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    change HasDerivAt (f ∘ (fun r : ℝ => x + r • a)) _ _
    exact hf'.comp_hasDerivAt s hline
  have hcont : Continuous (fun s : ℝ => fderiv ℝ f (x + s • a) a) := by
    fun_prop
  have hcontOp : Continuous (fun s : ℝ => fderiv ℝ f (x + s • a)) := by
    exact (hf.continuous_fderiv (by norm_num)).comp (by fun_prop)
  have hcontNorm : Continuous (fun s : ℝ => ‖fderiv ℝ f (x + s • a)‖) := hcontOp.norm
  have hEq : (∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • a) a) = f (x + a) - f x := by
    simpa [path] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hpath s) (hcont.intervalIntegrable (0 : ℝ) 1)
  calc
    ‖f (x + a) - f x‖ = ‖∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • a) a‖ := by rw [hEq]
    _ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (x + s • a) a‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ s in (0 : ℝ)..1, (‖fderiv ℝ f (x + s • a)‖ * ‖a‖) := by
      apply intervalIntegral.integral_mono_on
        (μ := volume) (a := (0 : ℝ)) (b := 1) (hab := by norm_num)
        (hf := hcont.norm.intervalIntegrable (0 : ℝ) 1)
        (hg := (hcontNorm.mul continuous_const).intervalIntegrable (0 : ℝ) 1)
      intro s hs
      exact (ContinuousLinearMap.le_opNorm (fderiv ℝ f (x + s • a)) a)
    _ = ‖a‖ * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (x + s • a)‖ := by
      rw [intervalIntegral.integral_mul_const]
      ring

private lemma kolmogorovInvMul_positionShift {d : ℕ}
    (z z' : ℝ × GKEK.Phase d) (a : GKEK.Pos d) :
    GKEK.kolmogorovMul (GKEK.kolmogorovInv z')
        (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) =
      ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1,
        GKEK.Phase.mk ((GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2.q + a)
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2.p) := by
  simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk,
    GKEK.Phase.q, GKEK.Phase.p]
  abel

private lemma kolmogorovInv_involutive_local {d : ℕ} (z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovInv (GKEK.kolmogorovInv z) = z := by
  rcases z with ⟨t, x⟩
  change GKEK.kolmogorovInv (-t, GKEK.Phase.mk (-x.q + t • x.p) (-x.p)) = (t, x)
  simp [GKEK.kolmogorovInv, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  abel

@[fun_prop] private theorem continuousPhaseMk_local {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous (fun x => WithLp.toLp 2 x)
  exact WithLp.prod_continuous_toLp 2 _ _

@[fun_prop] private theorem continuousPhaseQ_local {d : ℕ} :
    Continuous (GKEK.Phase.q (d := d)) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
  exact continuous_fst.comp (WithLp.prod_continuous_ofLp 2 _ _)

@[fun_prop] private theorem continuousPhaseP_local {d : ℕ} :
    Continuous (GKEK.Phase.p (d := d)) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
  exact continuous_snd.comp (WithLp.prod_continuous_ofLp 2 _ _)

private theorem continuousKolmogorovMul_local {d : ℕ} :
    Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul x.1 x.2) := by
  have ht : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.1 + x.2.1) := by fun_prop
  have hq : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p) := by fun_prop
  have hp : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      x.1.2.p + x.2.2.p) := by fun_prop
  have hphase : Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)) :=
    continuousPhaseMk_local.comp (hq.prodMk hp)
  change Continuous (fun x : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
    (x.1.1 + x.2.1,
      GKEK.Phase.mk (x.1.2.q + x.2.2.q + x.2.1 • x.1.2.p)
        (x.1.2.p + x.2.2.p)))
  exact ht.prodMk hphase

private theorem continuousKolmogorovInv_local {d : ℕ} :
    Continuous (GKEK.kolmogorovInv (d := d)) := by
  have ht : Continuous (fun z : ℝ × GKEK.Phase d => -z.1) := by fun_prop
  have hq : Continuous (fun z : ℝ × GKEK.Phase d => -z.2.q + z.1 • z.2.p) := by fun_prop
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => -z.2.p) := by fun_prop
  have hphase : Continuous (fun z : ℝ × GKEK.Phase d =>
      GKEK.Phase.mk (-z.2.q + z.1 • z.2.p) (-z.2.p)) :=
    continuousPhaseMk_local.comp (hq.prodMk hp)
  change Continuous (fun z : ℝ × GKEK.Phase d =>
    (-z.1, GKEK.Phase.mk (-z.2.q + z.1 • z.2.p) (-z.2.p)))
  exact ht.prodMk hphase

private lemma kolmogorovMulLeftMeasurePreserving_local {d : ℕ}
    (b : ℝ × GKEK.Phase d) :
    MeasurePreserving (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z)
      volume volume := by
  classical
  have hgroup := group (d := d) b (fun _ => (0 : ℝ≥0∞)) (fun _ => 0)
    (by fun_prop) (by fun_prop) (fun _ => (0 : ℝ)) (by fun_prop)
  rcases hgroup with ⟨hjac, _, _⟩
  rcases hjac with ⟨_, _, _, hleft, _, _, _⟩
  have hf : Measurable (fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z) :=
    hleft.continuous.measurable
  refine ⟨hf, ?_⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hf hs]
  let k : ℝ × GKEK.Phase d → ℝ≥0∞ := s.indicator fun _ => 1
  have hk : Measurable k := measurable_const.indicator hs
  have hchange := (fubiniInv (d := d) k hk).1 (GKEK.kolmogorovInv b)
  have hdouble : GKEK.kolmogorovInv (GKEK.kolmogorovInv b) = b :=
    kolmogorovInv_involutive_local b
  have hpreimage :
      (fun z : ℝ × GKEK.Phase d => k (GKEK.kolmogorovMul b z)) =
        ((fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z) ⁻¹' s).indicator
          (fun _ => (1 : ℝ≥0∞)) := by
    funext z
    simp [k, Set.indicator]
  rw [hdouble] at hchange
  have hleftInt :
      (∫⁻ z, k (GKEK.kolmogorovMul b z) ∂volume) =
        volume ((fun z : ℝ × GKEK.Phase d => GKEK.kolmogorovMul b z) ⁻¹' s) := by
    rw [hpreimage, lintegral_indicator (hs.preimage hf)]
    simp
  have hrightInt : (∫⁻ z, k z ∂volume) = volume s := by
    simp [k, hs]
  rw [hleftInt, hrightInt] at hchange
  exact hchange

private def positionTranslate_local {d : ℕ} (a : GKEK.Pos d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p)

private theorem positionTranslateMeasurePreserving_local {d : ℕ} (a : GKEK.Pos d) :
    MeasurePreserving (positionTranslate_local a) volume volume := by
  have hmap : positionTranslate_local a =
      fun z : ℝ × GKEK.Phase d =>
        GKEK.kolmogorovMul (0, GKEK.Phase.mk a 0) z := by
    funext z
    simp [positionTranslate_local, GKEK.kolmogorovMul, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
    abel
  rw [hmap]
  exact kolmogorovMulLeftMeasurePreserving_local (0, GKEK.Phase.mk a 0)

private def positionTranslateEquiv_local {d : ℕ} (a : GKEK.Pos d) :
    (ℝ × GKEK.Phase d) ≃ᵐ (ℝ × GKEK.Phase d) := by
  refine ⟨⟨positionTranslate_local a, positionTranslate_local (-a), ?_, ?_⟩, ?_, ?_⟩
  · intro z
    dsimp [positionTranslate_local]
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      abel
  · intro z
    dsimp [positionTranslate_local]
    apply Prod.ext
    · rfl
    · apply WithLp.ofLp_injective
      simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
      abel
  · exact (positionTranslateMeasurePreserving_local a).measurable
  · exact (positionTranslateMeasurePreserving_local (-a)).measurable

private theorem positionTranslateEquivMeasurePreserving_local {d : ℕ} (a : GKEK.Pos d) :
    MeasurePreserving (positionTranslateEquiv_local a) volume volume :=
  positionTranslateMeasurePreserving_local a

private theorem integrablePositionTranslate_local {d : ℕ}
    (a : GKEK.Pos d) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × GKEK.Phase d → E) (hf : Integrable f) :
    Integrable (f ∘ positionTranslate_local a) :=
  (positionTranslateMeasurePreserving_local a).integrable_comp_of_integrable hf

private theorem positionShiftDifferenceL1_local {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : GKEK.Pos d) (f : ℝ × GKEK.Phase d → E) (hf : Integrable f) :
    Integrable (fun z => f (positionTranslate_local a z) - f z) ∧
    (∫ z, ‖f (positionTranslate_local a z) - f z‖ ∂volume) ≤
      2 * (∫ z, ‖f z‖ ∂volume) := by
  let fshift : ℝ × GKEK.Phase d → E := f ∘ positionTranslate_local a
  have hfshift : Integrable fshift := integrablePositionTranslate_local a f hf
  have hfdiff : Integrable (fun z => fshift z - f z) := hfshift.sub hf
  have hnormShift : Integrable (fun z => ‖fshift z‖) := hfshift.norm
  have hnorm : Integrable (fun z => ‖f z‖) := hf.norm
  have hnormEq : (∫ z, ‖fshift z‖ ∂volume) = ∫ z, ‖f z‖ ∂volume := by
    change (∫ z, ‖f (positionTranslate_local a z)‖ ∂volume) = _
    exact (positionTranslateEquivMeasurePreserving_local a).integral_comp'
      (fun z => ‖f z‖)
  refine ⟨?_, ?_⟩
  · simpa [fshift] using hfdiff
  · calc
      (∫ z, ‖fshift z - f z‖ ∂volume) ≤
          ∫ z, (‖fshift z‖ + ‖f z‖) ∂volume := by
        apply integral_mono_ae hfdiff.norm (hnormShift.add hnorm)
        filter_upwards with z
        exact norm_sub_le _ _
      _ = (∫ z, ‖fshift z‖ ∂volume) + ∫ z, ‖f z‖ ∂volume :=
        integral_add hnormShift hnorm
      _ = 2 * (∫ z, ‖f z‖ ∂volume) := by rw [hnormEq]; ring

-- Fubini integrates a measurable family of measure-preserving translations over the segment.
-- This higher limit is needed for the nested integral congruence in the group convolution.
set_option maxHeartbeats 400000 in
private theorem scalarConvolutionPositionShift_local {d : ℕ}
    (k h : ℝ × GKEK.Phase d → ℝ) (a : GKEK.Pos d) (z : ℝ × GKEK.Phase d) :
    (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z')
      (positionTranslate_local a z)) * h z' ∂volume) =
    (∫ z', (k ∘ positionTranslate_local a)
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z'
  dsimp [Function.comp, positionTranslate_local]
  rw [kolmogorovInvMul_positionShift]

private theorem vectorConvolutionPositionShift_local {d : ℕ}
    (k h : ℝ × GKEK.Phase d → GKEK.Pos d) (a : GKEK.Pos d)
    (z : ℝ × GKEK.Phase d) :
    (∫ z', inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z')
      (positionTranslate_local a z))) (h z') ∂volume) =
    (∫ z', inner ℝ ((k ∘ positionTranslate_local a)
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume) := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z'
  dsimp [Function.comp, positionTranslate_local]
  rw [kolmogorovInvMul_positionShift]

private theorem measureConvolutionPositionShift_local {d : ℕ}
    (k : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    (a : GKEK.Pos d) (z : ℝ × GKEK.Phase d) :
    (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z')
      (positionTranslate_local a z)) ∂m) =
    (∫ z', (k ∘ positionTranslate_local a)
      (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) := by
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z'
  dsimp [Function.comp, positionTranslate_local]
  rw [kolmogorovInvMul_positionShift]

private lemma measurableKolmogorovInvMul_local {d : ℕ} :
    Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) := by
  have hpair : Continuous (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      (GKEK.kolmogorovInv p.2, p.1)) :=
    (continuousKolmogorovInv_local.comp continuous_snd).prodMk continuous_fst
  exact (continuousKolmogorovMul_local.comp hpair).measurable

private theorem scalarConvolutionL1_local {d : ℕ}
    (k h : ℝ × GKEK.Phase d → ℝ) (hk : Measurable k)
    (hki : Integrable k) (hhi : Integrable h) :
    Integrable (fun z => ∫ z',
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) ∧
    (∫ z, |∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume|
        ∂volume) ≤
      (∫ z, |k z| ∂volume) * (∫ z, |h z| ∂volume) := by
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖h z‖ₑ
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) :=
    measurableKolmogorovInvMul_local
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g volume := hhi.aestronglyMeasurable.eNorm
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  let H : ℝ≥0∞ := ∫⁻ z, ‖h z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂volume, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤
      ∫⁻ z, ‖k z‖ₑ ∂volume
    exact (fubiniInv (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z' |>.le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂volume ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := volume) hK.aemeasurable hg (p := (1 : ℝ))
    (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume) ≤ B * H := by
    simpa [K, g, B, H] using hSchur
  have hcMeas : AEStronglyMeasurable c volume := by
    have hprod : AEStronglyMeasurable
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) * h p.2)
        (volume.prod volume) := by
      exact (hk.comp hmap).aestronglyMeasurable.mul
        hhi.aestronglyMeasurable.comp_snd
    change AEStronglyMeasurable (fun z => ∫ z',
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) volume
    exact hprod.integral_prod_right'
  have hpoint : ∀ z, ‖c z‖ₑ ≤ ∫⁻ z', K z z' * g z' ∂volume := by
    intro z
    calc
      ‖c z‖ₑ ≤ ∫⁻ z', ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z'‖ₑ ∂volume :=
        eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ z', K z z' * g z' ∂volume := by
        simp [K, g, eNorm_mul]
  have hcBound : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ B * H := by
    calc
      (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ ∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume :=
        lintegral_mono fun z => hpoint z
      _ ≤ B * H := hSchur'
  have hBlt : B < ⊤ := by
    exact (hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral)
  have hHlt : H < ⊤ := by
    exact (hasFiniteIntegral_iff_eNorm.mp hhi.hasFiniteIntegral)
  have hProdlt : B * H < ⊤ := ENNReal.mul_lt_top hBlt hHlt
  have hcInt : Integrable c volume := by
    refine ⟨hcMeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt hcBound hProdlt
  have hboundENN : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤
      (∫⁻ z, ‖k z‖ₑ ∂volume) * (∫⁻ z, ‖h z‖ₑ ∂volume) := by
    simpa only [B, H] using hcBound
  have hboundReal := hboundENN
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hcInt,
    ← ofReal_integral_norm_eq_lintegral_eNorm hki,
    ← ofReal_integral_norm_eq_lintegral_eNorm hhi] at hboundReal
  refine ⟨?_, ?_⟩
  · simpa [c] using hcInt
  · have hnonnegK : 0 ≤ ∫ z, ‖k z‖ ∂volume :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    have hnonnegH : 0 ≤ ∫ z, ‖h z‖ ∂volume :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    rw [← ENNReal.ofReal_mul hnonnegK] at hboundReal
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hnonnegK hnonnegH)).mp hboundReal
    simpa [Real.norm_eq_abs, hnonnegK, hnonnegH] using hreal

private theorem scalarConvolutionIntegrandIntegrable_local {d : ℕ}
    (k h : ℝ × GKEK.Phase d → ℝ) (hk : Measurable k)
    (hki : Integrable k) (hhi : Integrable h) :
    Integrable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) * h p.2)
      (volume.prod volume) := by
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖h z‖ₑ
  let f : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ := fun p =>
    k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) * h p.2
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) :=
    measurableKolmogorovInvMul_local
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g volume := hhi.aestronglyMeasurable.eNorm
  have hf : AEStronglyMeasurable f (volume.prod volume) := by
    dsimp [f]
    exact (hk.comp hmap).aestronglyMeasurable.mul
      (hhi.aestronglyMeasurable.comp_snd)
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  let H : ℝ≥0∞ := ∫⁻ z, ‖h z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂volume, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤
      ∫⁻ z, ‖k z‖ₑ ∂volume
    exact (fubiniInv (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z' |>.le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂volume ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := volume) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume) ≤ B * H := by
    simpa [K, g, B, H] using hSchur
  have hBlt : B < ⊤ := hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral
  have hHlt : H < ⊤ := hasFiniteIntegral_iff_eNorm.mp hhi.hasFiniteIntegral
  have hProdlt : B * H < ⊤ := ENNReal.mul_lt_top hBlt hHlt
  have hFin : (∫⁻ p, ‖f p‖ₑ ∂(volume.prod volume)) < ⊤ := by
    calc
      (∫⁻ p, ‖f p‖ₑ ∂(volume.prod volume)) =
          ∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume := by
        rw [MeasureTheory.lintegral_prod (μ := volume) (ν := volume)
          (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => ‖f p‖ₑ) hf.eNorm]
        simp [f, K, g, eNorm_mul]
      _ ≤ B * H := hSchur'
      _ < ⊤ := hProdlt
  exact ⟨hf, (hasFiniteIntegral_iff_eNorm).mpr hFin⟩

private theorem scalarConvolutionDifferenceL1_local {d : ℕ}
    (k k' h : ℝ × GKEK.Phase d → ℝ)
    (hk : Measurable k) (hk' : Measurable k')
    (hki : Integrable k) (hk'i : Integrable k') (hhi : Integrable h) :
    (∫ z, |(∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) -
        (∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume)| ∂volume) ≤
      (∫ z, |k z - k' z| ∂volume) * (∫ z, |h z| ∂volume) := by
  let kdiff : ℝ × GKEK.Phase d → ℝ := fun z => k z - k' z
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', kdiff (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
  let c₁ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
  let c₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
  have hkiDiff : Integrable kdiff := hki.sub hk'i
  have hkDiff : Measurable kdiff := hk.sub hk'
  have hProd₁ := scalarConvolutionIntegrandIntegrable_local k h hk hki hhi
  have hProd₂ := scalarConvolutionIntegrandIntegrable_local k' h hk' hk'i hhi
  have hSections₁ := hProd₁.prod_right_ae
  have hSections₂ := hProd₂.prod_right_ae
  have hcEq : c₁ =ᵐ[volume] fun z => c z + c₂ z := by
    filter_upwards [hSections₁, hSections₂] with z hz₁ hz₂
    have hsub :
        (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) -
          (∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) =
        c z := by
      rw [← integral_sub hz₁ hz₂]
      dsimp [c, kdiff]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z'
      ring
    have hEq :
        (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) =
          c z + (∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) := by
      linarith
    simpa [c₂] using hEq
  have hconvDiff := scalarConvolutionL1_local kdiff h hkDiff hkiDiff hhi
  have hc₁ := scalarConvolutionL1_local k h hk hki hhi
  have hc₂ := scalarConvolutionL1_local k' h hk' hk'i hhi
  have hcNorm : Integrable (fun z => |c₁ z - c₂ z|) := (hc₁.1.sub hc₂.1).norm
  have hdiffNorm : Integrable (fun z => |c z|) := hconvDiff.1.norm
  have hboundCore : (∫ z, |c₁ z - c₂ z| ∂volume) ≤ ∫ z, |c z| ∂volume := by
    apply integral_mono_ae hcNorm hdiffNorm
    filter_upwards [hcEq] with z hz
    have hz' : c₁ z - c₂ z = c z := by linarith [hz]
    rw [hz']
  calc
    (∫ z, |c₁ z - c₂ z| ∂volume) ≤ ∫ z, |c z| ∂volume := hboundCore
    _ ≤ (∫ z, |kdiff z| ∂volume) * (∫ z, |h z| ∂volume) := by
      simpa [c, kdiff] using hconvDiff.2

private theorem vectorConvolutionL1_local {d : ℕ}
    (k h : ℝ × GKEK.Phase d → GKEK.Pos d) (hk : Measurable k)
    (hki : Integrable k) (hhi : Integrable h) :
    Integrable (fun z => ∫ z', inner ℝ
      (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume) ∧
    (∫ z, ‖∫ z', inner ℝ
      (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume‖ ∂volume) ≤
      (∫ z, ‖k z‖ ∂volume) * (∫ z, ‖h z‖ ∂volume) := by
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖h z‖ₑ
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) :=
    measurableKolmogorovInvMul_local
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g volume := hhi.aestronglyMeasurable.eNorm
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  let H : ℝ≥0∞ := ∫⁻ z, ‖h z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂volume, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤
      ∫⁻ z, ‖k z‖ₑ ∂volume
    exact (fubiniInv (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z' |>.le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂volume ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := volume) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume) ≤ B * H := by
    simpa [K, g, B, H] using hSchur
  have hcMeas : AEStronglyMeasurable c volume := by
    have hprod : AEStronglyMeasurable
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1)) (h p.2))
        (volume.prod volume) := by
      exact continuous_inner.comp_aestronglyMeasurable
        ((hk.comp hmap).aestronglyMeasurable.prodMk
          (hhi.aestronglyMeasurable.comp_snd))
    change AEStronglyMeasurable (fun z => ∫ z',
      inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z') ∂volume) volume
    exact hprod.integral_prod_right'
  have hpoint : ∀ z, ‖c z‖ₑ ≤ ∫⁻ z', K z z' * g z' ∂volume := by
    intro z
    calc
      ‖c z‖ₑ ≤ ∫⁻ z', ‖inner ℝ
          (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z')‖ₑ ∂volume :=
        eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ z', K z z' * g z' ∂volume := by
        apply lintegral_mono
        intro z'
        dsimp [K, g]
        exact eNorm_inner_le_eNorm _ _
  have hcBound : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ B * H := by
    calc
      (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ ∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume :=
        lintegral_mono fun z => hpoint z
      _ ≤ B * H := hSchur'
  have hBlt : B < ⊤ := hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral
  have hHlt : H < ⊤ := hasFiniteIntegral_iff_eNorm.mp hhi.hasFiniteIntegral
  have hProdlt : B * H < ⊤ := ENNReal.mul_lt_top hBlt hHlt
  have hcInt : Integrable c volume := by
    refine ⟨hcMeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt hcBound hProdlt
  have hboundENN : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤
      (∫⁻ z, ‖k z‖ₑ ∂volume) * (∫⁻ z, ‖h z‖ₑ ∂volume) := by
    simpa only [B, H] using hcBound
  have hboundReal := hboundENN
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hcInt,
    ← ofReal_integral_norm_eq_lintegral_eNorm hki,
    ← ofReal_integral_norm_eq_lintegral_eNorm hhi] at hboundReal
  refine ⟨?_, ?_⟩
  · simpa [c] using hcInt
  · have hnonnegK : 0 ≤ ∫ z, ‖k z‖ ∂volume :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    have hnonnegH : 0 ≤ ∫ z, ‖h z‖ ∂volume :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    rw [← ENNReal.ofReal_mul hnonnegK] at hboundReal
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hnonnegK hnonnegH)).mp hboundReal
    simpa using hreal

private theorem vectorConvolutionIntegrandIntegrable_local {d : ℕ}
    (k h : ℝ × GKEK.Phase d → GKEK.Pos d) (hk : Measurable k)
    (hki : Integrable k) (hhi : Integrable h) :
    Integrable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1)) (h p.2))
      (volume.prod volume) := by
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun z => ‖h z‖ₑ
  let f : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ := fun p =>
    inner ℝ (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1)) (h p.2)
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) :=
    measurableKolmogorovInvMul_local
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g volume := hhi.aestronglyMeasurable.eNorm
  have hf : AEStronglyMeasurable f (volume.prod volume) := by
    dsimp [f]
    exact continuous_inner.comp_aestronglyMeasurable
      ((hk.comp hmap).aestronglyMeasurable.prodMk hhi.aestronglyMeasurable.comp_snd)
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  let H : ℝ≥0∞ := ∫⁻ z, ‖h z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂volume, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤
      ∫⁻ z, ‖k z‖ₑ ∂volume
    exact (fubiniInv (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z' |>.le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂volume ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := volume) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume) ≤ B * H := by
    simpa [K, g, B, H] using hSchur
  have hBlt : B < ⊤ := hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral
  have hHlt : H < ⊤ := hasFiniteIntegral_iff_eNorm.mp hhi.hasFiniteIntegral
  have hProdlt : B * H < ⊤ := ENNReal.mul_lt_top hBlt hHlt
  have hFin : (∫⁻ p, ‖f p‖ₑ ∂(volume.prod volume)) < ⊤ := by
    calc
      (∫⁻ p, ‖f p‖ₑ ∂(volume.prod volume)) =
          ∫⁻ z, ∫⁻ z', ‖inner ℝ
            (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (h z')‖ₑ ∂volume ∂volume := by
        rw [MeasureTheory.lintegral_prod (μ := volume) (ν := volume)
          (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => ‖f p‖ₑ) hf.eNorm]
      _ ≤ ∫⁻ z, ∫⁻ z', K z z' * g z' ∂volume ∂volume := by
        apply lintegral_mono
        intro z
        apply lintegral_mono
        intro z'
        exact eNorm_inner_le_eNorm _ _
      _ ≤ B * H := hSchur'
      _ < ⊤ := hProdlt
  exact ⟨hf, (hasFiniteIntegral_iff_eNorm).mpr hFin⟩

private theorem vectorConvolutionDifferenceL1_local {d : ℕ}
    (k k' F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (hk : Measurable k) (hk' : Measurable k')
    (hki : Integrable k) (hk'i : Integrable k') (hFi : Integrable F) :
    (∫ z, ‖(∫ z', inner ℝ
          (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) -
        (∫ z', inner ℝ
          (k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume)‖ ∂volume) ≤
      (∫ z, ‖k z - k' z‖ ∂volume) * (∫ z, ‖F z‖ ∂volume) := by
  let kdiff : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => k z - k' z
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', inner ℝ
      (kdiff (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume
  let c₁ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', inner ℝ
      (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume
  let c₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', inner ℝ
      (k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume
  have hkiDiff : Integrable kdiff := hki.sub hk'i
  have hkDiff : Measurable kdiff := hk.sub hk'
  have hProd₁ := vectorConvolutionIntegrandIntegrable_local k F hk hki hFi
  have hProd₂ := vectorConvolutionIntegrandIntegrable_local k' F hk' hk'i hFi
  have hSections₁ := hProd₁.prod_right_ae
  have hSections₂ := hProd₂.prod_right_ae
  have hcEq : c₁ =ᵐ[volume] fun z => c z + c₂ z := by
    filter_upwards [hSections₁, hSections₂] with z hz₁ hz₂
    have hsub :
        (∫ z', inner ℝ
          (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) -
          (∫ z', inner ℝ
          (k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) = c z := by
      rw [← integral_sub hz₁ hz₂]
      dsimp [c, kdiff]
      apply MeasureTheory.integral_congr_ae
      filter_upwards with z'
      simp [inner_sub_left]
    have hEq :
        (∫ z', inner ℝ
          (k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) =
          c z + (∫ z', inner ℝ
            (k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) := by
      linarith
    simpa [c₂] using hEq
  have hconvDiff := vectorConvolutionL1_local kdiff F hkDiff hkiDiff hFi
  have hc₁ := vectorConvolutionL1_local k F hk hki hFi
  have hc₂ := vectorConvolutionL1_local k' F hk' hk'i hFi
  have hcNorm : Integrable (fun z => ‖c₁ z - c₂ z‖) := (hc₁.1.sub hc₂.1).norm
  have hdiffNorm : Integrable (fun z => ‖c z‖) := (hconvDiff.1).norm
  have hboundCore : (∫ z, ‖c₁ z - c₂ z‖ ∂volume) ≤ ∫ z, ‖c z‖ ∂volume := by
    apply integral_mono_ae hcNorm hdiffNorm
    filter_upwards [hcEq] with z hz
    have hz' : c₁ z - c₂ z = c z := by linarith [hz]
    rw [hz']
  calc
    (∫ z, ‖c₁ z - c₂ z‖ ∂volume) ≤ ∫ z, ‖c z‖ ∂volume := hboundCore
    _ ≤ (∫ z, ‖kdiff z‖ ∂volume) * (∫ z, ‖F z‖ ∂volume) := by
      simpa [c, kdiff] using hconvDiff.2

private theorem measureConvolutionL1_local {d : ℕ}
    (k : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    [IsFiniteMeasure m] (hk : Measurable k) (hki : Integrable k) :
    Integrable (fun z => ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) ∧
    (∫ z, |∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m| ∂volume) ≤
      (∫ z, |k z| ∂volume) * (m Set.univ).toReal := by
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun _ => 1
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) :=
    measurableKolmogorovInvMul_local
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g m := measurable_const.aemeasurable
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂m, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤
      ∫⁻ z, ‖k z‖ₑ ∂volume
    exact (fubiniInv (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z' |>.le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂m ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := m) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' ∂m ∂volume) ≤ B * m Set.univ := by
    simpa [K, g, B] using hSchur
  have hcMeas : AEStronglyMeasurable c volume := by
    have hprod : AEStronglyMeasurable
        (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
          k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1))
        (volume.prod m) := (hk.comp hmap).aestronglyMeasurable
    change AEStronglyMeasurable (fun z =>
      ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) volume
    exact hprod.integral_prod_right'
  have hpoint : ∀ z, ‖c z‖ₑ ≤ ∫⁻ z', K z z' ∂m := by
    intro z
    calc
      ‖c z‖ₑ ≤ ∫⁻ z', ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂m :=
        eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ z', K z z' ∂m := by simp [K]
  have hcBound : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ B * m Set.univ := by
    calc
      (∫⁻ z, ‖c z‖ₑ ∂volume) ≤ ∫⁻ z, ∫⁻ z', K z z' ∂m ∂volume :=
        lintegral_mono fun z => hpoint z
      _ ≤ B * m Set.univ := hSchur'
  have hBlt : B < ⊤ := hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral
  have hmlt : m Set.univ < ⊤ := measure_lt_top m Set.univ
  have hProdlt : B * m Set.univ < ⊤ := ENNReal.mul_lt_top hBlt hmlt
  have hcInt : Integrable c volume := by
    refine ⟨hcMeas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    exact lt_of_le_of_lt hcBound hProdlt
  have hboundENN : (∫⁻ z, ‖c z‖ₑ ∂volume) ≤
      (∫⁻ z, ‖k z‖ₑ ∂volume) * m Set.univ := by
    simpa only [B] using hcBound
  have hboundReal := hboundENN
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hcInt,
    ← ofReal_integral_norm_eq_lintegral_eNorm hki,
    ← ENNReal.ofReal_toReal hmlt.ne] at hboundReal
  refine ⟨?_, ?_⟩
  · simpa [c] using hcInt
  · have hnonnegK : 0 ≤ ∫ z, ‖k z‖ ∂volume :=
      integral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    rw [← ENNReal.ofReal_mul hnonnegK] at hboundReal
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hnonnegK (ENNReal.toReal_nonneg))).mp hboundReal
    simpa [Real.norm_eq_abs] using hreal

private theorem measureConvolutionIntegrandIntegrable_local {d : ℕ}
    (k : ℝ × GKEK.Phase d → ℝ) (m : Measure (ℝ × GKEK.Phase d))
    [IsFiniteMeasure m] (hk : Measurable k) (hki : Integrable k) :
    Integrable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1)) (volume.prod m) := by
  let K : (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) → ℝ≥0∞ := fun z z' =>
    ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ
  let g : ℝ × GKEK.Phase d → ℝ≥0∞ := fun _ => 1
  let f : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) → ℝ := fun p =>
    k (GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1)
  have hmap : Measurable (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) =>
      GKEK.kolmogorovMul (GKEK.kolmogorovInv p.2) p.1) :=
    measurableKolmogorovInvMul_local
  have hK : Measurable (Function.uncurry K) := by
    dsimp [K]
    exact (hk.comp hmap).eNorm
  have hg : AEMeasurable g m := measurable_const.aemeasurable
  have hkernel : Measurable (fun z => ‖k z‖ₑ) := hk.eNorm
  let B : ℝ≥0∞ := ∫⁻ z, ‖k z‖ₑ ∂volume
  have hB : ∀ᵐ z' ∂m, ∫⁻ z, K z z' ∂volume ≤ B := by
    filter_upwards with z'
    change (∫⁻ z, ‖k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)‖ₑ ∂volume) ≤
      ∫⁻ z, ‖k z‖ₑ ∂volume
    exact (fubiniInv (d := d) (fun z => ‖k z‖ₑ) hkernel).1 z' |>.le
  have hA : ∀ᵐ z ∂volume, ∫⁻ z', K z z' ∂m ≤ (⊤ : ℝ≥0∞) := by
    filter_upwards with z
    exact le_top
  have hSchur := TauCeti.lintegral_rpow_lintegral_mul_le
    (μ := volume) (ν := m) hK.aemeasurable hg (p := (1 : ℝ)) (by norm_num)
    (A := (⊤ : ℝ≥0∞)) (B := B) hA hB
  have hSchur' : (∫⁻ z, ∫⁻ z', K z z' ∂m ∂volume) ≤ B * m Set.univ := by
    simpa [K, g, B] using hSchur
  have hf : AEStronglyMeasurable f (volume.prod m) := by
    dsimp [f]
    exact (hk.comp hmap).aestronglyMeasurable
  have hFin : (∫⁻ p, ‖f p‖ₑ ∂(volume.prod m)) < ⊤ := by
    calc
      (∫⁻ p, ‖f p‖ₑ ∂(volume.prod m)) =
          ∫⁻ z, ∫⁻ z', K z z' ∂m ∂volume := by
        rw [MeasureTheory.lintegral_prod (μ := volume) (ν := m)
          (fun p : (ℝ × GKEK.Phase d) × (ℝ × GKEK.Phase d) => ‖f p‖ₑ) hf.eNorm]
      _ ≤ B * m Set.univ := hSchur'
      _ < ⊤ := ENNReal.mul_lt_top
        (hasFiniteIntegral_iff_eNorm.mp hki.hasFiniteIntegral) (measure_lt_top m Set.univ)
  exact ⟨hf, (hasFiniteIntegral_iff_eNorm).mpr hFin⟩

private theorem measureConvolutionDifferenceL1_local {d : ℕ}
    (k k' : ℝ × GKEK.Phase d → ℝ)
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hk : Measurable k) (hk' : Measurable k')
    (hki : Integrable k) (hk'i : Integrable k') :
    (∫ z, |(∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) -
        (∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m)| ∂volume) ≤
      (∫ z, |k z - k' z| ∂volume) * (m Set.univ).toReal := by
  let kdiff : ℝ × GKEK.Phase d → ℝ := fun z => k z - k' z
  let c : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', kdiff (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  let c₁ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  let c₂ : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  have hkiDiff : Integrable kdiff := hki.sub hk'i
  have hkDiff : Measurable kdiff := hk.sub hk'
  have hProd₁ := measureConvolutionIntegrandIntegrable_local k m hk hki
  have hProd₂ := measureConvolutionIntegrandIntegrable_local k' m hk' hk'i
  have hSections₁ := hProd₁.prod_right_ae
  have hSections₂ := hProd₂.prod_right_ae
  have hcEq : c₁ =ᵐ[volume] fun z => c z + c₂ z := by
    filter_upwards [hSections₁, hSections₂] with z hz₁ hz₂
    have hsub :
        (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) -
          (∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) = c z := by
      rw [← integral_sub hz₁ hz₂]
    have hEq :
        (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) =
          c z + (∫ z', k' (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) := by
      linarith
    simpa [c₂] using hEq
  have hconvDiff := measureConvolutionL1_local kdiff m hkDiff hkiDiff
  have hc₁ := measureConvolutionL1_local k m hk hki
  have hc₂ := measureConvolutionL1_local k' m hk' hk'i
  have hcNorm : Integrable (fun z => |c₁ z - c₂ z|) := (hc₁.1.sub hc₂.1).norm
  have hdiffNorm : Integrable (fun z => |c z|) := hconvDiff.1.norm
  have hboundCore : (∫ z, |c₁ z - c₂ z| ∂volume) ≤ ∫ z, |c z| ∂volume := by
    apply integral_mono_ae hcNorm hdiffNorm
    filter_upwards [hcEq] with z hz
    have hz' : c₁ z - c₂ z = c z := by linarith [hz]
    rw [hz']
  calc
    (∫ z, |c₁ z - c₂ z| ∂volume) ≤ ∫ z, |c z| ∂volume := hboundCore
    _ ≤ (∫ z, |kdiff z| ∂volume) * (m Set.univ).toReal := by
      simpa [c, kdiff] using hconvDiff.2


/-!
This abstract reduction handles all convolution, translation, and restriction steps of the target.
Its inputs are only the kernel integrability facts and whole-space translation estimates.
-/
private theorem convolutionPositionShiftBound_local {d : ℕ}
    (a : GKEK.Pos d)
    (k : ℝ × GKEK.Phase d → ℝ) (v : ℝ × GKEK.Phase d → GKEK.Pos d)
    (ks : ℝ × GKEK.Phase d → ℝ) (vs : ℝ × GKEK.Phase d → GKEK.Pos d)
    (Dk : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ)
    (Dv : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d)
    (hkM : Measurable k) (hvM : Measurable v)
    (hkI : Integrable k) (hvI : Integrable v)
    (hkShift : (∫ z, |k (positionTranslate_local a z) - k z| ∂volume) ≤
      2 * (∫ z, |ks z| ∂volume) + ‖a‖ * (∫ z, ‖Dk z‖ ∂volume))
    (hvShift : (∫ z, ‖v (positionTranslate_local a z) - v z‖ ∂volume) ≤
      2 * (∫ z, ‖vs z‖ ∂volume) + ‖a‖ * (∫ z, ‖Dv z‖ ∂volume))
    (h : ℝ × GKEK.Phase d → ℝ) (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (m : Measure (ℝ × GKEK.Phase d)) [IsFiniteMeasure m]
    (hh : Integrable h) (hF : Integrable F) :
    let convK : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun u z =>
      ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * u z' ∂volume
    let convV : (ℝ × GKEK.Phase d → GKEK.Pos d) → ℝ × GKEK.Phase d → ℝ := fun U z =>
      ∫ z', inner ℝ (v (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (U z') ∂volume
    let convM : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
    let shifted : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun u z =>
      u (positionTranslate_local a z)
    (∫ z in {z | z.1 ≤ 0}, |shifted (convK h) z - convK h z| ∂volume ≤
      (2 * ∫ z, |ks z| ∂volume + ‖a‖ * ∫ z, ‖Dk z‖ ∂volume) *
        ∫ z, |h z| ∂volume) ∧
    (∫ z in {z | z.1 ≤ 0}, |shifted convM z - convM z| ∂volume ≤
      (2 * ∫ z, |ks z| ∂volume + ‖a‖ * ∫ z, ‖Dk z‖ ∂volume) *
        (m Set.univ).toReal) ∧
    (∫ z in {z | z.1 ≤ 0}, ‖shifted (convV F) z - convV F z‖ ∂volume ≤
      (2 * ∫ z, ‖vs z‖ ∂volume + ‖a‖ * ∫ z, ‖Dv z‖ ∂volume) *
        ∫ z, ‖F z‖ ∂volume) := by
  dsimp only
  let pos := positionTranslate_local a
  let convK : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun u z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * u z' ∂volume
  let convV : (ℝ × GKEK.Phase d → GKEK.Pos d) → ℝ × GKEK.Phase d → ℝ := fun U z =>
    ∫ z', inner ℝ (v (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (U z') ∂volume
  let convM : ℝ × GKEK.Phase d → ℝ := fun z =>
    ∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
  have hkShift' : (∫ z, |(k ∘ pos) z - k z| ∂volume) ≤
      2 * (∫ z, |ks z| ∂volume) + ‖a‖ * (∫ z, ‖Dk z‖ ∂volume) := by
    simpa [pos, Function.comp] using hkShift
  have hvShift' : (∫ z, ‖(v ∘ pos) z - v z‖ ∂volume) ≤
      2 * (∫ z, ‖vs z‖ ∂volume) + ‖a‖ * (∫ z, ‖Dv z‖ ∂volume) := by
    simpa [pos, Function.comp] using hvShift
  have hkm : Measurable (k ∘ pos) :=
    hkM.comp (positionTranslateMeasurePreserving_local a).measurable
  have hvm : Measurable (v ∘ pos) :=
    hvM.comp (positionTranslateMeasurePreserving_local a).measurable
  have hki : Integrable (k ∘ pos) := integrablePositionTranslate_local a k hkI
  have hvi : Integrable (v ∘ pos) := integrablePositionTranslate_local a v hvI
  have hKdiff := scalarConvolutionDifferenceL1_local (k ∘ pos) k h hkm hkM hki hkI hh
  have hVdiff := vectorConvolutionDifferenceL1_local (v ∘ pos) v F hvm hvM hvi hvI hF
  have hMdiff := measureConvolutionDifferenceL1_local (k ∘ pos) k m hkm hkM hki hkI
  have hK := scalarConvolutionL1_local k h hkM hkI hh
  have hV := vectorConvolutionL1_local v F hvM hvI hF
  have hM := measureConvolutionL1_local k m hkM hkI
  have hKint : Integrable (fun z => convK h (pos z) - convK h z) :=
    (integrablePositionTranslate_local a (convK h) hK.1).sub hK.1
  have hVint : Integrable (fun z => convV F (pos z) - convV F z) :=
    (integrablePositionTranslate_local a (convV F) hV.1).sub hV.1
  have hMint : Integrable (fun z => convM (pos z) - convM z) :=
    (integrablePositionTranslate_local a convM hM.1).sub hM.1
  have hKwhole : (∫ z, |convK h (pos z) - convK h z| ∂volume) ≤
      (2 * ∫ z, |ks z| ∂volume + ‖a‖ * ∫ z, ‖Dk z‖ ∂volume) *
        ∫ z, |h z| ∂volume := by
    have hpos : ∀ z, convK h (pos z) =
        ∫ z', (k ∘ pos) (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume :=
      fun z => by simpa [convK, pos] using scalarConvolutionPositionShift_local k h a z
    calc
      (∫ z, |convK h (pos z) - convK h z| ∂volume) =
          (∫ z, |(∫ z', (k ∘ pos)
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume) -
            (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume)| ∂volume) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with z
        rw [hpos z]
      _ ≤ (∫ z, |(k ∘ pos) z - k z| ∂volume) * (∫ z, |h z| ∂volume) := hKdiff
      _ ≤ (2 * ∫ z, |ks z| ∂volume + ‖a‖ * ∫ z, ‖Dk z‖ ∂volume) *
          ∫ z, |h z| ∂volume :=
        mul_le_mul_of_nonneg_right hkShift'
          (integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => abs_nonneg (h z)))
  have hMwhole : (∫ z, |convM (pos z) - convM z| ∂volume) ≤
      (2 * ∫ z, |ks z| ∂volume + ‖a‖ * ∫ z, ‖Dk z‖ ∂volume) * (m Set.univ).toReal := by
    have hpos : ∀ z, convM (pos z) =
        ∫ z', (k ∘ pos) (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m :=
      fun z => by simpa [convM, pos] using measureConvolutionPositionShift_local k m a z
    calc
      (∫ z, |convM (pos z) - convM z| ∂volume) =
          (∫ z, |(∫ z', (k ∘ pos)
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m) -
            (∫ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m)| ∂volume) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with z
        rw [hpos z]
      _ ≤ (∫ z, |(k ∘ pos) z - k z| ∂volume) * (m Set.univ).toReal := hMdiff
      _ ≤ (2 * ∫ z, |ks z| ∂volume + ‖a‖ * ∫ z, ‖Dk z‖ ∂volume) *
          (m Set.univ).toReal :=
        mul_le_mul_of_nonneg_right hkShift' ENNReal.toReal_nonneg
  have hVwhole : (∫ z, ‖convV F (pos z) - convV F z‖ ∂volume) ≤
      (2 * ∫ z, ‖vs z‖ ∂volume + ‖a‖ * ∫ z, ‖Dv z‖ ∂volume) *
        ∫ z, ‖F z‖ ∂volume := by
    have hpos : ∀ z, convV F (pos z) =
        ∫ z', inner ℝ ((v ∘ pos) (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
          (F z') ∂volume :=
      fun z => by simpa [convV, pos] using vectorConvolutionPositionShift_local v F a z
    calc
      (∫ z, ‖convV F (pos z) - convV F z‖ ∂volume) =
          (∫ z, ‖(∫ z', inner ℝ ((v ∘ pos)
              (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume) -
            (∫ z', inner ℝ (v (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z))
              (F z') ∂volume)‖ ∂volume) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with z
        rw [hpos z]
      _ ≤ (∫ z, ‖(v ∘ pos) z - v z‖ ∂volume) * (∫ z, ‖F z‖ ∂volume) := hVdiff
      _ ≤ (2 * ∫ z, ‖vs z‖ ∂volume + ‖a‖ * ∫ z, ‖Dv z‖ ∂volume) *
          ∫ z, ‖F z‖ ∂volume :=
        mul_le_mul_of_nonneg_right hvShift'
          (integral_nonneg_of_ae (Filter.Eventually.of_forall fun z => norm_nonneg (F z)))
  refine ⟨?_, ?_, ?_⟩
  · calc
      (∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0}, |convK h (pos z) - convK h z| ∂volume) ≤
          ∫ z, |convK h (pos z) - convK h z| ∂volume := by
        apply setIntegral_le_integral hKint.norm
        exact Filter.Eventually.of_forall fun _ => abs_nonneg _
      _ ≤ _ := hKwhole
  · calc
      (∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0}, |convM (pos z) - convM z| ∂volume) ≤
          ∫ z, |convM (pos z) - convM z| ∂volume := by
        apply setIntegral_le_integral hMint.norm
        exact Filter.Eventually.of_forall fun _ => abs_nonneg _
      _ ≤ _ := hMwhole
  · calc
      (∫ z in {z : ℝ × GKEK.Phase d | z.1 ≤ 0}, ‖convV F (pos z) - convV F z‖ ∂volume) ≤
          ∫ z, ‖convV F (pos z) - convV F z‖ ∂volume := by
        apply setIntegral_le_integral hVint.norm
        exact Filter.Eventually.of_forall fun _ => norm_nonneg _
      _ ≤ _ := hVwhole

/-- The shift bound step in the proof of the whole-space translation estimate. The truncated
Gaussian kernels are split into short and long time parts; their central position shifts are
controlled by the kernel regularity and integrated derivative helpers. -/
theorem translationShiftBound {d : ℕ}
    (τ₀ ε : ℝ) (_hτ₀ : 1 ≤ τ₀) (hε : 0 < ε) (_hε1 : ε ≤ 1)
    (a : GKEK.Pos d) (_ha : ‖a‖ ≤ 1)
    (χ : ℝ → ℝ) (hχsmooth : ContDiff ℝ ∞ χ)
    (hχone : ∀ t, t ≤ 1 → χ t = 1)
    (_hχzero : ∀ t, 2 ≤ t → χ t = 0)
    (hχrange : ∀ t, 0 ≤ χ t ∧ χ t ≤ 1)
    (h : ℝ × GKEK.Phase d → ℝ) (F : ℝ × GKEK.Phase d → GKEK.Pos d)
    (m : Measure (ℝ × GKEK.Phase d)) (hh : Integrable h) (hF : Integrable F)
    [IsFiniteMeasure m] :
    let G : ℝ × GKEK.Phase d → ℝ := fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      z.1 • GKEK.gradQ G z + GKEK.gradP G z
    let Gτ : ℝ × GKEK.Phase d → ℝ := fun z =>
      if 0 < z.1 ∧ z.1 ≤ τ₀ then G z else 0
    let k₁τ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      if 0 < z.1 ∧ z.1 ≤ τ₀ then k₁ z else 0
    let Gshort : ℝ × GKEK.Phase d → ℝ := fun z => χ (z.1 / ε) * Gτ z
    let Glong : ℝ × GKEK.Phase d → ℝ := fun z => (1 - χ (z.1 / ε)) * Gτ z
    let k₁short : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => χ (z.1 / ε) • k₁τ z
    let k₁long : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => (1 - χ (z.1 / ε)) • k₁τ z
    let dXG : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
      fderiv ℝ (fun x : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
    let dXk₁ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
      fderiv ℝ (fun x : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
    let convG : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun h z =>
      ∫ z', Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) * h z' ∂volume
    let convK₁ : (ℝ × GKEK.Phase d → GKEK.Pos d) → ℝ × GKEK.Phase d → ℝ := fun F z =>
      ∫ z', inner ℝ (k₁τ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z)) (F z') ∂volume
    let convM : ℝ × GKEK.Phase d → ℝ := fun z =>
      ∫ z', Gτ (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂m
    let shifted : (ℝ × GKEK.Phase d → ℝ) → ℝ × GKEK.Phase d → ℝ := fun u z =>
      u (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p)
    (∫ z in {z | z.1 ≤ 0}, |shifted (convG h) z - convG h z| ∂volume ≤
      (2 * ∫ z, |Gshort z| ∂volume + ‖a‖ * ∫ z, ‖dXG z‖ ∂volume) *
        ∫ z, |h z| ∂volume) ∧
    (∫ z in {z | z.1 ≤ 0}, |shifted convM z - convM z| ∂volume ≤
      (2 * ∫ z, |Gshort z| ∂volume + ‖a‖ * ∫ z, ‖dXG z‖ ∂volume) *
        (m Set.univ).toReal) ∧
    (∫ z in {z | z.1 ≤ 0}, |shifted (convK₁ F) z - convK₁ F z| ∂volume ≤
      (2 * ∫ z, ‖k₁short z‖ ∂volume + ‖a‖ * ∫ z, ‖dXk₁ z‖ ∂volume) *
        ∫ z, ‖F z‖ ∂volume) := by
  let G : ℝ × GKEK.Phase d → ℝ := fun z => GKEK.Internal.Regularity.retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let Gτ : ℝ × GKEK.Phase d → ℝ := fun z =>
    if 0 < z.1 ∧ z.1 ≤ τ₀ then G z else 0
  let k₁τ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    if 0 < z.1 ∧ z.1 ≤ τ₀ then k₁ z else 0
  let Gshort : ℝ × GKEK.Phase d → ℝ := fun z => χ (z.1 / ε) * Gτ z
  let Glong : ℝ × GKEK.Phase d → ℝ := fun z => (1 - χ (z.1 / ε)) * Gτ z
  let k₁short : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => χ (z.1 / ε) • k₁τ z
  let k₁long : ℝ × GKEK.Phase d → GKEK.Pos d := fun z => (1 - χ (z.1 / ε)) • k₁τ z
  let dXG : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] ℝ := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => Glong (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  let dXk₁ : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] GKEK.Pos d := fun z =>
    fderiv ℝ (fun x : GKEK.Pos d => k₁long (z.1, GKEK.Phase.mk x z.2.p)) z.2.q
  have hχ : Measurable χ := hχsmooth.continuous.measurable
  have htruncatedRaw := truncatedRetardedKernels_measurable_integrable (d := d) τ₀
  have htruncated :
      (Measurable Gτ ∧ Integrable Gτ volume) ∧
        (Measurable k₁τ ∧ Integrable k₁τ volume) := by
    simpa [G, k₁, Gτ, k₁τ] using htruncatedRaw
  rcases htruncated with ⟨⟨hGmeas, hGint⟩, ⟨hk₁meas, hk₁int⟩⟩
  have hGregular : ContDiffOn ℝ 1 G {z | 0 < z.1} := by
    simpa [G] using (retardedKernel_contDiffOn_posTime (d := d)).of_le (by norm_num)
  have hk₁regular : ContDiffOn ℝ 1 k₁ {z | 0 < z.1} := by
    simpa [G, k₁] using derivativeKernel_contDiffOn_posTime (d := d)
  have hlongRaw := retardedKernels_long_positionFDeriv_integrable
    (d := d) τ₀ ε hε χ hχ hχone hχrange
  have hlong :
      (Measurable dXG ∧ Integrable dXG volume) ∧
        (Measurable dXk₁ ∧ Integrable dXk₁ volume) := by
    simpa [G, k₁, Gτ, k₁τ, Glong, k₁long, dXG, dXk₁] using hlongRaw
  rcases hlong with ⟨⟨hdXGmeas, hdXGint⟩, ⟨hdXk₁meas, hdXk₁int⟩⟩
  have hdXGnormMeas : Measurable (fun z => ‖dXG z‖) := hdXGmeas.norm
  have hdXGnormInt : Integrable (fun z => ‖dXG z‖) volume := hdXGint.norm
  have hdXk₁normMeas : Measurable (fun z => ‖dXk₁ z‖) := hdXk₁meas.norm
  have hdXk₁normInt : Integrable (fun z => ‖dXk₁ z‖) volume := hdXk₁int.norm
  have hGshiftRaw := integral_norm_truncatedKernel_positionShift_le
    (d := d) (E := ℝ) τ₀ ε hε a χ hχ hχrange G hGregular
  have hGshift := hGshiftRaw hGint hdXGnormMeas hdXGnormInt
  have hGshift' :
      (∫ z, |Gτ (positionTranslate_local a z) - Gτ z| ∂volume) ≤
        2 * (∫ z, |Gshort z| ∂volume) + ‖a‖ * (∫ z, ‖dXG z‖ ∂volume) := by
    simpa [positionTranslate_local, Real.norm_eq_abs, G, Gτ, Gshort, Glong, dXG] using hGshift
  have hk₁shiftRaw := integral_norm_truncatedKernel_positionShift_le
    (d := d) (E := GKEK.Pos d) τ₀ ε hε a χ hχ hχrange k₁ hk₁regular
  have hk₁shift := hk₁shiftRaw hk₁int hdXk₁normMeas hdXk₁normInt
  have hk₁shift' :
      (∫ z, ‖k₁τ (positionTranslate_local a z) - k₁τ z‖ ∂volume) ≤
        2 * (∫ z, ‖k₁short z‖ ∂volume) + ‖a‖ * (∫ z, ‖dXk₁ z‖ ∂volume) := by
    simpa [positionTranslate_local, G, k₁, Gτ, k₁τ, k₁short, k₁long, dXk₁] using hk₁shift
  simpa [G, k₁, Gτ, k₁τ, Gshort, k₁short, dXG, dXk₁,
    Glong, k₁long, positionTranslate_local] using
    (convolutionPositionShiftBound_local a Gτ k₁τ Gshort k₁short dXG dXk₁
      hGmeas hk₁meas hGint hk₁int hGshift' hk₁shift' h F m hh hF)

end GKEK.Internal.Regularity
