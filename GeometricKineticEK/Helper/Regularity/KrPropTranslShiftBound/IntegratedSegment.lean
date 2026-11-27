/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-! # Integrated position-shift estimate -/

@[expose] public section

open MeasureTheory
open intervalIntegral

set_option linter.style.haveILetI false

namespace GKEK.Internal.Regularity

private lemma integratedSegment_positionShiftByDerivative {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : GKEK.Pos d → E) (hf : ContDiff ℝ 1 f)
    (x a : GKEK.Pos d) :
    ‖f (x + a) - f x‖ ≤
      ‖a‖ * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (x + s • a)‖ := by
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
  have hEq : (∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • a) a) = f (x + a) - f x := by
    simpa [path] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hpath s) (hcont.intervalIntegrable (0 : ℝ) 1)
  calc
    ‖f (x + a) - f x‖ = ‖∫ s in (0 : ℝ)..1, fderiv ℝ f (x + s • a) a‖ := by rw [hEq]
    _ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (x + s • a) a‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by norm_num)
    _ ≤ ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (x + s • a)‖ * ‖a‖ := by
      apply intervalIntegral.integral_mono_on
        (μ := volume) (a := (0 : ℝ)) (b := 1) (hab := by norm_num)
        (hf := hcont.norm.intervalIntegrable (0 : ℝ) 1)
        (hg := (hcontOp.norm.mul continuous_const).intervalIntegrable (0 : ℝ) 1)
      intro s hs
      exact ContinuousLinearMap.le_opNorm (fderiv ℝ f (x + s • a)) a
    _ = ‖a‖ * ∫ s in (0 : ℝ)..1, ‖fderiv ℝ f (x + s • a)‖ := by
      rw [intervalIntegral.integral_mul_const]
      ring

private theorem integratedSegment_continuousPhaseMk {d : ℕ} :
    Continuous (fun x : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk x.1 x.2) := by
  change Continuous (fun x => WithLp.toLp 2 x)
  exact WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)

private theorem integratedSegment_phaseMkQp {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).injective
  rfl

private def integratedSegmentPositionShift {d : ℕ} (a : GKEK.Pos d)
    (s : ℝ) (z : ℝ × GKEK.Phase d) : ℝ × GKEK.Phase d :=
  z + (0, GKEK.Phase.mk (s • a) 0)

private theorem integratedSegmentPositionShift_apply {d : ℕ} (a : GKEK.Pos d)
    (s : ℝ) (z : ℝ × GKEK.Phase d) :
    integratedSegmentPositionShift a s z =
      (z.1, GKEK.Phase.mk (z.2.q + s • a) z.2.p) := by
  rcases z with ⟨t, x⟩
  apply Prod.ext
  · simp [integratedSegmentPositionShift]
  · apply WithLp.ofLp_injective
    change x.ofLp + (s • a, 0) = (WithLp.fst x + s • a, WithLp.snd x)
    have hx : x.ofLp = (WithLp.fst x, WithLp.snd x) := by
      apply Prod.ext <;> rfl
    rw [hx]
    simp

/-- The integrated position translation estimate used in the proof of the shift bound step in the
proof of the whole-space translation estimate. -/
theorem integral_norm_positionShift_le_integral_fderiv {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a : GKEK.Pos d) (L : ℝ × GKEK.Phase d → E) (hL : Integrable L volume)
    (hslice : ∀ (t : ℝ) (p : GKEK.Pos d),
      ContDiff ℝ 1 (fun q : GKEK.Pos d => L (t, GKEK.Phase.mk q p))) :
    let D : ℝ × GKEK.Phase d → GKEK.Pos d →L[ℝ] E := fun z =>
      fderiv ℝ (fun q : GKEK.Pos d => L (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
    Measurable (fun z => ‖D z‖) → Integrable (fun z => ‖D z‖) volume →
      (∫ z, ‖L (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - L z‖ ∂volume) ≤
        ‖a‖ * (∫ z, ‖D z‖ ∂volume) := by
  intro D hDmeas hDint
  let shift : ℝ → (ℝ × GKEK.Phase d) → (ℝ × GKEK.Phase d) :=
    integratedSegmentPositionShift a
  let segmentMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have instIntegratedSegmentAddHaar :
      Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod.instIsAddHaarMeasure _ _
  letI instIntegratedSegmentAddHaarLocal := instIntegratedSegmentAddHaar
  letI instIntegratedSegmentFiniteInterval : IsFiniteMeasure segmentMeasure := by
    refine ⟨?_⟩
    change (volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    rw [Real.volume_Ioc]
    norm_num
  have hsegmentMass : segmentMeasure.real Set.univ = 1 := by
    simp [segmentMeasure]
  have hvector : Continuous (fun s : ℝ =>
      ((0, GKEK.Phase.mk (s • a) 0) : ℝ × GKEK.Phase d)) := by
    have hpair : Continuous (fun s : ℝ => (s • a, (0 : GKEK.Pos d))) := by
      fun_prop
    have hphase : Continuous (fun s : ℝ => GKEK.Phase.mk (s • a) 0) := by
      change Continuous (WithLp.toLp 2 ∘ fun s : ℝ => (s • a, (0 : GKEK.Pos d)))
      exact integratedSegment_continuousPhaseMk.comp hpair
    exact continuous_const.prodMk hphase
  have hshift : Continuous (fun p : ℝ × (ℝ × GKEK.Phase d) => shift p.1 p.2) := by
    dsimp [shift, integratedSegmentPositionShift]
    exact continuous_add.comp (continuous_snd.prodMk (hvector.comp continuous_fst))
  let segmentNorm : ℝ × (ℝ × GKEK.Phase d) → ℝ := fun p =>
    ‖D (shift p.1 p.2)‖
  have hsegmentNormMeas : Measurable segmentNorm := by
    exact hDmeas.comp hshift.measurable
  have hshiftIntegrable : ∀ s : ℝ, Integrable (fun z => ‖D (shift s z)‖) volume := by
    intro s
    have hpres : MeasurePreserving (fun z : ℝ × GKEK.Phase d =>
        z + (0, GKEK.Phase.mk (s • a) 0)) volume volume :=
      measurePreserving_add_right volume (0, GKEK.Phase.mk (s • a) 0)
    convert hpres.integrable_comp_of_integrable hDint using 1
    funext z
    simp [shift, integratedSegmentPositionShift]
  have hshiftIntegral (s : ℝ) :
      (∫ z, ‖D (shift s z)‖ ∂volume) = ∫ z, ‖D z‖ ∂volume := by
    have hpres : MeasurePreserving (fun z : ℝ × GKEK.Phase d =>
        z + (0, GKEK.Phase.mk (s • a) 0)) volume volume :=
      measurePreserving_add_right volume (0, GKEK.Phase.mk (s • a) 0)
    change (∫ z, (fun z => ‖D z‖) (z + (0, GKEK.Phase.mk (s • a) 0)) ∂volume) = _
    exact integral_add_right_eq_self (μ := volume) (fun z => ‖D z‖)
      (0, GKEK.Phase.mk (s • a) 0)
  have hsegmentProduct : Integrable segmentNorm (segmentMeasure.prod volume) := by
    apply (integrable_prod_iff hsegmentNormMeas.aestronglyMeasurable).2
    constructor
    · filter_upwards with s
      exact hshiftIntegrable s
    · have houter :
        (fun s : ℝ => ∫ z, ‖segmentNorm (s, z)‖ ∂volume) =
          fun _ => ∫ z, ‖D z‖ ∂volume := by
        funext s
        calc
          (∫ z, ‖segmentNorm (s, z)‖ ∂volume) =
              ∫ z, ‖D (shift s z)‖ ∂volume := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards with z
            simp [segmentNorm]
          _ = ∫ z, ‖D z‖ ∂volume := hshiftIntegral s
      rw [houter]
      exact integrable_const _
  have hsegmentInnerIntegrable :
      Integrable (fun z => ∫ s, segmentNorm (s, z) ∂segmentMeasure) volume := by
    have h := hsegmentProduct.swap.integral_norm_prod_left
    convert h using 1
    funext z
    apply MeasureTheory.integral_congr_ae
    filter_upwards with s
    simp [segmentNorm]
  have hsegmentFubini :
      (∫ z, ∫ s, segmentNorm (s, z) ∂segmentMeasure ∂volume) =
        ∫ s, ∫ z, segmentNorm (s, z) ∂volume ∂segmentMeasure := by
    calc
      (∫ z, ∫ s, segmentNorm (s, z) ∂segmentMeasure ∂volume) =
          ∫ p, segmentNorm p ∂(segmentMeasure.prod volume) :=
        (integral_prod_symm segmentNorm hsegmentProduct).symm
      _ = ∫ s, ∫ z, segmentNorm (s, z) ∂volume ∂segmentMeasure :=
        integral_prod segmentNorm hsegmentProduct
  have hpointwise (z : ℝ × GKEK.Phase d) :
      ‖L (shift 1 z) - L z‖ ≤ ‖a‖ * ∫ s, segmentNorm (s, z) ∂segmentMeasure := by
    have h := integratedSegment_positionShiftByDerivative
      (f := fun q : GKEK.Pos d => L (z.1, GKEK.Phase.mk q z.2.p))
      (hslice z.1 z.2.p) z.2.q a
    have hinterval :
        ‖L (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) -
            L (z.1, GKEK.Phase.mk z.2.q z.2.p)‖ ≤
          ‖a‖ * ∫ s in Set.Ioc (0 : ℝ) 1,
            ‖fderiv ℝ (fun q : GKEK.Pos d =>
              L (z.1, GKEK.Phase.mk q z.2.p)) (z.2.q + s • a)‖ ∂volume := by
      have h' := h
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h'
      simpa [integratedSegment_phaseMkQp] using h'
    have hsegmentEq :
        (∫ s in Set.Ioc (0 : ℝ) 1,
          ‖fderiv ℝ (fun q : GKEK.Pos d =>
            L (z.1, GKEK.Phase.mk q z.2.p)) (z.2.q + s • a)‖ ∂volume) =
        ∫ s, segmentNorm (s, z) ∂segmentMeasure := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards with s
      simp [segmentNorm, D, shift,
        integratedSegmentPositionShift_apply, GKEK.Phase.q,
        GKEK.Phase.p, GKEK.Phase.mk]
    calc
      ‖L (shift 1 z) - L z‖ =
          ‖L (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) -
            L (z.1, GKEK.Phase.mk z.2.q z.2.p)‖ := by
          simp [shift, integratedSegmentPositionShift_apply,
            integratedSegment_phaseMkQp]
      _ ≤ ‖a‖ * ∫ s in Set.Ioc (0 : ℝ) 1,
            ‖fderiv ℝ (fun q : GKEK.Pos d =>
              L (z.1, GKEK.Phase.mk q z.2.p)) (z.2.q + s • a)‖ ∂volume := hinterval
      _ = ‖a‖ * ∫ s, segmentNorm (s, z) ∂segmentMeasure := by rw [hsegmentEq]
  have hLshift : Integrable (fun z => L (shift 1 z)) volume := by
    have hpres : MeasurePreserving (fun z : ℝ × GKEK.Phase d =>
        z + (0, GKEK.Phase.mk (1 • a) 0)) volume volume :=
      measurePreserving_add_right volume (0, GKEK.Phase.mk (1 • a) 0)
    convert hpres.integrable_comp_of_integrable hL using 1
    funext z
    simp [shift, integratedSegmentPositionShift, one_smul]
  have hleftEq :
      (∫ z, ‖L (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - L z‖ ∂volume) =
        ∫ z, ‖L (shift 1 z) - L z‖ ∂volume := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards with z
    simp [shift, integratedSegmentPositionShift_apply, one_smul]
  have hdiff : Integrable (fun z => L (shift 1 z) - L z) volume := hLshift.sub hL
  calc
    (∫ z, ‖L (z.1, GKEK.Phase.mk (z.2.q + a) z.2.p) - L z‖ ∂volume) =
        ∫ z, ‖L (shift 1 z) - L z‖ ∂volume := hleftEq
    _ ≤
        ∫ z, ‖a‖ * (∫ s, segmentNorm (s, z) ∂segmentMeasure) ∂volume := by
      apply integral_mono_ae hdiff.norm (hsegmentInnerIntegrable.const_mul ‖a‖)
      filter_upwards with z
      simpa [integratedSegmentPositionShift_apply, one_smul] using hpointwise z
    _ = ‖a‖ * ∫ z, ∫ s, segmentNorm (s, z) ∂segmentMeasure ∂volume := by
      rw [MeasureTheory.integral_const_mul]
    _ = ‖a‖ * ∫ s, ∫ z, segmentNorm (s, z) ∂volume ∂segmentMeasure := by
      rw [hsegmentFubini]
    _ = ‖a‖ * ∫ s, (∫ z, ‖D z‖ ∂volume) ∂segmentMeasure := by
      congr 1
      apply MeasureTheory.integral_congr_ae
      filter_upwards with s
      simpa [segmentNorm] using hshiftIntegral s
    _ = ‖a‖ * (∫ z, ‖D z‖ ∂volume) := by
      congr 1
      rw [MeasureTheory.integral_const]
      simp [hsegmentMass]

end GKEK.Internal.Regularity

end
