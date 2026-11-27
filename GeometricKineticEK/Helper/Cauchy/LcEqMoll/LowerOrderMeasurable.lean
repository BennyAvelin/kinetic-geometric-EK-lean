/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.MeasureTheory.Measure.Haar.Prod

/-!
# Measurability of the lower-order mollified terms
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cauchy

private theorem lionsMollifiedLowerOrder_phaseVolumeIsAddHaar {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (Phase d)) := by
  have hmp : MeasurePreserving (WithLp.toLp 2) (volume.prod volume)
      (volume : Measure (WithLp 2 (Pos d × Pos d))) := by
    change MeasurePreserving (WithLp.toLp 2)
      (volume : Measure (Pos d × Pos d)) volume
    simpa only [← Measure.volume_eq_prod] using
      (WithLp.volume_preserving_toLp (Pos d) (Pos d))
  rw [← hmp.map_eq]
  exact ContinuousLinearEquiv.isAddHaarMeasure_map
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    (volume.prod volume)

private theorem lionsMollifiedLowerOrder_continuousGradient {d : ℕ}
    (f : Phase d → ℝ) (hf : ContDiff ℝ ∞ f) : Continuous (gradient f) := by
  change Continuous ((InnerProductSpace.toDual ℝ (Phase d)).symm ∘ fderiv ℝ f)
  exact (InnerProductSpace.toDual ℝ (Phase d)).symm.continuous.comp
    (hf.continuous_fderiv (by simp))

private theorem lionsMollifiedLowerOrder_commutatorKernelContinuous {d : ℕ}
    (γ : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    Continuous (commutatorKernel .forward γ φ δ) := by
  let ρ : Phase d → ℝ := phaseMollifier φ δ
  have hρ : ContDiff ℝ ∞ ρ :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1
  have hgrad : Continuous (gradient ρ) :=
    lionsMollifiedLowerOrder_continuousGradient ρ hρ
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (WithLp.snd (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d))
    exact WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hmk : Continuous (fun z : Pos d × Pos d => Phase.mk z.1 z.2) := by
    change Continuous ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm.continuous
  have hdrift : Continuous (linearDrift (d := d) .forward γ) := by
    change Continuous (fun x : Phase d => Phase.mk x.p ((-γ) • x.p))
    exact hmk.comp (hp.prodMk (hp.const_smul (-γ)))
  unfold commutatorKernel linearDriftDerivative
  change Continuous (fun x : Phase d =>
    inner ℝ (linearDrift .forward γ x) (gradient ρ x) -
      γ * (d : ℝ) * ρ x)
  fun_prop

set_option linter.style.haveILetI false in
/-- A step in the proof of the mollified equation through the initial time, sourced: the lower-order
terms created by spatial mollification are a.e. strongly measurable on every time strip. -/
theorem lionsMollifiedLowerOrder_aestronglyMeasurable {d : ℕ} (U : Pos d → ℝ)
    (γ : ℝ) (hγ : 0 < γ) (hLip : LocallyLipschitz U) (I : Set ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (w r : ℝ × Phase d → ℝ)
    (hw : LocallyIntegrableOn w (I ×ˢ Set.univ) (volume.prod volume))
    (hr : LocallyIntegrableOn r (I ×ˢ Set.univ) (volume.prod volume)) :
    let μ := (volume.restrict I).prod (volume : Measure (Phase d))
    AEStronglyMeasurable (fun z => spacetimePhaseMollify φ δ r z.1 z.2) μ ∧
      AEStronglyMeasurable (fun z => commutator w .forward γ φ δ z.1 z.2) μ ∧
      AEStronglyMeasurable (fun z => forceCommutator U φ δ w z.1 z.2) μ := by
  have _hγ_guard := hγ
  have _hLip_guard := hLip
  classical
  letI instCauchyLcEqMollLowerOrderPhaseHaar :
      Measure.IsAddHaarMeasure (volume : Measure (Phase d)) :=
    lionsMollifiedLowerOrder_phaseVolumeIsAddHaar
  letI instCauchyLcEqMollLowerOrderPhaseNegInvariant :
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
  let μt : Measure ℝ := volume.restrict I
  let μ : Measure (ℝ × Phase d) := μt.prod (volume : Measure (Phase d))
  let D : Set (ℝ × Phase d) := I ×ˢ (Set.univ : Set (Phase d))
  have hmeasure : μt.prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    dsimp [μt, D]
    rw [Measure.restrict_prod_eq_prod_univ, ← Measure.volume_eq_prod ℝ (Phase d)]
  have hwAEM : AEStronglyMeasurable w μ := by
    change AEStronglyMeasurable w (μt.prod (volume : Measure (Phase d)))
    rw [hmeasure]
    exact hw.aestronglyMeasurable
  have hrAEM : AEStronglyMeasurable r μ := by
    change AEStronglyMeasurable r (μt.prod (volume : Measure (Phase d)))
    rw [hmeasure]
    exact hr.aestronglyMeasurable
  let μ₃ : Measure ((ℝ × Phase d) × Phase d) :=
    (μt.prod (volume : Measure (Phase d))).prod (volume : Measure (Phase d))
  have hfst : QuasiMeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => z.1) μ₃ μ := by
    exact Measure.quasiMeasurePreserving_fst
  have hinputX : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => w z.1) μ₃ := by
    exact hwAEM.comp_quasiMeasurePreserving hfst
  have hinputRX : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => r z.1) μ₃ := by
    exact hrAEM.comp_quasiMeasurePreserving hfst
  have hAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((ℝ × Phase d) × Phase d) ≃ᵐ
        ℝ × (Phase d × Phase d)) μ₃
      (μt.prod ((volume : Measure (Phase d)).prod volume)) :=
    measurePreserving_prodAssoc μt (volume : Measure (Phase d))
      (volume : Measure (Phase d))
  have hSwap : MeasurePreserving
      (fun z : ℝ × (Phase d × Phase d) => (z.1, (z.2.2, z.2.1)))
      (μt.prod ((volume : Measure (Phase d)).prod volume))
      (μt.prod ((volume : Measure (Phase d)).prod volume)) := by
    exact (MeasurePreserving.id μt).prod
      (Measure.measurePreserving_swap (μ := (volume : Measure (Phase d))) (ν := volume))
  have hAssocSymm : MeasurePreserving
      (MeasurableEquiv.prodAssoc.symm : ℝ × (Phase d × Phase d) ≃ᵐ
        (ℝ × Phase d) × Phase d)
      (μt.prod ((volume : Measure (Phase d)).prod volume)) μ₃ :=
    (measurePreserving_prodAssoc μt (volume : Measure (Phase d))
      (volume : Measure (Phase d))).symm
  have hPermute : MeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => ((z.1.1, z.2), z.1.2)) μ₃ μ₃ := by
    have hcomp := hAssocSymm.comp (hSwap.comp hAssoc)
    convert hcomp using 1
    ext ⟨⟨t, x⟩, y⟩
    all_goals simp [Function.comp_apply, MeasurableEquiv.prodAssoc]
  have hsnd : QuasiMeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.2)) μ₃ μ := by
    have h := Measure.quasiMeasurePreserving_fst.comp hPermute.quasiMeasurePreserving
    convert h using 1
    ext ⟨⟨t, x⟩, y⟩
    all_goals simp [Function.comp_apply]
  have hinputY : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => w (z.1.1, z.2)) μ₃ := by
    exact hwAEM.comp_quasiMeasurePreserving hsnd
  have hinputRY : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => r (z.1.1, z.2)) μ₃ := by
    exact hrAEM.comp_quasiMeasurePreserving hsnd
  have hDiff : QuasiMeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => (z.1.1, z.1.2 - z.2)) μ₃ μ := by
    have hsub : QuasiMeasurePreserving
        (fun xy : Phase d × Phase d => xy.1 - xy.2)
        ((volume : Measure (Phase d)).prod volume) (volume : Measure (Phase d)) :=
      quasiMeasurePreserving_sub_of_right_invariant
        (μ := (volume : Measure (Phase d))) (ν := volume)
    have hmap : QuasiMeasurePreserving
        (Prod.map (id : ℝ → ℝ)
          (fun xy : Phase d × Phase d => xy.1 - xy.2))
        (μt.prod ((volume : Measure (Phase d)).prod volume)) μ :=
      (QuasiMeasurePreserving.id μt).prodMap hsub
    have h := hmap.comp hAssoc.quasiMeasurePreserving
    change QuasiMeasurePreserving
      ((Prod.map (id : ℝ → ℝ)
        (fun xy : Phase d × Phase d => xy.1 - xy.2)) ∘ MeasurableEquiv.prodAssoc)
      μ₃ μ
    exact h
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hkcont : Continuous k :=
    (phaseMollifier_isPhaseTest_and_support φ hφ δ).1.1.continuous
  have hkPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2) μ₃ := by
    exact (hkcont.measurable.comp measurable_snd).aestronglyMeasurable
  have hrPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => r (z.1.1, z.1.2-z.2)) μ₃ := by
    exact hrAEM.comp_quasiMeasurePreserving hDiff
  have hrIntegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2 * r (z.1.1, z.1.2-z.2)) μ₃ :=
    hkPull.mul hrPull
  have hrMollified : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        ∫ y, k y * r (z.1,z.2-y) ∂(volume : Measure (Phase d))) μ :=
    hrIntegrand.integral_prod_right'
  have hrConv (z : ℝ × Phase d) :
      spacetimePhaseMollify φ δ r z.1 z.2 =
        ∫ y, k y * r (z.1,z.2-y) ∂(volume : Measure (Phase d)) := by
    have hchange := integral_sub_left_eq_self
      (fun y : Phase d => k y * r (z.1,z.2-y))
      (volume : Measure (Phase d)) z.2
    calc
      spacetimePhaseMollify φ δ r z.1 z.2 =
          ∫ y, k (z.2-y) * r (z.1,y) ∂(volume : Measure (Phase d)) := by
        rw [spacetimePhaseMollify, phaseMollify]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp [k, mul_comm]
      _ = _ := by
        simpa [sub_sub_cancel] using hchange
  have hrMollifiedAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ r z.1 z.2) μ :=
    hrMollified.congr (Filter.Eventually.of_forall fun z => (hrConv z).symm)
  have hwPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => w (z.1.1, z.1.2-z.2)) μ₃ :=
    hwAEM.comp_quasiMeasurePreserving hDiff
  have hwIntegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2 * w (z.1.1, z.1.2-z.2)) μ₃ :=
    hkPull.mul hwPull
  have hwMollified : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        ∫ y, k y * w (z.1,z.2-y) ∂(volume : Measure (Phase d))) μ :=
    hwIntegrand.integral_prod_right'
  have hwConv (z : ℝ × Phase d) :
      spacetimePhaseMollify φ δ w z.1 z.2 =
        ∫ y, k y * w (z.1,z.2-y) ∂(volume : Measure (Phase d)) := by
    have hchange := integral_sub_left_eq_self
      (fun y : Phase d => k y * w (z.1,z.2-y))
      (volume : Measure (Phase d)) z.2
    calc
      spacetimePhaseMollify φ δ w z.1 z.2 =
          ∫ y, k (z.2-y) * w (z.1,y) ∂(volume : Measure (Phase d)) := by
        rw [spacetimePhaseMollify, phaseMollify]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by simp [k, mul_comm]
      _ = _ := by simpa [sub_sub_cancel] using hchange
  have hwMollifiedAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => spacetimePhaseMollify φ δ w z.1 z.2) μ :=
    hwMollified.congr (Filter.Eventually.of_forall fun z => (hwConv z).symm)
  have hkernelCont : Continuous (commutatorKernel .forward γ φ δ) :=
    lionsMollifiedLowerOrder_commutatorKernelContinuous γ φ hφ δ
  have hkernelPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d =>
        commutatorKernel .forward γ φ δ (z.1.2-z.2)) μ₃ := by
    exact (hkernelCont.measurable.comp (by fun_prop)).aestronglyMeasurable
  have hcommIntegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d =>
        (w (z.1.1,z.2) - w z.1) *
          commutatorKernel .forward γ φ δ (z.1.2-z.2)) μ₃ :=
    (hinputY.sub hinputX).mul hkernelPull
  have hcommMollified : AEStronglyMeasurable
      (fun z : ℝ × Phase d => commutator w .forward γ φ δ z.1 z.2) μ := by
    have h := hcommIntegrand.integral_prod_right'
    exact h.congr (Filter.Eventually.of_forall fun z => rfl)
  have hq : Measurable (fun z : ℝ × Phase d => z.2.q) := by
    change Measurable (fun z : ℝ × WithLp 2 (Pos d × Pos d) => (WithLp.ofLp z.2).1)
    fun_prop
  have hgradMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) := by
    have hgrad : Measurable (fun q : Pos d => gradient U q) := by
      change Measurable
        (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q))
      exact ((InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable).comp
        (measurable_fderiv ℝ U)
    exact hgrad.comp hq
  let g : ℝ × Phase d → Pos d := fun z => w z • gradient U z.2.q
  have hgAEM : AEStronglyMeasurable g μ := by
    change AEStronglyMeasurable (fun z => w z • gradient U z.2.q) μ
    exact hwAEM.smul hgradMeas.aestronglyMeasurable
  have hgPull : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => g (z.1.1,z.1.2-z.2)) μ₃ :=
    hgAEM.comp_quasiMeasurePreserving hDiff
  have hforceIntegrand : AEStronglyMeasurable
      (fun z : (ℝ × Phase d) × Phase d => k z.2 • g (z.1.1,z.1.2-z.2)) μ₃ :=
    hkPull.smul hgPull
  have hmollG : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        ∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d))) μ :=
    hforceIntegrand.integral_prod_right'
  have hwAEMμ₃ : AEStronglyMeasurable w μ := hwAEM
  have hgradAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => gradient U z.2.q) μ :=
    hgradMeas.aestronglyMeasurable
  have hgAEM' : AEStronglyMeasurable g μ := hgAEM
  have hdecomp (z : ℝ × Phase d) :
      forceCommutator U φ δ w z.1 z.2 =
        (spacetimePhaseMollify φ δ w z.1 z.2 - w z) • gradient U z.2.q + g z -
          (∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d))) := by
    have hconv : spacetimePhaseMollify φ δ w z.1 z.2 =
        ∫ y, k y * w (z.1,z.2-y) ∂(volume : Measure (Phase d)) := by
      have hchange := integral_sub_left_eq_self
        (fun y : Phase d => k y * w (z.1,z.2-y))
        (volume : Measure (Phase d)) z.2
      calc
        spacetimePhaseMollify φ δ w z.1 z.2 =
            ∫ y, k (z.2-y) * w (z.1,y) ∂(volume : Measure (Phase d)) := by
          rw [spacetimePhaseMollify, phaseMollify]
          apply integral_congr_ae
          exact ae_of_all _ fun y => by simp [k, mul_comm]
        _ = _ := by simpa [sub_sub_cancel] using hchange
    have hforceConv :
        (∫ y, (w (z.1,y) * phaseMollifier φ δ (z.2-y)) • gradient U y.q
          ∂(volume : Measure (Phase d))) =
          ∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d)) := by
      have hchange := integral_sub_left_eq_self
        (fun y : Phase d => k y • g (z.1,z.2-y))
        (volume : Measure (Phase d)) z.2
      calc
        _ = ∫ y, phaseMollifier φ δ (z.2-y) • g (z.1,y)
            ∂(volume : Measure (Phase d)) := by
          apply integral_congr_ae
          exact ae_of_all _ fun y => by simp [g, smul_smul, mul_comm]
        _ = _ := by simpa [k, sub_sub_cancel] using hchange
    rw [forceCommutator, hconv, hforceConv]
    simp [g, sub_smul, smul_smul]
  have hdecompAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d =>
        (spacetimePhaseMollify φ δ w z.1 z.2 - w z) • gradient U z.2.q + g z -
          (∫ y, k y • g (z.1,z.2-y) ∂(volume : Measure (Phase d)))) μ := by
    exact (((hwMollifiedAEM.sub hwAEM).smul hgradAEM).add hgAEM').sub hmollG
  have hforceAEM : AEStronglyMeasurable
      (fun z : ℝ × Phase d => forceCommutator U φ δ w z.1 z.2) μ :=
    hdecompAEM.congr (Filter.Eventually.of_forall fun z => (hdecomp z).symm)
  exact ⟨hrMollifiedAEM, hcommMollified, hforceAEM⟩

end GKEK.Internal.Cauchy

end
