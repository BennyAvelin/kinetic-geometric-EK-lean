/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Function.Lp.Convolution
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# The phase convolution is an `L²` contraction on an interior slab
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Convolution

namespace GKEK.Internal.Cauchy

private theorem lionsForcePairingPhaseVolumeIsAddHaar {d : ℕ} :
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

private theorem lionsForcePairingPhaseMollifierProperties {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {r : ℝ // 0 < r}) :
    Integrable (phaseMollifier φ δ) volume ∧
      (∫ x, phaseMollifier φ δ x ∂volume = 1) ∧
      (∫ x, ‖phaseMollifier φ δ x‖ ∂volume = 1) := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  have hk := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkcont : Continuous k := hk.1.1.continuous
  have hkintegrable : Integrable k volume := hkcont.integrable_of_hasCompactSupport hk.1.2
  have hintegral : ∫ x, k x ∂volume = 1 := by
    let a : ℝ := δ.1⁻¹
    have ha : 0 < a := by simp [a, δ.2]
    have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) φ a
    have hfinrank : Module.finrank ℝ (Phase d) = 2 * d := by
      calc
        Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
          (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
        _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) :=
          Module.finrank_prod
        _ = 2 * d := by simp [Pos, two_mul]
    have hp : 0 < a ^ (2 * d) := pow_pos ha _
    have hnorm : ∫ x, k x ∂volume =
        a ^ (2 * d) * ∫ x, φ (a • x) ∂volume := by
      simp only [k, phaseMollifier, a, ← integral_const_mul]
    rw [hnorm, hscale, hfinrank, hφ.2.2.2.2]
    rw [abs_of_pos (inv_pos.mpr hp)]
    simp only [smul_eq_mul]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
  have hnonneg : ∀ x, 0 ≤ k x := by
    intro x
    simp only [k, phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr δ.2.le) _) (hφ.2.1 _)
  have hnormintegral : ∫ x, ‖k x‖ ∂volume = 1 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall fun x => Real.norm_of_nonneg (hnonneg x)),
      hintegral]
  exact ⟨by simpa [k] using hkintegrable, hintegral, hnormintegral⟩

set_option linter.style.haveILetI false in
private theorem lionsForcePairingConvolutionSliceContract {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (k : Phase d → ℝ) (hk : Integrable k volume) (hknorm : ∫ y, ‖k y‖ ∂volume = 1)
    (g : Phase d → E) (hg : MemLp g 2 volume) :
    MemLp (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) 2 volume ∧
      eLpNorm (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) 2 volume ≤
        eLpNorm g 2 volume := by
  letI instCauchyLionsForcePairingPhaseHaar : Measure.IsAddHaarMeasure
      (volume : Measure (Phase d)) := lionsForcePairingPhaseVolumeIsAddHaar
  letI instCauchyLionsForcePairingExponent : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let C := TauCeti.convolutionLp (F := E) hp k (volume : Measure (Phase d))
  have hrepr := TauCeti.convolutionLp_ae_eq_convolution (F := E) hp hk hg
  have hmemLp : MemLp (fun x : Phase d => (C (hg.toLp g)) x) 2 volume :=
    Lp.memLp (C (hg.toLp g))
  have hmem : MemLp (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) 2 volume :=
    (memLp_congr_ae (μ := volume) (p := (2 : ℝ≥0∞)) hrepr).mp hmemLp
  have hnormrepr : ‖C (hg.toLp g)‖ =
      (eLpNorm (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) 2 volume).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hrepr]
  have hnormle : ‖C (hg.toLp g)‖ ≤ ‖hg.toLp g‖ := by
    calc
      ‖C (hg.toLp g)‖ ≤ ‖C‖ * ‖hg.toLp g‖ := C.le_opNorm _
      _ ≤ (∫ y, ‖k y‖ ∂volume) * ‖hg.toLp g‖ :=
        mul_le_mul_of_nonneg_right (TauCeti.norm_convolutionLp_le hp k) (norm_nonneg _)
      _ = ‖hg.toLp g‖ := by rw [hknorm, one_mul]
  have hreal :
      (eLpNorm (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) 2 volume).toReal ≤
        (eLpNorm g 2 volume).toReal := by
    rw [← hnormrepr]
    calc
      ‖C (hg.toLp g)‖ ≤ ‖hg.toLp g‖ := hnormle
      _ = (eLpNorm g 2 volume).toReal := Lp.norm_toLp g hg
  have hnorm :
      eLpNorm (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) 2 volume ≤
        eLpNorm g 2 volume := by
    calc
      _ = ENNReal.ofReal
          (eLpNorm (fun x => (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) 2 volume).toReal :=
            (ENNReal.ofReal_toReal hmem.eLpNorm_ne_top).symm
      _ ≤ ENNReal.ofReal (eLpNorm g 2 volume).toReal := ENNReal.ofReal_le_ofReal hreal
      _ = _ := ENNReal.ofReal_toReal hg.eLpNorm_ne_top
  exact ⟨hmem, hnorm⟩

private theorem lionsForcePairingSlabExtension {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (K' : Set (Phase d)) (hK' : MeasurableSet K')
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K'))) :
    MemLp ((Set.univ ×ˢ K').indicator f) 2
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      eLpNorm ((Set.univ ×ˢ K').indicator f) 2
          ((volume.restrict (Ioo 0 T)).prod volume) =
        eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K')) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × Phase d) := μt.prod volume
  let S : Set (ℝ × Phase d) := Set.univ ×ˢ K'
  have hS : MeasurableSet S := MeasurableSet.univ.prod hK'
  have hrestrict : μ.restrict S = μt.prod (volume.restrict K') := by
    have h := Measure.prod_restrict (μ := μt) (ν := (volume : Measure (Phase d)))
        Set.univ K'
    simpa only [Measure.restrict_univ, S, μ, μt] using h.symm
  have hmem : MemLp (S.indicator f) 2 μ := by
    rw [memLp_indicator_iff_restrict hS.nullMeasurableSet]
    simpa only [hrestrict] using hf
  have hnorm : eLpNorm (S.indicator f) 2 μ = eLpNorm f 2 (μ.restrict S) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  refine ⟨?_, ?_⟩
  · simpa only [S, μ, μt] using hmem
  · rw [hnorm, hrestrict]

set_option linter.style.haveILetI false in
private theorem lionsForcePairingPhaseShearMeasurePreserving {d : ℕ}
    (μt : Measure ℝ) (hfinite : SFinite μt) :
    MeasurePreserving
      (fun z : (ℝ × Phase d) × Phase d => ((z.1.1, z.1.2 - z.2), z.2))
      ((μt.prod (volume : Measure (Phase d))).prod (volume : Measure (Phase d)))
      ((μt.prod (volume : Measure (Phase d))).prod (volume : Measure (Phase d))) := by
  letI instCauchyLionsForcePairingShearPhaseHaar : Measure.IsAddHaarMeasure
      (volume : Measure (Phase d)) := lionsForcePairingPhaseVolumeIsAddHaar
  letI instCauchyLionsForcePairingShearTimeSFinite : SFinite μt := hfinite
  have h₁ : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((ℝ × Phase d) × Phase d) ≃ᵐ ℝ × (Phase d × Phase d))
      ((μt.prod (volume : Measure (Phase d))).prod (volume : Measure (Phase d)))
      (μt.prod ((volume : Measure (Phase d)).prod volume)) :=
    MeasureTheory.measurePreserving_prodAssoc μt
      (volume : Measure (Phase d)) (volume : Measure (Phase d))
  let h₂ : MeasurePreserving
      (fun z : ℝ × (Phase d × Phase d) => (z.1, (z.2.1 - z.2.2, z.2.2)))
      (μt.prod ((volume : Measure (Phase d)).prod volume))
      (μt.prod ((volume : Measure (Phase d)).prod volume)) := by
    exact (MeasurePreserving.id μt).prod (measurePreserving_sub_prod
      (μ := (volume : Measure (Phase d))) (ν := volume))
  have h := h₁.symm.comp (h₂.comp h₁)
  have hfun :
      (fun z : (ℝ × Phase d) × Phase d => ((z.1.1, z.1.2 - z.2), z.2)) =
        (MeasurableEquiv.prodAssoc.symm ∘
          (fun q : ℝ × (Phase d × Phase d) =>
            (q.1, (q.2.1 - q.2.2, q.2.2))) ∘ MeasurableEquiv.prodAssoc) := by
    funext z
    cases z with
    | mk z y => cases z with
      | mk t x => rfl
  rw [hfun]
  exact h

set_option linter.style.haveILetI false in
private theorem lionsForcePairingPhaseConvolutionGlobalL2 {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {r : ℝ // 0 < r}) (g : ℝ × Phase d → E)
    (hg : MemLp g 2 ((volume.restrict (Ioo 0 T)).prod volume)) :
    let k : Phase d → ℝ := phaseMollifier φ δ
    let B : ℝ × Phase d → E := fun z => ∫ y, k y • g (z.1, z.2 - y) ∂volume
    MemLp B 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
      eLpNorm B 2 ((volume.restrict (Ioo 0 T)).prod volume) ≤
        eLpNorm g 2 ((volume.restrict (Ioo 0 T)).prod volume) := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μ : Measure (ℝ × Phase d) := μt.prod volume
  let k : Phase d → ℝ := phaseMollifier φ δ
  let B : ℝ × Phase d → E := fun z => ∫ y, k y • g (z.1, z.2 - y) ∂volume
  let hp : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  let props := lionsForcePairingPhaseMollifierProperties φ hφ δ
  have hk : Integrable k volume := by simpa only [k] using props.1
  have hknorm : ∫ y, ‖k y‖ ∂volume = 1 := by simpa only [k] using props.2.2
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelSupport : tsupport k ⊆ Metric.closedBall 0 δ.1 := by
    simpa only [k] using hkernel.2.1
  have hμtSFinite : SFinite μt := by dsimp [μt]; infer_instance
  have hshear := lionsForcePairingPhaseShearMeasurePreserving (d := d) μt hμtSFinite
  have hpull : AEStronglyMeasurable
      (fun q : (ℝ × Phase d) × Phase d => g (q.1.1, q.1.2 - q.2))
      (μ.prod (volume : Measure (Phase d))) := by
    have hfst : AEStronglyMeasurable (fun q : (ℝ × Phase d) × Phase d => g q.1)
        (μ.prod (volume : Measure (Phase d))) := hg.aestronglyMeasurable.comp_fst
    exact hfst.comp_measurePreserving hshear
  have hint : AEStronglyMeasurable
      (fun q : (ℝ × Phase d) × Phase d => k q.2 • g (q.1.1, q.1.2 - q.2))
      (μ.prod (volume : Measure (Phase d))) := by
    have hkmeas : AEStronglyMeasurable k volume :=
      hkernel.1.1.continuous.aestronglyMeasurable
    exact hkmeas.comp_snd.smul hpull
  have hBmeas : AEStronglyMeasurable B μ := by
    change AEStronglyMeasurable (fun z => ∫ y,
      (fun q : (ℝ × Phase d) × Phase d => k q.2 • g (q.1.1, q.1.2 - q.2)) (z,y)
        ∂volume) μ
    exact hint.integral_prod_right'
  have hgood : ∀ᵐ t ∂μt, MemLp (fun x => g (t,x)) 2 volume :=
    hg.ae_memLp_prod_right
  have hcontract : ∀ᵐ t ∂μt,
      eLpNorm (fun x => B (t,x)) 2 volume ≤ eLpNorm (fun x => g (t,x)) 2 volume := by
    filter_upwards [hgood] with t ht
    have hc := lionsForcePairingConvolutionSliceContract k hk hknorm
      (fun x => g (t,x)) ht
    simpa only [B, k, convolution_lsmul] using hc.2
  have houter :
      eLpNorm (fun t => eLpNorm (fun x => B (t,x)) 2 volume) 2 μt ≤
        eLpNorm (fun t => eLpNorm (fun x => g (t,x)) 2 volume) 2 μt := by
    apply eLpNorm_mono_eNorm_ae (hBmeas.eLpNorm_prod_right (p := 2) (ν := volume))
    filter_upwards [hcontract] with t ht
    simpa only [eNorm_eq_self] using ht
  have hbound : eLpNorm B 2 μ ≤ eLpNorm g 2 μ := by
    rw [TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hBmeas,
      TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hg.aestronglyMeasurable]
    exact houter
  have hBmem : MemLp B 2 μ := by
    rw [memLp_iff]
    exact lt_of_le_of_lt hbound hg.eLpNorm_lt_top
  exact ⟨by simpa only [B, μ, μt] using hBmem,
    by simpa only [B, μ, μt] using hbound⟩

/-- The phase mollification is an `L²` contraction on a smaller slab whenever every kernel translate
from `K` remains in `K'` (the L² force pairing step in the proof of the initial-value chain rule for
the L² weak class). -/
theorem lionsForcePairingPhaseConvolutionL2 {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (K K' : Set (Phase d)) (hK : MeasurableSet K) (hK' : MeasurableSet K')
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {r : ℝ // 0 < r})
    (hballs : ∀ x ∈ K, Metric.closedBall x δ.1 ⊆ K')
    (f : ℝ × Phase d → E)
    (hf : MemLp f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K'))) :
    let μ := (volume.restrict (Ioo 0 T)).prod (volume.restrict K)
    let A : ℝ × Phase d → E := fun z =>
      ∫ y, phaseMollifier φ δ y • f (z.1, z.2 - y) ∂volume
    MemLp A 2 μ ∧
      (eLpNorm A 2 μ).toReal ≤
        (eLpNorm f 2 ((volume.restrict (Ioo 0 T)).prod (volume.restrict K'))).toReal := by
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μfull : Measure (ℝ × Phase d) := μt.prod volume
  let μ : Measure (ℝ × Phase d) := μt.prod (volume.restrict K)
  let k : Phase d → ℝ := phaseMollifier φ δ
  let S : Set (ℝ × Phase d) := Set.univ ×ˢ K
  let g : ℝ × Phase d → E := (Set.univ ×ˢ K').indicator f
  let A : ℝ × Phase d → E := fun z => ∫ y, k y • f (z.1, z.2 - y) ∂volume
  let B : ℝ × Phase d → E := fun z => ∫ y, k y • g (z.1, z.2 - y) ∂volume
  change MemLp A 2 μ ∧ (eLpNorm A 2 μ).toReal ≤
    (eLpNorm f 2 (μt.prod (volume.restrict K'))).toReal
  have hext := lionsForcePairingSlabExtension T K' hK' f hf
  have hg : MemLp g 2 μfull := by simpa only [g, μfull, μt] using hext.1
  have hgnorm : eLpNorm g 2 μfull =
      eLpNorm f 2 (μt.prod (volume.restrict K')) := by
    simpa only [g, μfull, μt] using hext.2
  have hglobal := lionsForcePairingPhaseConvolutionGlobalL2 T φ hφ δ g hg
  have hglobal' : MemLp B 2 μfull ∧ eLpNorm B 2 μfull ≤ eLpNorm g 2 μfull := by
    simpa only [B, k, μfull, μt] using hglobal
  have hμle : μ ≤ μfull := by
    dsimp [μ, μfull]
    exact Measure.prod_mono le_rfl Measure.restrict_le_self
  have hBmem : MemLp B 2 μ := hglobal'.1.mono_measure hμle
  have hBnorm : eLpNorm B 2 μ ≤ eLpNorm g 2 μfull :=
    (eLpNorm_mono_measure B hμle).trans hglobal'.2
  have hBnorm' : eLpNorm B 2 μ ≤
      eLpNorm f 2 (μt.prod (volume.restrict K')) := by
    calc
      eLpNorm B 2 μ ≤ eLpNorm g 2 μfull := hBnorm
      _ = eLpNorm f 2 (μt.prod (volume.restrict K')) := hgnorm
  have hμrestrict : μfull.restrict S = μ := by
    change (μt.prod (volume : Measure (Phase d))).restrict (Set.univ ×ˢ K) =
      μt.prod (volume.restrict K)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hKae : ∀ᵐ z ∂μ, z.2 ∈ K := by
    rw [← hμrestrict]
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod hK)] with z hz
    exact hz.2
  have hkernel := phaseMollifier_isPhaseTest_and_support φ hφ δ
  have hkernelSupport : tsupport k ⊆ Metric.closedBall 0 δ.1 := by
    simpa only [k] using hkernel.2.1
  have hAB : A =ᵐ[μ] B := by
    filter_upwards [hKae] with z hz
    change (∫ y, k y • f (z.1, z.2 - y) ∂volume) =
      (∫ y, k y • g (z.1, z.2 - y) ∂volume)
    apply integral_congr_ae
    filter_upwards with y
    by_cases hky : k y = 0
    · simp [hky]
    · have hyts : y ∈ tsupport k := subset_closure hky
      have hyball : y ∈ Metric.closedBall 0 δ.1 := hkernelSupport hyts
      have hdist : dist (z.2 - y) z.2 ≤ δ.1 := by
        calc
          dist (z.2 - y) z.2 = dist y 0 := by
            rw [dist_eq_norm, dist_eq_norm]
            rw [show (z.2 - y) - z.2 = -(y - 0) by abel, norm_neg]
          _ ≤ δ.1 := Metric.mem_closedBall.mp hyball
      have hshift : z.2 - y ∈ Metric.closedBall z.2 δ.1 :=
        Metric.mem_closedBall.mpr hdist
      have hyK' : z.2 - y ∈ K' := hballs z.2 hz hshift
      have hpoint : g (z.1, z.2 - y) = f (z.1, z.2 - y) := by
        change ((Set.univ ×ˢ K').indicator f) (z.1, z.2 - y) = _
        have hz' : (z.1, z.2 - y) ∈ Set.univ ×ˢ K' := ⟨Set.mem_univ _, hyK'⟩
        simp only [Set.indicator_of_mem hz']
      simp [hpoint]
  refine ⟨(memLp_congr_ae hAB).mpr hBmem, ?_⟩
  rw [eLpNorm_congr_ae hAB]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top hBnorm'

end GKEK.Internal.Cauchy
