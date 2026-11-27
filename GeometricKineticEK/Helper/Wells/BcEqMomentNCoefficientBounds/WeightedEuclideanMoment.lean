/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp
public import TauCeti.Data.ENNReal.Holder
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Weighted Euclidean moment estimate

The sectionwise integral of a Euclidean-valued function is controlled by a scalar product
majorant and Hölder's inequality.
-/

@[expose] public section

open ENNReal MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Wells

private theorem bcMoment_eNormIntegralMul {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {p s : ℝ≥0∞} [HolderTriple p s 1] {f ψ : β → ℝ}
    (hf : MemLp f p ν) (hψ : MemLp ψ s ν) :
    ‖∫ v, f v * ψ v ∂ν‖ₑ ≤ eLpNorm f p ν * eLpNorm ψ s ν := by
  have hmul : MemLp (fun v => f v * ψ v) 1 ν := hf.mul hψ
  have hmulInt : Integrable (fun v => f v * ψ v) ν := memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ v, f v * ψ v ∂ν‖ₑ ≤ ∫⁻ v, ‖f v * ψ v‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun v => f v * ψ v) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmulInt.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f p ν * eLpNorm ψ s ν := by
      simpa using eLpNorm_le_eLpNorm_mul_eLpNorm (p := p) (q := s) (r := 1)
        (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hψ.aestronglyMeasurable (ae_of_all _ fun _ => by simp)
    _ = _ := by simp

/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate : the weighted Euclidean integral has its `Lᵖ` norm bounded by the product of the `Lᵖ` norm
of the data and the `Lˢ` norm of the weight. -/
theorem bc_moment_weighted_euclidean {α β E ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [Fintype ι] {μ : Measure α} {ν : Measure β}
    [SFinite ν] {p s : ℝ≥0∞} [HolderTriple p s 1]
    {F : α × β → EuclideanSpace ℝ ι} {f : α × β → E} {ψ : β → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hf : MemLp f p (μ.prod ν))
    (hψ : MemLp ψ s ν)
    (hbound : ∀ᵐ q ∂μ, ∀ᵐ v ∂ν, ‖F (q, v)‖ ≤ ‖f (q, v)‖ * ‖ψ v‖) :
    let m : α → EuclideanSpace ℝ ι :=
      fun q => WithLp.toLp 2 (fun i : ι => ∫ v, (F (q, v)) i ∂ν)
    MemLp m p μ ∧ eLpNorm (fun q => ‖m q‖) p μ ≤ eLpNorm ψ s ν * eLpNorm f p (μ.prod ν) := by
  dsimp only
  let fNorm : α × β → ℝ := fun z => ‖f z‖
  let ψNorm : β → ℝ := fun v => ‖ψ v‖
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun v => fNorm (q, v)) p ν
  let majorant : α → ℝ := fun q => ∫ v, fNorm (q, v) * ψNorm v ∂ν
  let moment : α → EuclideanSpace ℝ ι := fun q => ∫ v, F (q, v) ∂ν
  have hfNorm : MemLp fNorm p (μ.prod ν) := hf.norm
  have hψNorm : MemLp ψNorm s ν := hψ.norm
  have hweight : AEStronglyMeasurable
      (fun z : α × β => fNorm z * ψNorm z.2) (μ.prod ν) :=
    hfNorm.aestronglyMeasurable.mul hψNorm.aestronglyMeasurable.comp_snd
  have hmajorantMeas : AEStronglyMeasurable majorant μ := by
    dsimp [majorant]
    exact hweight.integral_prod_right'
  have hsectionNormMeas : AEStronglyMeasurable sectionNorm μ := by
    dsimp [sectionNorm]
    exact hfNorm.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm p μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun v => fNorm (q, v)) p ν) p μ < ⊤
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hfNorm.aestronglyMeasurable]
    exact hfNorm.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun v => fNorm (q, v)) p ν := by
    filter_upwards [hf.ae_memLp_prod_right] with q hq
    exact hq.norm
  have hsectionF : ∀ᵐ q ∂μ, AEStronglyMeasurable (fun v => F (q, v)) ν :=
    hF.prodMk_left
  have hsectionBound : ∀ᵐ q ∂μ, ∀ᵐ v ∂ν,
      ‖F (q, v)‖ ≤ fNorm (q, v) * ψNorm v := by
    filter_upwards [hbound] with q hq
    filter_upwards [hq] with v hv
    simpa [fNorm, ψNorm] using hv
  let weightNorm : ℝ≥0∞ := eLpNorm ψNorm s ν
  have hmajorantBound : ∀ᵐ q ∂μ,
      ‖majorant q‖ₑ ≤ sectionNorm q * weightNorm := by
    filter_upwards [hsection] with q hq
    have hq' := bcMoment_eNormIntegralMul (hq) hψNorm
    simpa [majorant, sectionNorm, weightNorm] using hq'
  have hweightedSections : MemLp (fun q => sectionNorm q * weightNorm) p μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * weightNorm) =
        fun q => weightNorm * sectionNorm q := by
      funext q
      exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal (μ := μ) (p := p) (c := weightNorm)
      hsectionNormMeas]
    exact ENNReal.mul_lt_top hψNorm.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hmajorantLp : MemLp majorant p μ :=
    hweightedSections.of_le_eNorm hmajorantMeas hmajorantBound
  have hsectionFInt : ∀ᵐ q ∂μ, Integrable (fun v => F (q, v)) ν := by
    filter_upwards [hsectionF, hsection, hsectionBound] with q hFq hfnq hboundq
    have hdom : MemLp (fun v => fNorm (q, v) * ψNorm v) 1 ν := hfnq.mul hψNorm
    have hdomInt : Integrable (fun v => fNorm (q, v) * ψNorm v) ν :=
      memLp_one_iff_integrable.mp hdom
    exact hdomInt.mono' hFq hboundq
  have hmomentMeas : AEStronglyMeasurable moment μ := by
    dsimp [moment]
    exact hF.integral_prod_right'
  have hm_eq :
      (fun q => WithLp.toLp 2 (fun i : ι => ∫ v, (F (q, v)) i ∂ν)) =ᵐ[μ] moment := by
    filter_upwards [hsectionFInt] with q hFq
    have hcoord : ∀ i : ι, Integrable (fun v => (F (q, v)) i) ν := by
      intro i
      exact hFq.eval_piLp i
    dsimp [moment]
    ext i
    exact (eval_integral_piLp hcoord i).symm
  have hmomentBound : ∀ᵐ q ∂μ, ‖moment q‖ₑ ≤ ‖majorant q‖ₑ := by
    filter_upwards [hsectionF, hsection, hsectionBound] with q hFq hfnq hboundq
    have hdom : MemLp (fun v => fNorm (q, v) * ψNorm v) 1 ν := hfnq.mul hψNorm
    have hdomInt : Integrable (fun v => fNorm (q, v) * ψNorm v) ν :=
      memLp_one_iff_integrable.mp hdom
    have hFInt : Integrable (fun v => F (q, v)) ν := hdomInt.mono' hFq hboundq
    have hnorm : ‖∫ v, F (q, v) ∂ν‖ ≤ majorant q := by
      calc
        ‖∫ v, F (q, v) ∂ν‖ ≤ ∫ v, ‖F (q, v)‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ v, fNorm (q, v) * ψNorm v ∂ν := integral_mono_ae hFInt.norm hdomInt hboundq
        _ = majorant q := rfl
    have hmajorant_nonneg : 0 ≤ majorant q := by
      apply integral_nonneg_of_ae
      exact ae_of_all _ fun v => mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnorm' : ‖∫ v, F (q, v) ∂ν‖ ≤ ‖majorant q‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hmajorant_nonneg] using hnorm
    simpa only [eNorm_le_iff_norm_le, moment, majorant] using hnorm'
  have hmomentLp : MemLp moment p μ := hmajorantLp.of_le_eNorm hmomentMeas hmomentBound
  have hmainLp : MemLp
      (fun q => WithLp.toLp 2 (fun i : ι => ∫ v, (F (q, v)) i ∂ν)) p μ :=
    (memLp_congr_ae hm_eq).2 hmomentLp
  refine ⟨hmainLp, ?_⟩
  rw [eLpNorm_norm (fun q => WithLp.toLp 2 (fun i : ι => ∫ v, (F (q, v)) i ∂ν))
    hmainLp.aestronglyMeasurable, eLpNorm_congr_ae hm_eq]
  calc
    eLpNorm moment p μ ≤ eLpNorm majorant p μ :=
      eLpNorm_mono_eNorm_ae hmomentMeas hmomentBound
    _ ≤ eLpNorm (fun q => sectionNorm q * weightNorm) p μ :=
      eLpNorm_mono_eNorm_ae hmajorantMeas hmajorantBound
    _ = weightNorm * eLpNorm sectionNorm p μ := by
      have hfun : (fun q => sectionNorm q * weightNorm) =
          fun q => weightNorm * sectionNorm q := by
        funext q
        exact mul_comm _ _
      rw [hfun, eLpNorm_const_mul_ennreal (μ := μ) (p := p) (c := weightNorm)
        hsectionNormMeas]
    _ = weightNorm * eLpNorm fNorm p (μ.prod ν) := by
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hfNorm.aestronglyMeasurable]
    _ = eLpNorm ψ s ν * eLpNorm f p (μ.prod ν) := by
      simp [weightNorm, ψNorm, fNorm, eLpNorm_norm ψ hψ.aestronglyMeasurable,
        eLpNorm_norm f hf.aestronglyMeasurable]

end GKEK.Internal.Wells
