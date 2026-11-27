/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.BcEqZ
public import GeometricKineticEK.Helper.Wells.Defs
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.CubeData
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.PhaseProduct
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.ProfileFirstOrder
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.ProfileSecondOrder
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.CenteredFluctuation
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.MatrixMoment
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.ForceMoment
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.SourceMoment
public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Foundations.WeakSolutions
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.Data.ENNReal.Holder
public import TauCeti.MeasureTheory.Function.Lp.Iterated
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Calculus.Morse.Linearization

/-!
# Moment coefficient bounds

Bounds for the matrix, force, and source coefficients in the momentum moment identity.
-/

@[expose] public noncomputable section

open ENNReal MeasureTheory Set Topology TopologicalSpace
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

local instance instBcMomentHolderTwoTwoOne : HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

local instance instBcMomentHolderOneTopOne : HolderTriple (1 : ℝ≥0∞) ⊤ 1 := by
  let h : HolderTriple (⊤ : ℝ≥0∞) 1 1 := by
    simpa using (ENNReal.HolderTriple.of_le (p := (⊤ : ℝ≥0∞))
      (q := (1 : ℝ≥0∞)) (by simp))
  exact h.symm

private theorem bcMoment_eNormIntegralMulL2 {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {f ψ : β → ℝ} (hf : MemLp f 2 ν) (hψ : MemLp ψ 2 ν) :
    ‖∫ p, f p * ψ p ∂ν‖ₑ ≤ eLpNorm f 2 ν * eLpNorm ψ 2 ν := by
  have hmul : MemLp (fun p => f p * ψ p) 1 ν := hf.mul hψ
  have hmulInt : Integrable (fun p => f p * ψ p) ν := memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ p, f p * ψ p ∂ν‖ₑ ≤ ∫⁻ p, ‖f p * ψ p‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun p => f p * ψ p) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmulInt.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f 2 ν * eLpNorm ψ 2 ν := by
      exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hψ.aestronglyMeasurable
        (ae_of_all _ fun _ => by simp)
    _ = _ := by simp

private theorem bcMoment_eNormIntegralMulL1Top {β : Type*} [MeasurableSpace β]
    {ν : Measure β} {f ψ : β → ℝ} (hf : MemLp f 1 ν)
    (hψ : MemLp ψ (⊤ : ℝ≥0∞) ν) :
    ‖∫ p, f p * ψ p ∂ν‖ₑ ≤ eLpNorm f 1 ν * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
  have hmul : MemLp (fun p => f p * ψ p) 1 ν := hf.mul hψ
  have hmulInt : Integrable (fun p => f p * ψ p) ν := memLp_one_iff_integrable.mp hmul
  calc
    ‖∫ p, f p * ψ p ∂ν‖ₑ ≤ ∫⁻ p, ‖f p * ψ p‖ₑ ∂ν := eNorm_integral_le_lintegral_eNorm _
    _ = eLpNorm (fun p => f p * ψ p) 1 ν :=
      (eLpNorm_one_eq_lintegral_eNorm hmulInt.aestronglyMeasurable).symm
    _ ≤ (1 : ℝ≥0∞) * eLpNorm f 1 ν * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
      exact eLpNorm_le_eLpNorm_mul_eLpNorm (fun x y : ℝ => x * y) 1 continuous_mul
        hf.aestronglyMeasurable hψ.aestronglyMeasurable
        (ae_of_all _ fun _ => by simp)
    _ = _ := by simp

private theorem bcMoment_weightedMomentL2 {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F : α × β → ℝ} {ψ : β → ℝ} (hF : MemLp F 2 (μ.prod ν))
    (hψ : MemLp ψ 2 ν) :
    MemLp (fun q => ∫ p, F (q, p) * ψ p ∂ν) 2 μ ∧
      eLpNorm (fun q => ∫ p, F (q, p) * ψ p ∂ν) 2 μ ≤
        eLpNorm F 2 (μ.prod ν) * eLpNorm ψ 2 ν := by
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun p => F (q, p)) 2 ν
  let moment : α → ℝ := fun q => ∫ p, F (q, p) * ψ p ∂ν
  have hprod : AEStronglyMeasurable (fun z : α × β => F z * ψ z.2) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul hψ.aestronglyMeasurable.comp_snd
  have hmoment : AEStronglyMeasurable moment μ := hprod.integral_prod_right'
  have hsectionNorm : AEStronglyMeasurable sectionNorm μ :=
    hF.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm 2 μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun p => F (q, p)) 2 ν) 2 μ < ⊤
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
    exact hF
  have hmajorantLp : MemLp (fun q => sectionNorm q * eLpNorm ψ 2 ν) 2 μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * eLpNorm ψ 2 ν) =
        fun q => eLpNorm ψ 2 ν * sectionNorm q := by funext q; exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal (μ := μ) (p := 2)
      (c := eLpNorm ψ 2 ν) hsectionNorm]
    exact ENNReal.mul_lt_top hψ.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun p => F (q, p)) 2 ν := hF.ae_memLp_prod_right
  have hbound : ∀ᵐ q ∂μ,
      ‖moment q‖ₑ ≤ sectionNorm q * eLpNorm ψ 2 ν := by
    filter_upwards [hsection] with q hq
    exact bcMoment_eNormIntegralMulL2 hq hψ
  have hmomentLp : MemLp moment 2 μ := hmajorantLp.of_le_eNorm hmoment hbound
  refine ⟨hmomentLp, ?_⟩
  calc
    eLpNorm moment 2 μ ≤ eLpNorm (fun q => sectionNorm q * eLpNorm ψ 2 ν) 2 μ :=
      eLpNorm_mono_eNorm_ae hmoment hbound
    _ = eLpNorm ψ 2 ν * eLpNorm sectionNorm 2 μ := by
      rw [show (fun q => sectionNorm q * eLpNorm ψ 2 ν) =
        fun q => eLpNorm ψ 2 ν * sectionNorm q from by funext q; exact mul_comm _ _]
      rw [eLpNorm_const_mul_ennreal (μ := μ) (p := 2)
        (c := eLpNorm ψ 2 ν) hsectionNorm]
    _ = eLpNorm F 2 (μ.prod ν) * eLpNorm ψ 2 ν := by
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
      ring

private theorem bcMoment_weightedMomentL1 {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F : α × β → ℝ} {ψ : β → ℝ} (hF : MemLp F 1 (μ.prod ν))
    (hψ : MemLp ψ (⊤ : ℝ≥0∞) ν) :
    MemLp (fun q => ∫ p, F (q, p) * ψ p ∂ν) 1 μ ∧
      eLpNorm (fun q => ∫ p, F (q, p) * ψ p ∂ν) 1 μ ≤
        eLpNorm F 1 (μ.prod ν) * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
  let sectionNorm : α → ℝ≥0∞ := fun q => eLpNorm (fun p => F (q, p)) 1 ν
  let moment : α → ℝ := fun q => ∫ p, F (q, p) * ψ p ∂ν
  have hprod : AEStronglyMeasurable (fun z : α × β => F z * ψ z.2) (μ.prod ν) :=
    hF.aestronglyMeasurable.mul hψ.aestronglyMeasurable.comp_snd
  have hmoment : AEStronglyMeasurable moment μ := hprod.integral_prod_right'
  have hsectionNorm : AEStronglyMeasurable sectionNorm μ :=
    hF.aestronglyMeasurable.eLpNorm_prod_right
  have hsectionNormLp : MemLp sectionNorm 1 μ := by
    rw [memLp_iff]
    change eLpNorm (fun q => eLpNorm (fun p => F (q, p)) 1 ν) 1 μ < ⊤
    rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
    exact hF
  have hmajorantLp : MemLp (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) 1 μ := by
    rw [memLp_iff]
    have hfun : (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) =
        fun q => eLpNorm ψ (⊤ : ℝ≥0∞) ν * sectionNorm q := by funext q; exact mul_comm _ _
    rw [hfun, eLpNorm_const_mul_ennreal (μ := μ) (p := 1)
      (c := eLpNorm ψ (⊤ : ℝ≥0∞) ν) hsectionNorm]
    exact ENNReal.mul_lt_top hψ.eLpNorm_lt_top hsectionNormLp.eLpNorm_lt_top
  have hsection : ∀ᵐ q ∂μ, MemLp (fun p => F (q, p)) 1 ν := hF.ae_memLp_prod_right
  have hbound : ∀ᵐ q ∂μ,
      ‖moment q‖ₑ ≤ sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
    filter_upwards [hsection] with q hq
    exact bcMoment_eNormIntegralMulL1Top hq hψ
  have hmomentLp : MemLp moment 1 μ := hmajorantLp.of_le_eNorm hmoment hbound
  refine ⟨hmomentLp, ?_⟩
  calc
    eLpNorm moment 1 μ ≤ eLpNorm (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) 1 μ :=
      eLpNorm_mono_eNorm_ae hmoment hbound
    _ = eLpNorm ψ (⊤ : ℝ≥0∞) ν * eLpNorm sectionNorm 1 μ := by
      rw [show (fun q => sectionNorm q * eLpNorm ψ (⊤ : ℝ≥0∞) ν) =
        fun q => eLpNorm ψ (⊤ : ℝ≥0∞) ν * sectionNorm q from by funext q; exact mul_comm _ _]
      rw [eLpNorm_const_mul_ennreal (μ := μ) (p := 1)
        (c := eLpNorm ψ (⊤ : ℝ≥0∞) ν) hsectionNorm]
    _ = eLpNorm F 1 (μ.prod ν) * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
      rw [← TauCeti.eLpNorm_prod_eq_eLpNorm_eLpNorm hF.aestronglyMeasurable]
      ring

private theorem bcMoment_vectorWeightedL2 {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F : α × β → E} {f : α × β → ℝ} {ψ : β → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hf : MemLp f 2 (μ.prod ν))
    (hψ : MemLp ψ 2 ν)
    (hbound : ∀ᵐ q ∂μ, ∀ᵐ p ∂ν, ‖F (q, p)‖ ≤ ‖f (q, p)‖ * ‖ψ p‖) :
    MemLp (fun q => ∫ p, F (q, p) ∂ν) 2 μ ∧
      eLpNorm (fun q => ∫ p, F (q, p) ∂ν) 2 μ ≤
        eLpNorm f 2 (μ.prod ν) * eLpNorm ψ 2 ν := by
  let majorant : α → ℝ := fun q => ∫ p, ‖f (q, p)‖ * ‖ψ p‖ ∂ν
  let fNorm : α × β → ℝ := fun z => ‖f z‖
  let ψNorm : β → ℝ := fun p => ‖ψ p‖
  have hfNorm : MemLp fNorm 2 (μ.prod ν) := hf.norm
  have hψNorm : MemLp ψNorm 2 ν := hψ.norm
  have hmajorant := bcMoment_weightedMomentL2 hfNorm hψNorm
  have hmajorantMem : MemLp majorant 2 μ := by
    simpa [majorant, fNorm, ψNorm] using hmajorant.1
  have hmoment : AEStronglyMeasurable (fun q => ∫ p, F (q, p) ∂ν) μ :=
    hF.integral_prod_right'
  have hFsection : ∀ᵐ q ∂μ, AEStronglyMeasurable (fun p => F (q, p)) ν :=
    hF.prodMk_left
  have hfsection : ∀ᵐ q ∂μ, MemLp (fun p => f (q, p)) 2 ν := hf.ae_memLp_prod_right
  have hboundReal : ∀ᵐ q ∂μ, ‖∫ p, F (q, p) ∂ν‖ ≤ majorant q := by
    filter_upwards [hFsection, hfsection, hbound] with q hFs hfs hq
    have hdom : MemLp (fun p => ‖f (q, p)‖ * ‖ψ p‖) 1 ν := hfs.norm.mul hψ.norm
    have hdomInt : Integrable (fun p => ‖f (q, p)‖ * ‖ψ p‖) ν :=
      memLp_one_iff_integrable.mp hdom
    have hFint : Integrable (fun p => F (q, p)) ν :=
      hdomInt.mono' hFs hq
    calc
      ‖∫ p, F (q, p) ∂ν‖ ≤ ∫ p, ‖F (q, p)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ p, ‖f (q, p)‖ * ‖ψ p‖ ∂ν :=
        integral_mono_ae hFint.norm hdomInt hq
      _ = majorant q := rfl
  have hmajorant_nonneg (q : α) : 0 ≤ majorant q := by
    apply integral_nonneg_of_ae
    exact ae_of_all _ fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hboundEnorm : ∀ᵐ q ∂μ,
      ‖∫ p, F (q, p) ∂ν‖ₑ ≤ ‖majorant q‖ₑ := by
    filter_upwards [hboundReal] with q hq
    have hq' : ‖∫ p, F (q, p) ∂ν‖ ≤ ‖majorant q‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hmajorant_nonneg q)] using hq
    simpa only [eNorm_le_iff_norm_le] using hq' 
  have hmomentMem : MemLp (fun q => ∫ p, F (q, p) ∂ν) 2 μ :=
    hmajorantMem.of_le_eNorm hmoment hboundEnorm
  refine ⟨hmomentMem, ?_⟩
  calc
    eLpNorm (fun q => ∫ p, F (q, p) ∂ν) 2 μ ≤ eLpNorm majorant 2 μ :=
      eLpNorm_mono_eNorm_ae hmoment hboundEnorm
    _ ≤ eLpNorm fNorm 2 (μ.prod ν) * eLpNorm ψNorm 2 ν := by
      simpa [majorant, fNorm, ψNorm] using hmajorant.2
    _ = eLpNorm f 2 (μ.prod ν) * eLpNorm ψ 2 ν := by
      rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm ψ hψ.aestronglyMeasurable]

private theorem bcMoment_vectorWeightedL1 {α β E : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SFinite ν]
    {F : α × β → E} {f : α × β → ℝ} {ψ : β → ℝ}
    (hF : AEStronglyMeasurable F (μ.prod ν)) (hf : MemLp f 1 (μ.prod ν))
    (hψ : MemLp ψ (⊤ : ℝ≥0∞) ν)
    (hbound : ∀ᵐ q ∂μ, ∀ᵐ p ∂ν, ‖F (q, p)‖ ≤ ‖f (q, p)‖ * ‖ψ p‖) :
    MemLp (fun q => ∫ p, F (q, p) ∂ν) 1 μ ∧
      eLpNorm (fun q => ∫ p, F (q, p) ∂ν) 1 μ ≤
        eLpNorm f 1 (μ.prod ν) * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
  let majorant : α → ℝ := fun q => ∫ p, ‖f (q, p)‖ * ‖ψ p‖ ∂ν
  let fNorm : α × β → ℝ := fun z => ‖f z‖
  let ψNorm : β → ℝ := fun p => ‖ψ p‖
  have hfNorm : MemLp fNorm 1 (μ.prod ν) := hf.norm
  have hψNorm : MemLp ψNorm (⊤ : ℝ≥0∞) ν := hψ.norm
  have hmajorant := bcMoment_weightedMomentL1 hfNorm hψNorm
  have hmajorantMem : MemLp majorant 1 μ := by
    simpa [majorant, fNorm, ψNorm] using hmajorant.1
  have hmoment : AEStronglyMeasurable (fun q => ∫ p, F (q, p) ∂ν) μ :=
    hF.integral_prod_right'
  have hFsection : ∀ᵐ q ∂μ, AEStronglyMeasurable (fun p => F (q, p)) ν :=
    hF.prodMk_left
  have hfsection : ∀ᵐ q ∂μ, MemLp (fun p => f (q, p)) 1 ν := hf.ae_memLp_prod_right
  have hboundReal : ∀ᵐ q ∂μ, ‖∫ p, F (q, p) ∂ν‖ ≤ majorant q := by
    filter_upwards [hFsection, hfsection, hbound] with q hFs hfs hq
    have hdom : MemLp (fun p => ‖f (q, p)‖ * ‖ψ p‖) 1 ν := hfs.norm.mul hψ.norm
    have hdomInt : Integrable (fun p => ‖f (q, p)‖ * ‖ψ p‖) ν :=
      memLp_one_iff_integrable.mp hdom
    have hFint : Integrable (fun p => F (q, p)) ν :=
      hdomInt.mono' hFs hq
    calc
      ‖∫ p, F (q, p) ∂ν‖ ≤ ∫ p, ‖F (q, p)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ p, ‖f (q, p)‖ * ‖ψ p‖ ∂ν :=
        integral_mono_ae hFint.norm hdomInt hq
      _ = majorant q := rfl
  have hmajorant_nonneg (q : α) : 0 ≤ majorant q := by
    apply integral_nonneg_of_ae
    exact ae_of_all _ fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hboundEnorm : ∀ᵐ q ∂μ,
      ‖∫ p, F (q, p) ∂ν‖ₑ ≤ ‖majorant q‖ₑ := by
    filter_upwards [hboundReal] with q hq
    have hq' : ‖∫ p, F (q, p) ∂ν‖ ≤ ‖majorant q‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (hmajorant_nonneg q)] using hq
    simpa only [eNorm_le_iff_norm_le] using hq' 
  have hmomentMem : MemLp (fun q => ∫ p, F (q, p) ∂ν) 1 μ :=
    hmajorantMem.of_le_eNorm hmoment hboundEnorm
  refine ⟨hmomentMem, ?_⟩
  calc
    eLpNorm (fun q => ∫ p, F (q, p) ∂ν) 1 μ ≤ eLpNorm majorant 1 μ :=
      eLpNorm_mono_eNorm_ae hmoment hboundEnorm
    _ ≤ eLpNorm fNorm 1 (μ.prod ν) * eLpNorm ψNorm (⊤ : ℝ≥0∞) ν := by
      simpa [majorant, fNorm, ψNorm] using hmajorant.2
    _ = eLpNorm f 1 (μ.prod ν) * eLpNorm ψ (⊤ : ℝ≥0∞) ν := by
      rw [eLpNorm_norm f hf.aestronglyMeasurable, eLpNorm_norm ψ hψ.aestronglyMeasurable]

private theorem bcMoment_compactPositionCubeClosure {d : ℕ} (c : GKEK.Pos d)
    (r : ℝ) : IsCompact (closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  let ePos : GKEK.Pos d ≃ₜ (Fin d → ℝ) :=
    (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph
  let K : Set (Fin d → ℝ) := {q | ∀ i : Fin d, q i ∈ Set.Icc (c i - r) (c i + r)}
  have hK : IsCompact K := by
    simpa [K, Set.mem_Icc] using
      (isCompact_pi_infinite fun i : Fin d =>
        (isCompact_Icc : IsCompact (Set.Icc (c i - r) (c i + r))))
  have hKpos : IsCompact (ePos ⁻¹' K) := ePos.isCompact_preimage.mpr hK
  have hcube : {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K := by
    intro q hq
    change ∀ i : Fin d, (ePos q) i ∈ Set.Icc (c i - r) (c i + r)
    intro i
    have hi := abs_lt.mp (hq i)
    simpa [ePos] using (show c i - r ≤ q i ∧ q i ≤ c i + r by constructor <;> linarith)
  have hclosure :
      closure {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r} ⊆ ePos ⁻¹' K :=
    closure_minimal hcube hKpos.isClosed
  exact hKpos.of_isClosed_subset isClosed_closure hclosure

private theorem bcMoment_finitePositionCube {d : ℕ} (c : GKEK.Pos d) (r : ℝ) :
    IsFiniteMeasure (volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - c i| < r}) := by
  apply isFiniteMeasure_restrict.mpr
  apply ne_of_lt
  refine lt_of_le_of_lt (measure_mono subset_closure) ?_
  exact (bcMoment_compactPositionCubeClosure c r).measure_lt_top

private theorem bcMoment_phaseCubeToPair {d : ℕ} (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p}))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p)) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d := fun y => GKEK.Phase.mk y.1 y.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p = Qq ×ˢ Qp := by
    ext y
    simp [f, Qq, Qp, GKEK.Internal.Wells.phaseProductCube, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p]
  have hQq : MeasurableSet Qq := by dsimp [Qq]; measurability
  have hQp : MeasurableSet Qp := by dsimp [Qp]; measurability
  have hD : MeasurableSet (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p) := by
    change MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) => (WithLp.ofLp x).2)
      fun_prop
    exact (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [f, hpre, ← hprod, Qq, Qp] using hrestrict

private theorem bcMoment_pairToPhaseCube {d : ℕ} (x₀ : GKEK.Phase d) (r_q r_p : ℝ) :
    MeasurePreserving
      (fun x : GKEK.Phase d => (x.q, x.p))
      (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))
      ((volume.restrict {q : GKEK.Pos d | ∀ i : Fin d, |q i - x₀.q i| < r_q}).prod
        (volume.restrict {p : GKEK.Pos d | ∀ i : Fin d, |p i - x₀.p i| < r_p})) := by
  let Qq : Set (GKEK.Pos d) := {q | ∀ i : Fin d, |q i - x₀.q i| < r_q}
  let Qp : Set (GKEK.Pos d) := {p | ∀ i : Fin d, |p i - x₀.p i| < r_p}
  let f : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d := WithLp.ofLp
  have hf : MeasurePreserving f (volume : Measure (GKEK.Phase d)) volume := by
    exact WithLp.volume_preserving_ofLp (GKEK.Pos d) (GKEK.Pos d)
  have hpre : f ⁻¹' (Qq ×ˢ Qp) = GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p := by
    ext x
    change (x.q ∈ Qq ∧ x.p ∈ Qp) ↔
      ((∀ i : Fin d, |x.q i - x₀.q i| < r_q) ∧
        ∀ i : Fin d, |x.p i - x₀.p i| < r_p)
    rfl
  have hD : MeasurableSet (Qq ×ˢ Qp) := by
    have hQq : MeasurableSet Qq := by dsimp [Qq]; measurability
    have hQp : MeasurableSet Qp := by dsimp [Qp]; measurability
    exact hQq.prod hQp
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  change MeasurePreserving (WithLp.ofLp : GKEK.Phase d → GKEK.Pos d × GKEK.Pos d)
    (volume.restrict (GKEK.Internal.Wells.phaseProductCube x₀ r_q r_p))
    ((volume.restrict Qq).prod (volume.restrict Qp))
  simpa only [hpre, ← hprod, Qq, Qp] using hrestrict

private theorem bcMoment_phaseMkQpEq {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;>
    simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]

private theorem bcMoment_fderiv_comp_affine {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (α : ℝ) (c x : E) :
    fderiv ℝ (fun y => f (α • (y - c))) x = α • fderiv ℝ f (α • (x - c)) := by
  calc
    fderiv ℝ (fun y => f (α • (y - c))) x =
        fderiv ℝ (fun y => f (α • y)) (x - c) := by
      simpa only [Function.comp_apply] using
        (fderiv_comp_sub (𝕜 := ℝ) (E := E) (F := F)
          (f := fun y => f (α • y)) (x := x) c)
    _ = α • fderiv ℝ f (α • (x - c)) := by
      rw [fderiv_comp_smul (f := f) (x := x - c) α]

private theorem bcMoment_gradient_comp_affine {d : ℕ} (f : GKEK.Pos d → ℝ)
    (α : ℝ) (c x : GKEK.Pos d) :
    gradient (fun y => f (α • (y - c))) x = α • gradient f (α • (x - c)) := by
  have hderiv := bcMoment_fderiv_comp_affine f α c x
  apply (InnerProductSpace.toDual ℝ (GKEK.Pos d)).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  exact hderiv

private theorem bcMoment_eLpNorm_comp_affine {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [ContinuousENorm E] (f : GKEK.Pos d → E) (hf : Continuous f)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (p : ℝ≥0∞) :
    eLpNorm (fun p => f ((1 / ℓ) • (p - c))) p volume =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / p.toReal)) * eLpNorm f p volume := by
  let g : GKEK.Pos d → E := fun x => f (ℓ⁻¹ • x)
  let t : GKEK.Pos d → GKEK.Pos d := fun x => x - c
  have htrans : MeasurePreserving t (volume : Measure (GKEK.Pos d)) volume := by
    simpa [t, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (GKEK.Pos d)) (-c))
  have hg : AEStronglyMeasurable g volume := by
    apply (hf.comp (continuous_const_smul ℓ⁻¹)).aestronglyMeasurable
  have hcomp : (fun p : GKEK.Pos d => f ((1 / ℓ) • (p - c))) = g ∘ t := by
    funext p
    simp [g, t, one_div]
  rw [hcomp, eLpNorm_comp_measurePreserving hg htrans]
  rw [Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure (GKEK.Pos d)))
    f (ne_of_gt hℓ) p]
  simp [finrank_euclideanSpace, abs_of_pos hℓ]

private theorem bcMoment_gradientCoordinate {d : ℕ} (f : GKEK.Pos d → ℝ)
    (p : GKEK.Pos d) (j : Fin d) :
    fderiv ℝ f p (EuclideanSpace.single j 1) = gradient f p j := by
  calc
    fderiv ℝ f p (EuclideanSpace.single j 1) =
        inner ℝ (gradient f p) (EuclideanSpace.single j 1) :=
      (inner_gradient_left (f := f) (x := p)
        (y := EuclideanSpace.single j (1 : ℝ))).symm
    _ = gradient f p j := by rw [EuclideanSpace.inner_single_right]; simp

private theorem bcMoment_hessian_comp_affine {d : ℕ} (f : GKEK.Pos d → ℝ)
    (α : ℝ) (c x : GKEK.Pos d) :
    fderiv ℝ (gradient (fun y => f (α • (y - c)))) x =
      α ^ 2 • fderiv ℝ (gradient f) (α • (x - c)) := by
  have hgrad : gradient (fun y => f (α • (y - c))) =
      α • fun y => gradient f (α • (y - c)) := by
    funext y
    exact bcMoment_gradient_comp_affine f α c y
  rw [hgrad, fderiv_const_smul_field]
  change α • fderiv ℝ (fun y => gradient f (α • (y - c))) x = _
  rw [bcMoment_fderiv_comp_affine (f := gradient f) (α := α) (c := c) (x := x)]
  rw [← mul_smul]
  congr 1
  ring

private theorem bcMoment_zetaJ_eq_negGradientCoord {d : ℕ}
    (ζ : GKEK.Pos d → ℝ) (j : Fin d) (p : GKEK.Pos d) :
    (-(fderiv ℝ ζ p (EuclideanSpace.single j 1))) = -gradient ζ p j := by
  rw [bcMoment_gradientCoordinate]

private def bcMoment_hessianSize {d : ℕ} (f : GKEK.Pos d → ℝ) :
    GKEK.Pos d → ℝ := fun p => Real.sqrt
      (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (gradient f) p (EuclideanSpace.single j 1) i) ^ 2)

private theorem bcMoment_hessianSize_memLp {d : ℕ} (f : GKEK.Pos d → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    MemLp (bcMoment_hessianSize f) 2 volume := by
  have hgradC1 : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) (by simp)
  have hfdCont : Continuous (fderiv ℝ (gradient f)) :=
    hgradC1.continuous_fderiv one_ne_zero
  have hgradCompact : HasCompactSupport (gradient f) := hfc.gradient
  have hfdCompact : HasCompactSupport (fderiv ℝ (gradient f)) :=
    HasCompactSupport.fderiv (𝕜 := ℝ) hgradCompact
  have hsizeContinuous : Continuous (bcMoment_hessianSize f) := by
    unfold bcMoment_hessianSize
    fun_prop
  have hsizeCompact : HasCompactSupport (bcMoment_hessianSize f) := by
    let size : (GKEK.Pos d →L[ℝ] GKEK.Pos d) → ℝ := fun L => Real.sqrt
      (∑ i : Fin d, ∑ j : Fin d, (L (EuclideanSpace.single j 1) i) ^ 2)
    have hsize : HasCompactSupport
        (size ∘ fun p => fderiv ℝ (gradient f) p) :=
      hfdCompact.comp_left (by simp [size])
    change HasCompactSupport (size ∘ fun p => fderiv ℝ (gradient f) p)
    simpa [size, bcMoment_hessianSize] using hsize
  exact hsizeContinuous.memLp_of_hasCompactSupport hsizeCompact

private theorem bcMoment_natScale_eq_rpow {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d = ℓ ^ (-(d : ℝ)) := by
  calc
    (1 / ℓ) ^ d = (ℓ ^ (-1 : ℝ)) ^ (d : ℝ) := by
      rw [one_div, Real.rpow_natCast, Real.rpow_neg_one]
    _ = ℓ ^ ((-1 : ℝ) * (d : ℝ)) := (Real.rpow_mul (le_of_lt hℓ) (-1) (d : ℝ)).symm
    _ = ℓ ^ (-(d : ℝ)) := by congr 1; ring

private theorem bcMoment_scaleFirst {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d * (1 / ℓ) * ℓ ^ ((d : ℝ) / 2) = ℓ ^ (-(d : ℝ) / 2 - 1) := by
  rw [bcMoment_natScale_eq_rpow hℓ,
    show 1 / ℓ = ℓ ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div]]
  rw [← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
  congr 1; ring

private theorem bcMoment_scaleSecond {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d * (1 / ℓ) ^ 2 * ℓ ^ ((d : ℝ) / 2) = ℓ ^ (-(d : ℝ) / 2 - 2) := by
  rw [bcMoment_natScale_eq_rpow hℓ, bcMoment_natScale_eq_rpow (d := 2) hℓ]
  rw [← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
  congr 1; ring

private theorem bcMoment_scaleTop {d : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d * (1 / ℓ) = ℓ ^ (-(d : ℝ) - 1) := by
  rw [bcMoment_natScale_eq_rpow hℓ,
    show 1 / ℓ = ℓ ^ (-1 : ℝ) by rw [Real.rpow_neg_one, one_div],
    ← Real.rpow_add hℓ]
  congr 1

private theorem bcMoment_euclideanTensorRankOneNorm {d : ℕ}
    (s : ℝ) (v w : GKEK.Pos d) :
    ‖(WithLp.toLp 2 (fun i : Fin d => (s * v.ofLp i) • w) :
      PiLp 2 (fun _ : Fin d => GKEK.Pos d))‖ =
      (|s| * ‖v‖) * ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, EuclideanSpace.norm_eq]
  simp_rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have hsum : (∑ i : Fin d, ((|s| * |v.ofLp i|) * ‖w‖) ^ 2) =
      (|s| * ‖w‖) ^ 2 * ∑ i : Fin d, |v.ofLp i| ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg (|s| * ‖w‖)), Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))]
  ring

private theorem bcMoment_tensorNorm {d : ℕ} (A : Fin d → Fin d → ℝ) :
    ‖(WithLp.toLp 2 (fun i : Fin d =>
      (WithLp.toLp 2 (fun j : Fin d => A i j) : GKEK.Pos d)) :
      PiLp 2 (fun _ : Fin d => GKEK.Pos d))‖ =
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt]
  · simp only [Real.norm_eq_abs, sq_abs]
  · positivity

private theorem bcMoment_flatTensorRankOneNorm {d : ℕ} (s : ℝ)
    (v w : GKEK.Pos d) :
    ‖(WithLp.toLp 2 (fun ij : Fin d × Fin d =>
      (s * v.ofLp ij.1) * w.ofLp ij.2) : EuclideanSpace ℝ (Fin d × Fin d))‖ =
      (|s| * ‖v‖) * ‖w‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum :
      (∑ ij : Fin d × Fin d, ((s * v.ofLp ij.1) * w.ofLp ij.2) ^ 2) =
        s ^ 2 * ((∑ i : Fin d, (v.ofLp i) ^ 2) *
          ∑ j : Fin d, (w.ofLp j) ^ 2) := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ i : Fin d, ∑ j : Fin d, ((s * v.ofLp i) * w.ofLp j) ^ 2 =
          ∑ i : Fin d, (s * v.ofLp i) ^ 2 * ∑ j : Fin d, (w.ofLp j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          ∑ j : Fin d, ((s * v.ofLp i) * w.ofLp j) ^ 2 =
              ∑ j : Fin d, (s * v.ofLp i) ^ 2 * (w.ofLp j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = (s * v.ofLp i) ^ 2 * ∑ j : Fin d, (w.ofLp j) ^ 2 := by
            rw [Finset.mul_sum]
      _ = (∑ i : Fin d, (s * v.ofLp i) ^ 2) *
          ∑ j : Fin d, (w.ofLp j) ^ 2 := by rw [← Finset.sum_mul]
      _ = s ^ 2 * ((∑ i : Fin d, (v.ofLp i) ^ 2) *
          ∑ j : Fin d, (w.ofLp j) ^ 2) := by
        have hfactor : ∑ i : Fin d, (s * v.ofLp i) ^ 2 =
            s ^ 2 * ∑ i : Fin d, (v.ofLp i) ^ 2 := by
          calc
            ∑ i : Fin d, (s * v.ofLp i) ^ 2 =
                ∑ i : Fin d, s ^ 2 * (v.ofLp i) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = s ^ 2 * ∑ i : Fin d, (v.ofLp i) ^ 2 := by
              rw [← Finset.mul_sum]
        rw [hfactor]
        ring
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (v.ofLp i) )]
  have hnormv : ‖v‖ = Real.sqrt (∑ i : Fin d, (v.ofLp i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  have hnormw : ‖w‖ = Real.sqrt (∑ i : Fin d, (w.ofLp i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  rw [← hnormv, ← hnormw]
  ring

private theorem bcMoment_innerVectorNormBound {d : ℕ}
    (F : Fin d → GKEK.Pos d) (v : GKEK.Pos d) :
    ‖(WithLp.toLp 2 (fun j : Fin d => inner ℝ (F j) v) : GKEK.Pos d)‖ ≤
      Real.sqrt (∑ j : Fin d, ‖F j‖ ^ 2) * ‖v‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs]
  have hsum : ∑ j : Fin d, |inner ℝ (F j) v| ^ 2 ≤
      ‖v‖ ^ 2 * ∑ j : Fin d, ‖F j‖ ^ 2 := by
    calc
    ∑ j : Fin d, |inner ℝ (F j) v| ^ 2 =
        ∑ j : Fin d, (inner ℝ (F j) v) ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      simp [sq_abs]
    _ ≤
        ∑ j : Fin d, (‖F j‖ * ‖v‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro j hj
      simpa [sq_abs] using
        (sq_le_sq₀ (abs_nonneg (inner ℝ (F j) v))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2
          (abs_real_inner_le_norm (F j) v)
    _ = ‖v‖ ^ 2 * ∑ j : Fin d, ‖F j‖ ^ 2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      ring
  have hroot : Real.sqrt (‖v‖ ^ 2 * ∑ j : Fin d, ‖F j‖ ^ 2) =
      Real.sqrt (∑ j : Fin d, ‖F j‖ ^ 2) * ‖v‖ := by
    rw [Real.sqrt_mul (sq_nonneg ‖v‖), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
    ring
  rw [← hroot]
  exact Real.sqrt_le_sqrt hsum

set_option linter.style.haveILetI false in
/-- Explicit momentum coefficient bounds with the profile factors displayed (the explicit momentum
coefficient bounds for the Bogovskii moment estimate). -/
theorem bc_moment_coefficient_bounds {d : ℕ} (_hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (_hU_lip : LocallyLipschitz U) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hε_le : ε ≤ 1)
    (c_q c_p : GKEK.Pos d) (ℓ_q ℓ_p : ℝ) (hℓq : 0 < ℓ_q) (hℓp : 0 < ℓ_p)
    (Qq Qp : Set (GKEK.Pos d))
    (hQq : Qq = {q | ∀ i : Fin d, |q i - c_q i| < ℓ_q / 2})
    (hQp : Qp = {p | ∀ i : Fin d, |p i - c_p i| < ℓ_p / 2})
    (hUgrad : GKEK.EssentiallyBoundedVectorOn volume Qq (gradient U))
    (u : GKEK.Phase d → ℝ) (G : GKEK.Phase d → GKEK.Pos d)
    (r : GKEK.Phase d → ℝ) (ζstar : GKEK.Pos d → ℝ)
    (hζ_smooth : ContDiff ℝ ∞ ζstar)
    (hζ_support : tsupport ζstar ⊆
      {p : GKEK.Pos d | ∀ i : Fin d, |p i| < 1 / 2})
    (_hζ_unit : ∫ p, ζstar p ∂volume = 1) :
    let Q : Set (GKEK.Phase d) := {x | x.q ∈ Qq ∧ x.p ∈ Qp};
    let ζ : GKEK.Pos d → ℝ := fun p => (1 / ℓ_p) ^ d *
      ζstar ((1 / ℓ_p) • (p - c_p));
    let a : GKEK.Pos d → ℝ := fun q =>
      ∫ p in Qp, u (GKEK.Phase.mk q p) * ζ p ∂volume;
    let z : GKEK.Phase d → ℝ := fun x => u x - a x.q;
    let ζj : Fin d → GKEK.Pos d → ℝ := fun j p =>
      -fderiv ℝ ζ p (EuclideanSpace.single j 1);
    let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q =>
      ∫ p in Qp, p i * ζj j p * z (GKEK.Phase.mk q p) ∂volume;
    let N : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ p in Qp,
        inner ℝ (ζj j p • (gradient U q + γ • p) +
          (γ * ε) • gradient (ζj j) p) (G (GKEK.Phase.mk q p)) ∂volume;
    let S : Fin d → GKEK.Pos d → ℝ := fun j q =>
      ∫ p in Qp, r (GKEK.Phase.mk q p) * ζj j p ∂volume;
    let P := sSup (Set.image (fun p : GKEK.Pos d => ‖p‖) Qp);
    let U₀ := (eLpNorm (fun q => ‖gradient U q‖) ⊤
      (volume.restrict Qq)).toReal;
    let Z₁ := (eLpNorm (fun p => ‖gradient ζstar p‖) 2 volume).toReal;
    let Z₂ := (eLpNorm (fun p => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (gradient ζstar) p (EuclideanSpace.single j 1) i) ^ 2))
        2 volume).toReal;
    let Zinf := (eLpNorm (fun p => ‖gradient ζstar p‖) ⊤ volume).toReal;
    (MemLp u 2 (volume.restrict Q) ∧ MemLp G 2 (volume.restrict Q) ∧
      GKEK.HasWeakMomentumGradientOn Q u G ∧ MemLp r 1 (volume.restrict Q) ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward Q U γ ε u r) →
    eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
      (M i j q) ^ 2)) 2 (volume.restrict Qq) ≤
        ENNReal.ofReal (P * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1)) *
          eLpNorm z 2 (volume.restrict Q) ∧
      eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2))
        2 (volume.restrict Qq) ≤
          ENNReal.ofReal ((U₀ + γ * P) * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1) +
            γ * Z₂ * ℓ_p ^ (-(d : ℝ) / 2 - 2)) *
            eLpNorm G 2 (volume.restrict Q) ∧
        eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2))
          1 (volume.restrict Qq) ≤
            ENNReal.ofReal (Zinf * ℓ_p ^ (-(d : ℝ) - 1)) *
              eLpNorm r 1 (volume.restrict Q) ∧
          (MemLp r 2 (volume.restrict Q) →
            eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2))
              2 (volume.restrict Qq) ≤
                ENNReal.ofReal (Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1)) *
                  eLpNorm r 2 (volume.restrict Q)) := by
  classical
  intro Q ζ a z ζj M N S P U₀ Z₁ Z₂ Zinf hdata
  rcases hdata with ⟨hu, hG, _hweak, hr, _heq⟩
  let μq : Measure (GKEK.Pos d) := volume.restrict Qq
  let μp : Measure (GKEK.Pos d) := volume.restrict Qp
  let μprod : Measure (GKEK.Pos d × GKEK.Pos d) := μq.prod μp
  have hqCube := bc_moment_cube_data c_q ℓ_q hℓq
  have hpCube := bc_moment_cube_data c_p ℓ_p hℓp
  have hQqMeas : MeasurableSet Qq := by
    rw [hQq]
    exact hqCube.1.measurableSet
  have hQpMeas : MeasurableSet Qp := by
    rw [hQp]
    exact hpCube.1.measurableSet
  have hμpFinite : IsFiniteMeasure μp := by
    dsimp [μp]
    rw [hQp]
    exact hpCube.2.2.1
  letI instBcMomentFiniteMomentumMeasure : IsFiniteMeasure μp := hμpFinite
  have hPnonneg : 0 ≤ P := by
    dsimp [P]
    rw [hQp]
    exact hpCube.2.2.2.1
  have hPbound : ∀ p ∈ Qp, ‖p‖ ≤ P := by
    dsimp [P]
    rw [hQp]
    exact hpCube.2.2.2.2
  have hMP : MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      μprod (volume.restrict Q) := by
    dsimp [μprod, μq, μp, Q]
    exact bc_moment_phase_mk_measure_preserving Qq Qp hQqMeas hQpMeas
  let up : GKEK.Pos d × GKEK.Pos d → ℝ :=
    fun y => u (GKEK.Phase.mk y.1 y.2)
  let Gp : GKEK.Pos d × GKEK.Pos d → GKEK.Pos d :=
    fun y => G (GKEK.Phase.mk y.1 y.2)
  let rp : GKEK.Pos d × GKEK.Pos d → ℝ :=
    fun y => r (GKEK.Phase.mk y.1 y.2)
  let zp : GKEK.Pos d × GKEK.Pos d → ℝ :=
    fun y => z (GKEK.Phase.mk y.1 y.2)
  have huPair : MemLp up 2 μprod := by
    change MemLp (u ∘ fun y : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk y.1 y.2) 2 μprod
    exact hu.comp_measurePreserving hMP
  have hGPair : MemLp Gp 2 μprod := by
    change MemLp (G ∘ fun y : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk y.1 y.2) 2 μprod
    exact hG.comp_measurePreserving hMP
  have hrPair : MemLp rp 1 μprod := by
    change MemLp (r ∘ fun y : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk y.1 y.2) 1 μprod
    exact hr.comp_measurePreserving hMP
  have hζstarCompact : HasCompactSupport ζstar := by
    change IsCompact (tsupport ζstar)
    apply (bcMoment_compactPositionCubeClosure (0 : GKEK.Pos d) 1).of_isClosed_subset
      (isClosed_tsupport ζstar)
    intro p hp
    have hp' := hζ_support hp
    apply subset_closure
    intro i
    have hi := hp' i
    have hi' : |p i| < (1 : ℝ) := lt_trans hi (by norm_num)
    simpa using hi'
  have hζsmooth : ContDiff ℝ ∞ ζ := by
    change ContDiff ℝ ∞ (fun p => (1 / ℓ_p) ^ d *
      ζstar ((1 / ℓ_p) • (p - c_p)))
    exact contDiff_const.mul (hζ_smooth.comp (by fun_prop))
  have hζ1 : ContDiff ℝ 1 ζ := hζsmooth.of_le (by norm_num)
  have hζ2 : ContDiff ℝ 2 ζ := hζsmooth.of_le (by norm_num)
  let x₀ : GKEK.Phase d := GKEK.Phase.mk c_q c_p
  have hQeq : Q = GKEK.Internal.Wells.phaseProductCube x₀ (ℓ_q / 2) (ℓ_p / 2) := by
    ext x
    simp [Q, GKEK.Internal.Wells.phaseProductCube, x₀, GKEK.Phase.mk,
      GKEK.Phase.q, GKEK.Phase.p, hQq, hQp]
  have hCoordMP : MeasurePreserving
      (fun x : GKEK.Phase d => (x.q, x.p)) (volume.restrict Q) μprod := by
    rw [hQeq]
    simpa [μprod, μq, μp, x₀, GKEK.Phase.mk, GKEK.Phase.q,
      GKEK.Phase.p, hQq, hQp] using
      (bcMoment_pairToPhaseCube x₀ (ℓ_q / 2) (ℓ_p / 2))
  have hprofile1 := bc_moment_profile_first_order c_p ℓ_p hℓp ζstar
    (hζ_smooth.of_le (by norm_num)) hζstarCompact μp Measure.restrict_le_self
  have hζMem : MemLp ζ 2 μp := by
    simpa [ζ] using hprofile1.1
  let K₁ : ℝ := Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1)
  have hK₁ : eLpNorm (fun p => ‖gradient ζ p‖) 2 μp ≤ ENNReal.ofReal K₁ := by
    simpa [K₁, ζ, Z₁] using hprofile1.2.1
  have hKtop : eLpNorm (fun p => ‖gradient ζ p‖) ⊤ μp ≤
      ENNReal.ofReal (Zinf * ℓ_p ^ (-(d : ℝ) - 1)) := by
    simpa [ζ, Zinf] using hprofile1.2.2
  have hζstarCompact2 : HasCompactSupport ζstar := hζstarCompact
  have hprofile2 := bc_moment_profile_second_order c_p ℓ_p hℓp ζstar
    (hζ_smooth.of_le (by norm_num)) hζstarCompact2 μp Measure.restrict_le_self
  let K₂ : ℝ := Z₂ * ℓ_p ^ (-(d : ℝ) / 2 - 2)
  have hK₂ : eLpNorm (fun p => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
      (fderiv ℝ (gradient ζ) p (EuclideanSpace.single j 1) i) ^ 2)) 2 μp ≤
        ENNReal.ofReal K₂ := by
    simpa [K₂, ζ, Z₂] using hprofile2
  have hK₁_nonneg : 0 ≤ K₁ := by
    dsimp [K₁, Z₁]
    positivity
  have hK₂_nonneg : 0 ≤ K₂ := by
    dsimp [K₂, Z₂]
    positivity
  have hzPair : MemLp zp 2 μprod := by
    change MemLp (fun y : GKEK.Pos d × GKEK.Pos d =>
      u (GKEK.Phase.mk y.1 y.2) -
        ∫ p in Qp, u (GKEK.Phase.mk y.1 p) * ζ p ∂volume) 2 μprod
    exact bc_moment_centered_memLp up huPair ζ hζMem
  have hZmem : MemLp z 2 (volume.restrict Q) := by
    have h := hzPair.comp_measurePreserving hCoordMP
    change MemLp (fun x : GKEK.Phase d => zp (x.q, x.p)) 2
      (volume.restrict Q) at h
    simpa [zp, bcMoment_phaseMkQpEq] using h
  have hzNorm : eLpNorm zp 2 μprod = eLpNorm z 2 (volume.restrict Q) := by
    have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      hZmem.aestronglyMeasurable hMP
    simpa [zp, μprod, Function.comp_def] using h
  have hGNorm : eLpNorm Gp 2 μprod = eLpNorm G 2 (volume.restrict Q) := by
    have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
      hG.aestronglyMeasurable hMP
    simpa [Gp, μprod, Function.comp_def] using h
  have hrNorm : eLpNorm rp 1 μprod = eLpNorm r 1 (volume.restrict Q) := by
    have h := eLpNorm_comp_measurePreserving (p := (1 : ℝ≥0∞))
      hr.aestronglyMeasurable hMP
    simpa [rp, μprod, Function.comp_def] using h
  have hM := bc_moment_matrix_bound (d := d) (μ := μq) (ν := μp)
    (z := zp) (hz := hzPair) (ζ := ζ) (hζ := hζ1) (P := P) (K := K₁)
    (hP := hPnonneg)
    (hp := (ae_restrict_mem hQpMeas).mono fun p hp => hPbound p hp)
    (hK := hK₁)
  have hMbound : eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
      (M i j q) ^ 2)) 2 μq ≤
        ENNReal.ofReal (P * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1)) *
          eLpNorm z 2 (volume.restrict Q) := by
    have hM' : eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
        (M i j q) ^ 2)) 2 μq ≤ ENNReal.ofReal (P * K₁) * eLpNorm zp 2 μprod := by
      simpa [M, ζj, zp, μp, μprod, μq] using hM.2
    calc
      eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
          (M i j q) ^ 2)) 2 μq ≤ ENNReal.ofReal (P * K₁) * eLpNorm zp 2 μprod := hM'
      _ = ENNReal.ofReal (P * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1)) *
          eLpNorm z 2 (volume.restrict Q) := by
        rw [hzNorm]
        rw [show P * K₁ = P * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1) by
          dsimp [K₁]
          ring]
  have hV : MemLp (gradient U) ⊤ μq := by
    simpa [GKEK.EssentiallyBoundedVectorOn, μq] using hUgrad
  have hpAE : ∀ᵐ p ∂μp, ‖p‖ ≤ P := by
    filter_upwards [ae_restrict_mem hQpMeas] with p hp
    exact hPbound p hp
  have hN := bc_moment_force_bound (μ := μq) (ν := μp) (gradient U) hV
    Gp hGPair ζ hζ2 γ ε hγ hε hε_le P K₁ K₂ hPnonneg hpAE
    hK₁_nonneg hK₂_nonneg hK₁ hK₂
  have hNbound : eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2))
      2 μq ≤ ENNReal.ofReal ((U₀ + γ * P) * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1) +
        γ * Z₂ * ℓ_p ^ (-(d : ℝ) / 2 - 2)) *
          eLpNorm G 2 (volume.restrict Q) := by
    have hN' : eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2))
        2 μq ≤ ENNReal.ofReal ((U₀ + γ * P) * K₁ + γ * K₂) *
          eLpNorm Gp 2 μprod := by
      simpa [N, ζj, U₀, μq, μp, μprod, Gp] using hN.2
    calc
      eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (N j q) ^ 2)) 2 μq ≤
          ENNReal.ofReal ((U₀ + γ * P) * K₁ + γ * K₂) *
            eLpNorm Gp 2 μprod := hN'
      _ = ENNReal.ofReal ((U₀ + γ * P) * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1) +
          γ * Z₂ * ℓ_p ^ (-(d : ℝ) / 2 - 2)) *
            eLpNorm G 2 (volume.restrict Q) := by
        rw [hGNorm]
        rw [show (U₀ + γ * P) * K₁ + γ * K₂ =
            (U₀ + γ * P) * Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1) +
              γ * Z₂ * ℓ_p ^ (-(d : ℝ) / 2 - 2) by
          dsimp [K₁, K₂]
          ring]
  have hS1 := bc_moment_source_bound (μ := μq) (ν := μp)
    (p := (1 : ℝ≥0∞)) (s := (⊤ : ℝ≥0∞)) rp hrPair ζ hζ1
      (Zinf * ℓ_p ^ (-(d : ℝ) - 1)) hKtop
  have hS1bound : eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2))
      1 μq ≤ ENNReal.ofReal (Zinf * ℓ_p ^ (-(d : ℝ) - 1)) *
        eLpNorm r 1 (volume.restrict Q) := by
    have hS1' : eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2))
        1 μq ≤ ENNReal.ofReal (Zinf * ℓ_p ^ (-(d : ℝ) - 1)) *
          eLpNorm rp 1 μprod := by
      simpa [S, ζj, rp, μp, μprod, μq] using hS1.2
    simpa [μq, hrNorm] using hS1'
  have hS2bound : MemLp r 2 (volume.restrict Q) →
      eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2)) 2 μq ≤
        ENNReal.ofReal (Z₁ * ℓ_p ^ (-(d : ℝ) / 2 - 1)) *
          eLpNorm r 2 (volume.restrict Q) := by
    intro hr2
    have hr2Pair : MemLp rp 2 μprod := by
      change MemLp (r ∘ fun y : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk y.1 y.2) 2 μprod
      exact hr2.comp_measurePreserving hMP
    have hS2 := bc_moment_source_bound (μ := μq) (ν := μp)
      (p := (2 : ℝ≥0∞)) (s := (2 : ℝ≥0∞)) rp hr2Pair ζ hζ1 K₁ hK₁
    have hS2' : eLpNorm (fun q => Real.sqrt (∑ j : Fin d, (S j q) ^ 2))
        2 μq ≤ ENNReal.ofReal K₁ * eLpNorm rp 2 μprod := by
      simpa [S, ζj, rp, μp, μprod, μq] using hS2.2
    have hr2Norm : eLpNorm rp 2 μprod = eLpNorm r 2 (volume.restrict Q) := by
      have h := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
        hr2.aestronglyMeasurable hMP
      simpa [rp, μprod, Function.comp_def] using h
    simpa [K₁, μq, hr2Norm] using hS2'
  exact ⟨hMbound, hNbound, hS1bound, hS2bound⟩

end GKEK.Internal.Wells
