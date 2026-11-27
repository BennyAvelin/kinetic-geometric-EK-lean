/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# L¹ bound for convolution against a signed Jordan measure
-/

@[expose] public noncomputable section

open MeasureTheory

namespace GKEK.Internal.Capacity

set_option linter.style.haveILetI false in
private theorem kineticGradientLimit_positiveConvolutionL1
    {d : ℕ} (μ : Measure (GKEK.Phase d))
    (hμ : μ Set.univ < ⊤)
    (k : GKEK.Phase d → ℝ) (hkc : Continuous k)
    (hks : HasCompactSupport k) (hkn : ∀ x, 0 ≤ k x)
    (hku : ∫ x, k x ∂volume = 1) :
    MemLp
        (MeasureTheory.convolution (fun _ : GKEK.Phase d => (1 : ℝ)) k
          (ContinuousLinearMap.mul ℝ ℝ) μ)
        1 volume ∧
      eLpNorm
          (MeasureTheory.convolution (fun _ : GKEK.Phase d => (1 : ℝ)) k
            (ContinuousLinearMap.mul ℝ ℝ) μ)
          1 volume = μ Set.univ := by
  letI instCapacityJordanConvolutionL1FiniteMeasure : IsFiniteMeasure μ := ⟨hμ⟩
  have hOne : Integrable (fun _ : GKEK.Phase d => (1 : ℝ)) μ := by
    exact integrable_const 1
  have hkint : Integrable k volume := hkc.integrable_of_hasCompactSupport hks
  let q : GKEK.Phase d → ℝ :=
    MeasureTheory.convolution (fun _ : GKEK.Phase d => (1 : ℝ)) k
      (ContinuousLinearMap.mul ℝ ℝ) μ
  have hconvprod : Integrable
      (fun p : GKEK.Phase d × GKEK.Phase d => (1 : ℝ) * k (p.1 - p.2))
      (volume.prod μ) := by
    simpa using hOne.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hkint
  have hqint : Integrable q volume := by
    change Integrable (fun x => ∫ y, (1 : ℝ) * k (x - y) ∂μ) volume
    exact hconvprod.integral_prod_left
  have hqnonneg : ∀ x, 0 ≤ q x := by
    intro x
    change 0 ≤ ∫ y, (1 : ℝ) * k (x - y) ∂μ
    simpa using (integral_nonneg fun y => hkn (x - y))
  have hqIntegral : ∫ x, q x ∂volume = ∫ y, (1 : ℝ) ∂μ := by
    change ∫ x, (MeasureTheory.convolution (fun _ : GKEK.Phase d => (1 : ℝ)) k
        (ContinuousLinearMap.mul ℝ ℝ) μ) x ∂volume = _
    rw [MeasureTheory.integral_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
      hOne hkint]
    simp [hku]
  have hnormIntegral : ∫ x, ‖q x‖ ∂volume = ∫ x, q x ∂volume := by
    apply integral_congr_ae
    filter_upwards with x
    exact Real.norm_of_nonneg (hqnonneg x)
  have hconstIntegral : (∫ y, (1 : ℝ) ∂μ) = (μ Set.univ).toReal := by
    simp [Measure.real_def]
  have hnorm : eLpNorm q 1 volume = μ Set.univ := by
    calc
      eLpNorm q 1 volume = ∫⁻ x, ‖q x‖ₑ ∂volume :=
        eLpNorm_one_eq_lintegral_eNorm hqint.aestronglyMeasurable
      _ = ENNReal.ofReal (∫ x, ‖q x‖ ∂volume) := by
        symm
        exact ofReal_integral_norm_eq_lintegral_eNorm hqint
      _ = ENNReal.ofReal (∫ x, q x ∂volume) := by rw [hnormIntegral]
      _ = μ Set.univ := by
        rw [hqIntegral, hconstIntegral]
        exact ENNReal.ofReal_toReal (ne_of_lt hμ)
  exact ⟨memLp_one_iff_integrable.mpr hqint, hnorm⟩

/-- The strong gradient limit step in the proof of Lemma (ca:lem:kinetic-energy), : convolution with
a nonnegative unit-mass kernel preserves the total mass of each finite Jordan part, yielding the
stated signed L¹ bound. -/
theorem kineticGradientLimit_jordanConvolutionL1 {d : ℕ}
    (ν : GKEK.SignedRadonMeasureOn (Set.univ : Set (GKEK.Phase d)))
    (hνpos : ν.positive Set.univ < ⊤) (hνneg : ν.negative Set.univ < ⊤)
    (k : GKEK.Phase d → ℝ) (hkc : Continuous k) (hks : HasCompactSupport k)
    (hkn : ∀ x, 0 ≤ k x) (hku : ∫ x, k x ∂volume = 1) :
    let r : GKEK.Phase d → ℝ := fun x =>
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x - y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x - y.1) ∂ν.negative)
    MemLp r 1 volume ∧
      eLpNorm r 1 volume ≤ ν.positive Set.univ + ν.negative Set.univ := by
  let μpos : Measure (GKEK.Phase d) := ν.positive.map Subtype.val
  let μneg : Measure (GKEK.Phase d) := ν.negative.map Subtype.val
  have hmassPos : μpos Set.univ = ν.positive Set.univ := by
    change (ν.positive.map Subtype.val) Set.univ = _
    rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ]
    simp
  have hmassNeg : μneg Set.univ = ν.negative Set.univ := by
    change (ν.negative.map Subtype.val) Set.univ = _
    rw [Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ]
    simp
  have hpos := kineticGradientLimit_positiveConvolutionL1 μpos
    (by rw [hmassPos]; exact hνpos) k hkc hks hkn hku
  have hneg := kineticGradientLimit_positiveConvolutionL1 μneg
    (by rw [hmassNeg]; exact hνneg) k hkc hks hkn hku
  let qpos : GKEK.Phase d → ℝ :=
    MeasureTheory.convolution (fun _ : GKEK.Phase d => (1 : ℝ)) k
      (ContinuousLinearMap.mul ℝ ℝ) μpos
  let qneg : GKEK.Phase d → ℝ :=
    MeasureTheory.convolution (fun _ : GKEK.Phase d => (1 : ℝ)) k
      (ContinuousLinearMap.mul ℝ ℝ) μneg
  have hposEq (x : GKEK.Phase d) :
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x - y.1) ∂ν.positive) = qpos x := by
    calc
      _ = ∫ y, k (x - y) ∂μpos := by
        symm
        exact integral_map continuous_subtype_val.measurable.aemeasurable (by fun_prop)
      _ = qpos x := by
        simp [qpos, convolution_def]
  have hnegEq (x : GKEK.Phase d) :
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x - y.1) ∂ν.negative) = qneg x := by
    calc
      _ = ∫ y, k (x - y) ∂μneg := by
        symm
        exact integral_map continuous_subtype_val.measurable.aemeasurable (by fun_prop)
      _ = qneg x := by
        simp [qneg, convolution_def]
  have hr :
      (fun x : GKEK.Phase d =>
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x - y.1) ∂ν.positive) -
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x - y.1) ∂ν.negative)) =
        qpos - qneg := by
    funext x
    rw [hposEq x, hnegEq x]
    rfl
  dsimp only
  rw [hr]
  constructor
  · exact hpos.1.sub hneg.1
  · calc
      eLpNorm (qpos - qneg) 1 volume ≤
          eLpNorm qpos 1 volume + eLpNorm qneg 1 volume :=
        eLpNorm_sub_le (by norm_num)
      _ = μpos Set.univ + μneg Set.univ := by rw [hpos.2, hneg.2]
      _ = ν.positive Set.univ + ν.negative Set.univ := by rw [hmassPos, hmassNeg]

end GKEK.Internal.Capacity
