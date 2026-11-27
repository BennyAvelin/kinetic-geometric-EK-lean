/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Weighted nonlinear pairing limit -/

@[expose] public noncomputable section

open MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal NNReal

-- The finite measure instances below are derived locally from measure domination.
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem localChainNonlinearLimit_lipschitzOnRange {β : ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β) (M : ℝ) :
    ∃ L : ℝ≥0, LipschitzOnWith L β (Icc (-max M 0) (max M 0)) := by
  let R : ℝ := max M 0
  obtain ⟨B, hB⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
    hβ.continuous_deriv_one.continuousOn
  let L : ℝ≥0 := ⟨max B 0, le_max_right _ _⟩
  have hderiv : ∀ x ∈ Icc (-R) R, ‖deriv β x‖₊ ≤ L := by
    intro x hx
    apply NNReal.coe_le_coe.mp
    exact (hB x hx).trans (le_max_left _ _)
  refine ⟨L, (convex_Icc _ _).lipschitzOnWith_of_nnNorm_deriv_le ?_ hderiv⟩
  intro x hx
  exact (hβ.differentiable (by norm_num)).differentiableAt

/-- The weighted pairing is continuous under the dominated strong `L²` convergence used in the
nonlinear limit step in the proof of Lemma (ca:lem:local-chain-rule). -/
theorem localChainNonlinearLimit_weightedPairing {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsFiniteMeasure μ] (C : NNReal)
    (hν : ν ≤ (C : ℝ≥0∞) • μ) (u : α → ℝ) (v : ℕ → α → ℝ) (a : α → ℝ)
    (ha : MemLp a 2 ν) (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (M : ℝ)
    (hu : AEStronglyMeasurable u μ) (huBound : ∀ᵐ x ∂μ, ‖u x‖ ≤ M)
    (hvBound : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, ‖v n x‖ ≤ M)
    (hconv : Tendsto (fun n => eLpNorm (v n - u) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, β (v n x) * a x ∂ν) atTop
      (𝓝 (∫ x, β (u x) * a x ∂ν)) := by
  let R : ℝ := max M 0
  obtain ⟨L, hLip⟩ := localChainNonlinearLimit_lipschitzOnRange hβ M
  obtain ⟨Bβ, hBβ⟩ :=
    (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn hβ.continuous.continuousOn
  have hνfinite : IsFiniteMeasure ν := by
    letI instCauchyLocalChainWeightedPairingFiniteScale :
        IsFiniteMeasure ((C : ℝ≥0∞) • μ) := Measure.smul_finite μ (by simp)
    exact isFiniteMeasure_of_le ((C : ℝ≥0∞) • μ) hν
  letI instCauchyLocalChainWeightedPairingFiniteNu : IsFiniteMeasure ν := hνfinite
  have hνac : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hν
  have huν : AEStronglyMeasurable u ν := hu.mono_ac hνac
  have huBoundν : ∀ᵐ x ∂ν, ‖u x‖ ≤ M := hνac.ae_le huBound
  have hvBoundν : ∀ᶠ n in atTop, ∀ᵐ x ∂ν, ‖v n x‖ ≤ M := by
    filter_upwards [hvBound] with n hn
    exact hνac.ae_le hn
  have hsmall : ∀ᶠ n in atTop, eLpNorm (v n - u) 2 μ < 1 :=
    hconv.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hdiffMemμ : ∀ᶠ n in atTop, MemLp (v n - u) 2 μ := by
    filter_upwards [hsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hdiffMemν : ∀ᶠ n in atTop, MemLp (v n - u) 2 ν := by
    filter_upwards [hdiffMemμ] with n hn
    exact hn.of_measure_le_smul (by simp) hν
  have hbetaUMeas : AEStronglyMeasurable (fun x => β (u x)) ν :=
    hβ.continuous.comp_aestronglyMeasurable huν
  have hbetaUBound : ∀ᵐ x ∂ν, ‖β (u x)‖ ≤ Bβ := by
    filter_upwards [huBoundν] with x hx
    apply hBβ (u x)
    have habs : |u x| ≤ R := by
      rw [← Real.norm_eq_abs]
      exact hx.trans (le_max_left M 0)
    exact abs_le.mp habs
  have hbetaUMemTop : MemLp (fun x => β (u x)) (∞ : ℝ≥0∞) ν :=
    memLp_top_of_bound hbetaUMeas Bβ hbetaUBound
  have hbetaUMemTwo : MemLp (fun x => β (u x)) 2 ν :=
    hbetaUMemTop.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ (∞ : ℝ≥0∞))
  have hAfinite :
      ((L : ℝ≥0∞) * (C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal) ≠ (∞ : ℝ≥0∞) := by
    apply ne_of_lt
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (by simp))
  let A : ℝ≥0∞ := (L : ℝ≥0∞) * (C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal
  have hupper : Tendsto (fun n => A * eLpNorm (v n - u) 2 μ) atTop (𝓝 0) := by
    simpa [A] using ENNReal.Tendsto.const_mul hconv (Or.inr hAfinite)
  let b : ℕ → α → ℝ := fun n x => β (v n x) - β (u x)
  have hbNormBound : ∀ᶠ n in atTop,
      eLpNorm (b n) 2 ν ≤ A * eLpNorm (v n - u) 2 μ := by
    filter_upwards [hdiffMemν, hvBoundν] with n hdiff hvbound
    have hvn : AEStronglyMeasurable (v n) ν := by
      have hsum := hdiff.aestronglyMeasurable.add huν
      simpa only [Pi.sub_apply, sub_add_cancel] using hsum
    have hbn : AEStronglyMeasurable (b n) ν :=
      (hβ.continuous.comp_aestronglyMeasurable hvn).sub hbetaUMeas
    have hpoint : ∀ᵐ x ∂ν, ‖b n x‖ ≤ (L : ℝ) * ‖v n x - u x‖ := by
      filter_upwards [huBoundν, hvbound] with x huB hvB
      have huIcc : u x ∈ Icc (-R) R := by
        rw [mem_Icc]
        exact abs_le.mp (by rw [← Real.norm_eq_abs]; exact huB.trans (le_max_left M 0))
      have hvIcc : v n x ∈ Icc (-R) R := by
        rw [mem_Icc]
        exact abs_le.mp (by rw [← Real.norm_eq_abs]; exact hvB.trans (le_max_left M 0))
      have hdist := hLip.dist_le_mul (v n x) hvIcc (u x) huIcc
      simpa [b, Real.dist_eq, Real.norm_eq_abs] using hdist
    have hlocal := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hbn hpoint 2
    calc
      eLpNorm (b n) 2 ν ≤ (L : ℝ≥0∞) • eLpNorm (v n - u) 2 ν := by
        change eLpNorm (b n) 2 ν ≤ (L : ℝ≥0∞) •
          eLpNorm (fun x => v n x - u x) 2 ν
        simpa using hlocal
      _ ≤ (L : ℝ≥0∞) •
          ((C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal • eLpNorm (v n - u) 2 μ) := by
        gcongr
        exact eLpNorm_le_of_measure_le_smul hν
      _ = A * eLpNorm (v n - u) 2 μ := by
        change (L : ℝ≥0∞) *
          ((C : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal *
            eLpNorm (v n - u) 2 μ) = _
        simp [A, mul_assoc]
  have hbMem : ∀ᶠ n in atTop, MemLp (b n) 2 ν := by
    filter_upwards [hbNormBound, hdiffMemμ] with n hbound hdiff
    rw [memLp_iff]
    exact lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (Ne.lt_top hAfinite) hdiff.eLpNorm_lt_top)
  have hbConv : Tendsto (fun n => eLpNorm (b n) 2 ν) atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => bot_le) hbNormBound
  have hprodConv :
      Tendsto (fun n => eLpNorm (b n) 2 ν * eLpNorm a 2 ν) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hbConv (Or.inr ha.eLpNorm_ne_top)
  have hFint : ∀ᶠ n in atTop, Integrable (fun x => β (v n x) * a x) ν := by
    filter_upwards [hbMem] with n hbetaDiff
    have hbetaV : MemLp (fun x => β (v n x)) 2 ν := by
      have hadd := hbetaDiff.add hbetaUMemTwo
      convert hadd using 1
      ext x
      simp [b]
    exact (memLp_one_iff_integrable.mp (hbetaV.mul ha))
  have hpairDiff : ∀ᶠ n in atTop,
      eLpNorm ((fun x => β (v n x) * a x) - (fun x => β (u x) * a x)) 1 ν ≤
        eLpNorm (b n) 2 ν * eLpNorm a 2 ν := by
    filter_upwards [hbMem, hdiffMemν] with n hbnMem hdiff
    have hvn : AEStronglyMeasurable (v n) ν := by
      have hsum := hdiff.aestronglyMeasurable.add huν
      simpa only [Pi.sub_apply, sub_add_cancel] using hsum
    have hmul := eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm
      (p := 2) (q := 2) (r := 1) (· * ·) 1 continuous_mul
      hbnMem.aestronglyMeasurable ha.aestronglyMeasurable
      (ae_of_all ν fun x => by simp [norm_mul])
    calc
      eLpNorm ((fun x => β (v n x) * a x) - (fun x => β (u x) * a x)) 1 ν =
          eLpNorm (fun x => b n x * a x) 1 ν := by
        congr 1
        funext x
        simp [b]
        ring
      _ ≤ (1 : ℝ≥0∞) * eLpNorm (b n) 2 ν * eLpNorm a 2 ν := hmul
      _ = eLpNorm (b n) 2 ν * eLpNorm a 2 ν := by simp
  have hL1Conv : Tendsto
      (fun n => eLpNorm ((fun x => β (v n x) * a x) - (fun x => β (u x) * a x)) 1 ν)
      atTop (𝓝 0) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprodConv
      (Eventually.of_forall fun _ => bot_le) hpairDiff
  exact tendsto_integral_of_L1' (f := fun x => β (u x) * a x) (F := fun n x => β (v n x) * a x)
    hFint hL1Conv

end GKEK.Internal.Cauchy
