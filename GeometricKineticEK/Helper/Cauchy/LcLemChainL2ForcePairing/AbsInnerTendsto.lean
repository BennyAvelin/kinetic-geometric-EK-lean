/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.Defs

/-!
# Convergence of absolute force pairings
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Cauchy

private theorem lionsForcePairingAbsInnerBound
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α}
    (F Q : α → E) (hF : MemLp F 2 μ) (hQ : MemLp Q 2 μ) :
    Integrable (fun x => |inner ℝ (F x) (Q x)|) μ ∧
      ∫ x, |inner ℝ (F x) (Q x)| ∂μ ≤
        (eLpNorm F 2 μ).toReal * (eLpNorm Q 2 μ).toReal := by
  have hinner : AEStronglyMeasurable (fun x => inner ℝ (F x) (Q x)) μ :=
    hF.aestronglyMeasurable.inner hQ.aestronglyMeasurable
  have habs : AEStronglyMeasurable (fun x => |inner ℝ (F x) (Q x)|) μ := by
    simpa only [Real.norm_eq_abs] using hinner.norm
  have hprodMem : MemLp (fun x => ‖F x‖ * ‖Q x‖) 1 μ :=
    hF.norm.mul hQ.norm (hpqr := by
      refine ⟨?_⟩
      rw [ENNReal.inv_two_add_inv_two]
      norm_num)
  have hprod : Integrable (fun x => ‖F x‖ * ‖Q x‖) μ :=
    memLp_one_iff_integrable.mp hprodMem
  have hpoint : ∀ᵐ x ∂μ, |inner ℝ (F x) (Q x)| ≤ ‖F x‖ * ‖Q x‖ := by
    filter_upwards with x
    exact abs_real_inner_le_norm (F x) (Q x)
  have hpointNorm : ∀ᵐ x ∂μ,
      ‖|inner ℝ (F x) (Q x)|‖ ≤ ‖F x‖ * ‖Q x‖ := by
    filter_upwards [hpoint] with x hx
    simpa only [Real.norm_eq_abs, abs_abs] using hx
  have habsInt : Integrable (fun x => |inner ℝ (F x) (Q x)|) μ :=
    hprod.mono' habs hpointNorm
  have hholder := integral_mul_norm_le_Lp_mul_Lq
    (p := 2) (q := 2) Real.HolderConjugate.two_two
      (by simpa using hF) (by simpa using hQ)
  have hnorm (f : α → E) (hf : MemLp f 2 μ) :
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ ((1 / 2 : ℝ)) =
        (eLpNorm f 2 μ).toReal := by
    rw [toReal_eLpNorm]
    symm
    simpa using lpNorm_eq_integral_norm_rpow_toReal (f := f) (p := (2 : ℝ≥0∞))
      (by norm_num) (by norm_num) hf.aestronglyMeasurable
  rw [hnorm F hF, hnorm Q hQ] at hholder
  refine ⟨habsInt, ?_⟩
  exact (integral_mono_ae habsInt hprod hpoint).trans hholder

private theorem lionsForcePairingAbsInnerTendsto_of_memLp
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α}
    (F Q : ℕ → α → E) (B : ℝ)
    (hFmem : ∀ᶠ n in atTop, MemLp (F n) 2 μ)
    (hQmem : ∀ᶠ n in atTop, MemLp (Q n) 2 μ)
    (hFnorm : Tendsto (fun n => (eLpNorm (F n) 2 μ).toReal) atTop (𝓝 0))
    (hQbound : ∀ᶠ n in atTop, (eLpNorm (Q n) 2 μ).toReal ≤ B) :
    (∀ᶠ n in atTop, Integrable
      (fun x => |inner ℝ (F n x) (Q n x)|) μ) ∧
      Tendsto (fun n => ∫ x, |inner ℝ (F n x) (Q n x)| ∂μ)
        atTop (𝓝 0) := by
  have hInt : ∀ᶠ n in atTop, Integrable
      (fun x => |inner ℝ (F n x) (Q n x)|) μ := by
    filter_upwards [hFmem, hQmem] with n hF hQ
    exact (lionsForcePairingAbsInnerBound (F n) (Q n) hF hQ).1
  have hupper : Tendsto
      (fun n => (eLpNorm (F n) 2 μ).toReal * B) atTop (𝓝 0) := by
    simpa using hFnorm.mul_const B
  have hIne : ∀ᶠ n in atTop,
      0 ≤ ∫ x, |inner ℝ (F n x) (Q n x)| ∂μ ∧
      (∫ x, |inner ℝ (F n x) (Q n x)| ∂μ) ≤
        (eLpNorm (F n) 2 μ).toReal * B := by
    filter_upwards [hFmem, hQmem, hQbound] with n hF hQ hQb
    have hpair := lionsForcePairingAbsInnerBound (F n) (Q n) hF hQ
    refine ⟨integral_nonneg (fun x => abs_nonneg _), ?_⟩
    exact hpair.2.trans (mul_le_mul_of_nonneg_left hQb ENNReal.toReal_nonneg)
  have hconv := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hupper
    (hIne.mono fun n hn => hn.1)
    (hIne.mono fun n hn => hn.2)
  exact ⟨hInt, hconv⟩

/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class;
the absolute pairing estimate used in Step 3 of the chain-rule proof. -/
theorem lionsForcePairingAbsInnerTendsto
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure α}
    (F Q : ℕ → α → E) (B : ℝ)
    (hFmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (F n) μ)
    (hFnorm : Tendsto (fun n => eLpNorm (fun x => ‖F n x‖) 2 μ) atTop (𝓝 0))
    (hQmem : ∀ᶠ n in atTop, MemLp (Q n) 2 μ)
    (hQbound : ∀ᶠ n in atTop, (eLpNorm (Q n) 2 μ).toReal ≤ B) :
    (∀ᶠ n in atTop, Integrable
      (fun x => |inner ℝ (F n x) (Q n x)|) μ) ∧
      Tendsto (fun n => ∫ x, |inner ℝ (F n x) (Q n x)| ∂μ)
        atTop (𝓝 0) := by
  have hFmem : ∀ᶠ n in atTop, MemLp (F n) 2 μ := by
    filter_upwards [hFmeas,
      hFnorm.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))]
      with n hFm hFn
    have hfinite : eLpNorm (fun x => ‖F n x‖) 2 μ < ∞ :=
      lt_trans hFn (by norm_num)
    rw [eLpNorm_norm (F n) hFm] at hfinite
    exact memLp_iff.mpr hfinite
  have hFtoReal : Tendsto
      (fun n => (eLpNorm (F n) 2 μ).toReal) atTop (𝓝 0) := by
    have hbase := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hFnorm
    have hEq : (fun n => (eLpNorm (fun x => ‖F n x‖) 2 μ).toReal) =ᶠ[atTop]
        (fun n => (eLpNorm (F n) 2 μ).toReal) := by
      filter_upwards [hFmeas] with n hFm
      exact congrArg ENNReal.toReal (eLpNorm_norm (F n) hFm)
    exact Tendsto.congr' hEq hbase
  exact lionsForcePairingAbsInnerTendsto_of_memLp F Q B hFmem hQmem hFtoReal hQbound

end GKEK.Internal.Cauchy
