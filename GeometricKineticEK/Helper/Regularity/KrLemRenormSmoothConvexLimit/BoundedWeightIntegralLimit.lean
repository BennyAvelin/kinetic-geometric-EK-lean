/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-! # Bounded weight integral limit

This helper passes products to the limit when their scalar weights are bounded and converge
almost everywhere, while the other factors converge in `L¹`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace GKEK.Internal.Regularity

/-- The smooth convex limit step in the proof of the renormalization lemma: bounded, almost
everywhere convergent scalar weights preserve convergence of the pairings against strongly
convergent `L¹` functions. -/
theorem tendsto_integral_mul_of_bounded_ae_of_tendsto_eLpNorm_one
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {c v : ℕ → X → ℝ} {c₀ v₀ : X → ℝ} {M : ℝ≥0}
    (hc : ∀ n, AEStronglyMeasurable (c n) μ)
    (hbound : ∀ n, ∀ᵐ x ∂μ, ‖c n x‖₊ ≤ M)
    (hcLim : ∀ᵐ x ∂μ, Tendsto (fun n => c n x) atTop (𝓝 (c₀ x)))
    (hv : ∀ n, Integrable (v n) μ) (hv₀ : Integrable v₀ μ)
    (hvLim : Tendsto (fun n => eLpNorm (v n - v₀) 1 μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, c n x * v n x ∂μ) atTop
      (𝓝 (∫ x, c₀ x * v₀ x ∂μ)) := by
  have hc₀ : AEStronglyMeasurable c₀ μ := aestronglyMeasurable_of_tendsto_ae atTop hc hcLim
  have hc₀bound : ∀ᵐ x ∂μ, ‖c₀ x‖₊ ≤ M := by
    filter_upwards [ae_all_iff.2 hbound, hcLim] with x hx hxLim
    exact le_of_tendsto' ((continuous_nnNorm.tendsto _).comp hxLim) hx
  have hcBound (n : ℕ) : ∀ᵐ x ∂μ, ‖c n x‖ ≤ (M : ℝ) := by
    filter_upwards [hbound n] with x hx
    exact_mod_cast hx
  have hc₀Bound : ∀ᵐ x ∂μ, ‖c₀ x‖ ≤ (M : ℝ) := by
    filter_upwards [hc₀bound] with x hx
    exact_mod_cast hx
  have hprod (n : ℕ) : Integrable (fun x => c n x * v n x) μ := by
    convert (hv n).bdd_smul (M : ℝ) (hc n) (hcBound n) using 1
  have hprod₀ : Integrable (fun x => c₀ x * v₀ x) μ := by
    convert hv₀.bdd_smul (M : ℝ) hc₀ hc₀Bound using 1
  have hvLim' : Tendsto (fun n => ∫⁻ x, ‖v n x - v₀ x‖ₑ ∂μ) atTop (𝓝 0) := by
    simpa only [eLpNorm_one_eq_lintegral_eNorm ((hv _).sub hv₀).aestronglyMeasurable,
      Pi.sub_apply] using hvLim
  have hprodLim : Tendsto
      (fun n => ∫⁻ x, ‖c n x * v n x - c₀ x * v₀ x‖ₑ ∂μ) atTop (𝓝 0) := by
    have h := TauCeti.tendsto_lintegral_enorm_smul_sub
      (ν := μ) (M := M) (c := c) (c₀ := c₀) (g := v) (g₀ := v₀)
      hc hv₀.aestronglyMeasurable hbound hcLim (ne_of_lt hv₀.hasFiniteIntegral) hvLim'
    simpa only [smul_eq_mul] using h
  exact tendsto_integral_of_L1 (fun x => c₀ x * v₀ x) hprod₀.aestronglyMeasurable
    (Eventually.of_forall hprod) hprodLim

end GKEK.Internal.Regularity
