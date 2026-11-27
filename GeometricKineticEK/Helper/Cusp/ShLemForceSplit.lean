/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqLongSplit
public import GeometricKineticEK.Helper.Cusp.ShEqTransSplit
public import GeometricKineticEK.Helper.Cusp.ShLemForceSplitAutomaticThermal

/-!
# Splitting the general cusp force conditions

Lemma (sh:lem:force-split), with. -/

@[expose] public section

open MeasureTheory Set Filter

namespace GKEK.Internal.Cusp

/-- Proves Lemma (sh:lem:force-split): the longitudinal and transverse ordered limits split into
their fixed and thermal criteria, and the two stated sufficient conditions imply the corresponding
thermal limits. -/
theorem cuspForceSplitCriteria {a₀ : ℝ} (f : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ f) (hnonneg : ∀ t, 0 ≤ f t) (hzero : f 0 = 0)
    (hsharp : Filter.Tendsto (fun t : ℝ => f t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (hc : CuspForceControls a₀ f (cuspProfileAction f))
    {δ₁ : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < hc.a₁) :
    (CuspOrderedLimitZero hc.a₁ (fun ε δ =>
      (f δ / cuspProfileAction f δ) *
        ∫ t in Ioc 0 δ,
          (hc.F t + hc.C_R * (ε ^ hc.b + hc.k t ^ hc.b)) / (ε + f t) ∂volume) ↔
      (Filter.Tendsto (fun δ =>
          (f δ / cuspProfileAction f δ) *
            ∫ t in Ioc 0 δ, (hc.F t + hc.C_R * hc.k t ^ hc.b) / f t ∂volume)
          (nhdsWithin 0 (Ioo 0 hc.a₁)) (nhds 0) ∧
        (∃ δ₀, 0 < δ₀ ∧ δ₀ ≤ hc.a₁ ∧ ∀ δ ∈ Ioo 0 δ₀,
          (∫⁻ t in Ioc 0 δ,
            ENNReal.ofReal ((hc.F t + hc.C_R * hc.k t ^ hc.b) / f t) ∂volume) < ⊤) ∧
        Filter.Tendsto (fun ε =>
          hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)
          (nhdsWithin 0 (Ioi 0)) (nhds 0))) ∧
    (CuspOrderedLimitZero hc.a₁ (fun ε δ =>
      ∫ t in Ioc 0 δ,
        (ε + hc.J t ^ 2) / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume) ↔
      ((∫⁻ t in Ioc 0 δ₁,
          ENNReal.ofReal (hc.J t ^ 2 / (Real.sqrt (f t) * hc.k t)) ∂volume) < ⊤ ∧
        Filter.Tendsto (fun ε =>
          ε * ∫ t in Ioc 0 δ₁, 1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)
          (nhdsWithin 0 (Ioi 0)) (nhds 0))) ∧
    (1 / 2 ≤ hc.b →
      Filter.Tendsto (fun ε =>
        hc.C_R * ε ^ hc.b * ∫ t in Ioc 0 δ₁, 1 / (ε + f t) ∂volume)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) ∧
    ((∃ c δ₀, 0 < c ∧ 0 < δ₀ ∧ δ₀ ≤ δ₁ ∧
        ∀ t ∈ Icc 0 δ₀, c * t ^ 2 ≤ hc.k t) →
      Filter.Tendsto (fun ε =>
        ε * ∫ t in Ioc 0 δ₁, 1 / (Real.sqrt (ε + f t) * (ε + hc.k t)) ∂volume)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) := by
  have hthermal := cuspAutomaticThermalConditions f hconvex hnonneg hzero hsharp hc hδ₁ hδ₁a
  exact ⟨
    cuspLongitudinalSplitCriterion f hconvex hnonneg hzero hsharp hc hδ₁ hδ₁a,
    cuspTransverseSplitCriterion f hconvex hnonneg hzero hsharp hc hδ₁ hδ₁a,
    hthermal.1, hthermal.2⟩

end GKEK.Internal.Cusp

end
