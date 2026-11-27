/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.CumulativeLimit
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-! # Full-strip limits of time-prefix integrals -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule); continuity of the time-prefix
primitives used in the chain-rule limit passage (with the cumulative-limit argument). -/
private theorem kineticLocalChainRulePrefixContinuousOn {X : Type*}
    [MeasurableSpace X] (ν : Measure X) [SFinite ν] (T : ℝ) (hT : 0 ≤ T)
    (F : ℝ × X → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod ν)) :
    ContinuousOn
      (fun t => ∫ a in Ioo 0 t, ∫ x, F (a, x) ∂ν ∂volume)
      (Icc 0 T) := by
  let g : ℝ → ℝ := fun a => ∫ x, F (a, x) ∂ν
  have hg : Integrable g (volume.restrict (Ioo 0 T)) := by
    exact hF.integral_prod_left
  have hgcont : ContinuousOn (fun t => ∫ a in (0 : ℝ)..t, g a ∂volume) (Icc 0 T) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (μ := volume) (f := g) (a := 0) (b := T) (t₀ := 0) hg
      ⟨le_rfl, hT⟩
  apply hgcont.congr
  intro t ht
  dsimp [g]
  rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo]

/-- A step in the proof of equation (ca:eq:kinetic-local-chain-rule); this gives eventual
continuity, limit continuity, and pointwise prefix convergence for the full strip. -/
theorem kineticLocalChainRuleFullStripPrefixLimit {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (T : ℝ) (hT : 0 ≤ T)
    (F : ℝ × X → ℝ) (Fₙ : ℕ → ℝ × X → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod ν))
    (hL1 : Tendsto
      (fun n => eLpNorm (Fₙ n - F) 1 ((volume.restrict (Ioo 0 T)).prod ν))
      atTop (𝓝 0)) :
    (∀ᶠ n in atTop,
      ContinuousOn
        (fun t => ∫ a in Ioo 0 t, ∫ x, Fₙ n (a, x) ∂ν ∂volume)
        (Icc 0 T)) ∧
    ContinuousOn
      (fun t => ∫ a in Ioo 0 t, ∫ x, F (a, x) ∂ν ∂volume)
      (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T,
      Tendsto
        (fun n => ∫ a in Ioo 0 t, ∫ x, Fₙ n (a, x) ∂ν ∂volume)
        atTop
        (𝓝 (∫ a in Ioo 0 t, ∫ x, F (a, x) ∂ν ∂volume)) := by
  let μ : Measure (ℝ × X) := (volume.restrict (Ioo 0 T)).prod ν
  have hsmall : ∀ᶠ n in atTop, eLpNorm (Fₙ n - F) 1 μ < 1 := by
    simpa [μ] using
      hL1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hDiffMem : ∀ᶠ n in atTop, MemLp (Fₙ n - F) 1 μ := by
    filter_upwards [hsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hFnInt : ∀ᶠ n in atTop, Integrable (Fₙ n) μ := by
    filter_upwards [hDiffMem] with n hn
    have hDiffInt : Integrable (Fₙ n - F) μ :=
      memLp_one_iff_integrable.mp hn
    change Integrable F μ at hF
    simpa only [sub_add_cancel] using hDiffInt.add hF
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hFnInt] with n hn
    exact kineticLocalChainRulePrefixContinuousOn ν T hT (Fₙ n) hn
  · exact kineticLocalChainRulePrefixContinuousOn ν T hT F hF
  · intro t ht
    exact lionsLocalChainCumulativeLimit ν T t ht.2 F Fₙ hF hL1

end GKEK.Internal.Cauchy
