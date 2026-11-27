/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqLocalChain.IntegralLimit
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Cumulative limits on time prefixes -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- A step in the proof of the localized initial-value chain rule; this is the prefix limit passage.
-/
theorem lionsLocalChainCumulativeLimit {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν] (T t : ℝ) (ht : t ≤ T)
    (F : ℝ × X → ℝ) (Fₙ : ℕ → ℝ × X → ℝ)
    (hF : Integrable F ((volume.restrict (Ioo 0 T)).prod ν))
    (hL1 : Tendsto
      (fun n => eLpNorm (Fₙ n - F) 1 ((volume.restrict (Ioo 0 T)).prod ν))
      atTop (𝓝 0)) :
    Tendsto
      (fun n => ∫ s in Ioo 0 t, ∫ x, Fₙ n (s, x) ∂ν ∂volume)
      atTop
      (𝓝 (∫ s in Ioo 0 t, ∫ x, F (s, x) ∂ν ∂volume)) := by
  let μsub : Measure (ℝ × X) := (volume.restrict (Ioo 0 t)).prod ν
  let μfull : Measure (ℝ × X) := (volume.restrict (Ioo 0 T)).prod ν
  have htime : Ioo 0 t ⊆ Ioo 0 T := by
    intro s hs
    exact ⟨hs.1, hs.2.trans_le ht⟩
  have hμsub : μsub ≤ μfull := by
    dsimp [μsub, μfull]
    exact Measure.prod_mono (Measure.restrict_mono_set volume htime) le_rfl
  have hFsub : Integrable F μsub := hF.mono_measure hμsub
  have hL1sub : Tendsto (fun n => eLpNorm (Fₙ n - F) 1 μsub) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => by positivity) ?_
    intro n
    exact eLpNorm_mono_measure _ hμsub
  have hsmall : ∀ᶠ n in atTop, eLpNorm (Fₙ n - F) 1 μsub < 1 :=
    hL1sub.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  have hDiffMem : ∀ᶠ n in atTop, MemLp (Fₙ n - F) 1 μsub := by
    filter_upwards [hsmall] with n hn
    rw [memLp_iff]
    exact hn.trans ENNReal.one_lt_top
  have hFnInt : ∀ᶠ n in atTop, Integrable (Fₙ n) μsub := by
    filter_upwards [hDiffMem] with n hn
    simpa only [sub_add_cancel] using (memLp_one_iff_integrable.mp hn).add hFsub
  have hProdLimit : Tendsto (fun n => ∫ z, Fₙ n z ∂μsub) atTop
      (𝓝 (∫ z, F z ∂μsub)) :=
    lionsLocalChainIntegralLimit μsub F Fₙ hFsub hL1sub
  have hPrefixEq : (fun n => ∫ s in Ioo 0 t, ∫ x, Fₙ n (s, x) ∂ν ∂volume) =ᶠ[atTop]
      (fun n => ∫ z, Fₙ n z ∂μsub) := by
    filter_upwards [hFnInt] with n hn
    have hprod := MeasureTheory.integral_prod (Fₙ n) hn
    simpa [μsub] using hprod.symm
  have hLimitEq : (∫ s in Ioo 0 t, ∫ x, F (s, x) ∂ν ∂volume) =
      ∫ z, F z ∂μsub := by
    have hprod := MeasureTheory.integral_prod F hFsub
    simpa [μsub] using hprod.symm
  simpa only [hLimitEq] using hProdLimit.congr' hPrefixEq.symm

end GKEK.Internal.Cauchy
