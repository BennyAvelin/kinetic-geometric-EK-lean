/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Integrability of compact continuous-map slices
-/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Cauchy

/-- The time representative step in the proof of the mollified equation through the initial time.
Evaluation measurability and an integrable uniform bound imply Bochner integrability of the compact
continuous-map-valued slice. -/
theorem lionsIntegrable_continuousMap_of_eval {K : Type*} [MetricSpace K] [CompactSpace K]
    [Nonempty K] (F : ℝ → ContinuousMap K ℝ) (hEval : ∀ x : K, Measurable (fun t => F t x))
    (M : ℝ → ℝ) (hM : Integrable M volume)
    (hBound : ∀ᵐ t ∂volume, ∀ x : K, ‖F t x‖ ≤ M t) : Integrable F volume := by
  classical
  let ev : ContinuousMap K ℝ → ℕ → ℝ := fun f n => f (TopologicalSpace.denseSeq K n)
  have hevCont : Continuous ev := continuous_pi fun n => continuous_eval_const _
  have hevInj : Function.Injective ev := by
    intro f g hfg
    apply ContinuousMap.ext
    have hfun : (f : K → ℝ) ∘ TopologicalSpace.denseSeq K =
        (g : K → ℝ) ∘ TopologicalSpace.denseSeq K := hfg
    exact congrFun (DenseRange.equalizer (TopologicalSpace.denseRange_denseSeq K)
      f.continuous g.continuous hfun)
  have hev : MeasurableEmbedding ev := hevCont.measurableEmbedding hevInj
  have hEvalDense : ∀ n : ℕ, Measurable (fun t : ℝ => ev (F t) n) := by
    intro n
    simpa [ev] using hEval (TopologicalSpace.denseSeq K n)
  have hEvalPi : Measurable (ev ∘ F) := Measurable.of_eval hEvalDense
  have hF : Measurable F := hev.measurable_comp_iff.mp (by
    simpa [Function.comp_def] using hEvalPi)
  have hFae : AEStronglyMeasurable F volume := hF.aestronglyMeasurable
  apply hM.mono' hFae
  filter_upwards [hBound] with t ht
  exact (ContinuousMap.norm_le_of_nonempty (F t)).2 ht

end GKEK.Internal.Cauchy
