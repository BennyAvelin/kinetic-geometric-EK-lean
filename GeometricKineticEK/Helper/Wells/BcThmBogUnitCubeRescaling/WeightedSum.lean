/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Weighted sums converging in an `L²` seminorm
-/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GKEK.Internal.Wells

/-- A finite weighted sum of sequences converging to zero in `L²` also converges to zero (the unit
cube rescaling step in the proof of the Bogovskii right inverse on a cube; source context: ). -/
theorem bc_bog_tendsto_eLpNorm_weighted_sum {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] (μ : Measure α) (a : ι → ℝ) (f : ℕ → ι → α → ℝ)
    (hf : ∀ i, Tendsto (fun n => eLpNorm (f n i) 2 μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (fun x => ∑ i, a i * f n i x) 2 μ) atTop (𝓝 0) := by
  have hterm (i : ι) :
      Tendsto (fun n => ‖a i‖ₑ * eLpNorm (f n i) 2 μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (ENNReal.Tendsto.const_mul (hf i)
        (Or.inr (by simp)))
  have hsum :
      Tendsto (fun n => ∑ i, ‖a i‖ₑ * eLpNorm (f n i) 2 μ) atTop (𝓝 0) := by
    simpa [Finset.sum_apply, Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => hterm i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => by positivity)
  intro n
  change eLpNorm (fun x => ∑ i, a i * f n i x) 2 μ ≤
    ∑ i, ‖a i‖ₑ * eLpNorm (f n i) 2 μ
  calc
    eLpNorm (fun x => ∑ i, a i * f n i x) 2 μ =
        eLpNorm (∑ i, fun x => a i • f n i x) 2 μ := by
          congr 1
          funext x
          simp [smul_eq_mul]
    _ ≤ ∑ i, eLpNorm (fun x => a i • f n i x) 2 μ := by
      exact eLpNorm_sum_le (μ := μ) (p := (2 : ℝ≥0∞))
        (f := fun i x => a i • f n i x) (s := Finset.univ) (by norm_num)
    _ = ∑ i, ‖a i‖ₑ * eLpNorm (f n i) 2 μ := by
      apply Finset.sum_congr rfl
      intro i hi
      exact eLpNorm_const_smul (a i) (f n i) 2 μ

end GKEK.Internal.Wells
