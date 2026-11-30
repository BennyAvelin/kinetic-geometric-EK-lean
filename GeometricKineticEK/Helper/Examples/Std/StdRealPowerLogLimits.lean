/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Power and logarithm limits at zero
-/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Examples.Std

/-- For every positive real exponent, the power and its first two logarithmic weights vanish as the
argument approaches zero from above, while the reciprocal logarithm diverges. -/
theorem realPowerLogLimits {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => Real.rpow ε a) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => Real.rpow ε a * Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
        Tendsto (fun ε : ℝ => Real.rpow ε a * (Real.log (1 / ε)) ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
          Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
  have hpow : Tendsto (fun ε : ℝ => Real.rpow ε a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcont := Real.continuousAt_rpow_const 0 a (Or.inr ha.le)
    have hzero : Real.rpow 0 a = 0 := Real.zero_rpow (ne_of_gt ha)
    have hcont' :
        ContinuousWithinAt (fun ε : ℝ => Real.rpow ε a) (Set.Ioi (0 : ℝ)) 0 :=
      hcont.continuousWithinAt
    simpa only [hzero] using hcont'.tendsto
  have hlog :
      Tendsto (fun ε : ℝ => Real.rpow ε a * Real.log (1 / ε))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => -(Real.log ε * Real.rpow ε a))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.rpow_eq_pow, neg_zero] using
        (tendsto_log_mul_rpow_nhdsGT_zero ha).neg
    apply (tendsto_congr' ?_).mpr h
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := by simpa using hε
    simp only [one_div, Real.log_inv]
    ring
  have hhalf : 0 < a / 2 := by linarith
  have hloghalf := tendsto_log_mul_rpow_nhdsGT_zero hhalf
  have hlogsquare :
      Tendsto
        (fun ε : ℝ =>
          (Real.log ε * Real.rpow ε (a / 2)) * (Real.log ε * Real.rpow ε (a / 2)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.rpow_eq_pow, mul_zero] using hloghalf.mul hloghalf
  have hlog2 :
      Tendsto (fun ε : ℝ => Real.rpow ε a * (Real.log (1 / ε)) ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    apply (tendsto_congr' ?_).mpr hlogsquare
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := by simpa using hε
    simp only [one_div, Real.log_inv]
    have hsplit : Real.rpow ε a = Real.rpow ε (a / 2) * Real.rpow ε (a / 2) := by
      calc
        Real.rpow ε a = Real.rpow ε (a / 2 + a / 2) := by congr 1; ring
        _ = Real.rpow ε (a / 2) * Real.rpow ε (a / 2) :=
          Real.rpow_add hε (a / 2) (a / 2)
    rw [hsplit]
    ring
  have hinv : Tendsto (fun ε : ℝ => (1 / ε : ℝ)) (𝓝[>] (0 : ℝ)) atTop := by
    apply (tendsto_congr' ?_).mpr tendsto_inv_nhdsGT_zero
    filter_upwards [] with ε
    exact one_div ε
  have hdiverge :
      Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
    apply (tendsto_congr' ?_).mpr (Real.tendsto_log_atTop.comp hinv)
    filter_upwards [] with ε
    rfl
  exact ⟨hpow, hlog, hlog2, hdiverge⟩

end GKEK.Internal.Examples.Std
