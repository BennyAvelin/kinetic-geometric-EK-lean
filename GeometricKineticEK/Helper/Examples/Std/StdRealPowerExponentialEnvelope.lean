/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Uniform exponential envelope for real powers -/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Examples.Std

/-- The bound on a power times an exponential; used in the convex Gibbs moment estimate. -/
theorem realPowerExponentialEnvelope {ν b : ℝ} (hν : 0 ≤ ν) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 ≤ u →
      Real.rpow u ν * Real.exp (-b * u) ≤ C * Real.exp (-b * u / 2) := by
  let f : ℝ → ℝ := fun x => Real.rpow x ν * Real.exp (-(b / 2) * x)
  have hf_tendsto : Tendsto f atTop (𝓝 0) := by
    simpa [f] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ν (b / 2) (half_pos hb)
  have hf_eventually : ∀ᶠ x : ℝ in atTop, f x < 1 :=
    hf_tendsto.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨R₀, hR₀⟩ := (Filter.eventually_atTop.mp hf_eventually)
  let R : ℝ := max R₀ 1
  have hR₀R : R₀ ≤ R := le_max_left _ _
  have hRpos : 0 < R := by
    dsimp [R]
    positivity
  have htail : ∀ x : ℝ, R ≤ x → f x < 1 := by
    intro x hx
    exact hR₀ x (hR₀R.trans hx)
  have hf_cont : ContinuousOn f (Set.Icc 0 R) := by
    dsimp [f]
    exact ((Real.continuous_rpow_const hν).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn
  have hcompact : IsCompact (Set.Icc (0 : ℝ) R) := isCompact_Icc
  obtain ⟨B, hB⟩ := IsCompact.exists_bound_of_continuousOn hcompact hf_cont
  let C : ℝ := max B 1
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro u hu
    have hq : f u ≤ C := by
      by_cases huR : u ≤ R
      · have huIcc : u ∈ Set.Icc (0 : ℝ) R := ⟨hu, huR⟩
        have hnorm : ‖f u‖ ≤ B := hB u huIcc
        have hfu : f u ≤ B := (le_abs_self (f u)).trans (by simpa using hnorm)
        exact hfu.trans (le_max_left _ _)
      · have hRu : R ≤ u := le_of_not_ge huR
        exact (htail u hRu).le.trans (le_max_right _ _)
    calc
      Real.rpow u ν * Real.exp (-b * u) =
          Real.rpow u ν *
            (Real.exp (-(b / 2) * u) * Real.exp (-(b / 2) * u)) := by
        rw [← Real.exp_add]
        congr 2
        ring
      _ = (Real.rpow u ν * Real.exp (-(b / 2) * u)) * Real.exp (-(b / 2) * u) := by
        rw [← mul_assoc]
      _ ≤ C * Real.exp (-(b / 2) * u) :=
        mul_le_mul_of_nonneg_right hq (le_of_lt (Real.exp_pos _))
      _ = C * Real.exp (-b * u / 2) := by
        congr 2
        ring

end GKEK.Internal.Examples.Std
