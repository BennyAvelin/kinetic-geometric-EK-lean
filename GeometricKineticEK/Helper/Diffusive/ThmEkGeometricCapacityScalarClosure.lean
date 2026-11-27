/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Scalar closure of the asymptotic capacity ratio

The scalar closure step in the proof of Theorem (thm:ek-geometric-capacity). For
`t_ε = √(c_ε / K_ε)` the absorbed cancellation inequality `(t_ε - 1)² ≤ ρ_ε (1 + t_ε)` with
`ρ_ε → 0` forces `t_ε → 1`, hence `c_ε / K_ε → 1`. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Filter Topology

/-- The quadratic inequality `u² ≤ ρ (2 + u)` bounds `u²` by `4 |ρ| + ρ²`. -/
private lemma scalarClosure_sq_le (u ρ : ℝ) (h : u ^ 2 ≤ ρ * (2 + u)) :
    u ^ 2 ≤ 4 * |ρ| + ρ ^ 2 := by
  have h1 : ρ ≤ |ρ| := le_abs_self ρ
  nlinarith [sq_nonneg (u - ρ)]

/-- The scalar closure step in the proof of Theorem (thm:ek-geometric-capacity): if
`(√(c_ε/K_ε) - 1)² ≤ ρ_ε (1 + √(c_ε/K_ε))` eventually as `ε ↓ 0`, with `ρ_ε → 0` and `c_ε`, `K_ε`
eventually positive, then `√(c_ε/K_ε) → 1` and `c_ε / K_ε → 1`. -/
theorem scalarClosure (c K ρ : ℝ → ℝ) (hK : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < K ε)
    (hc : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c ε) (hρ : Tendsto ρ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Real.sqrt (c ε / K ε) - 1) ^ 2 ≤ ρ ε * (1 + Real.sqrt (c ε / K ε))) :
    Tendsto (fun ε => Real.sqrt (c ε / K ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      Tendsto (fun ε => c ε / K ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hbound : Tendsto (fun ε => 4 * |ρ ε| + ρ ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := ((hρ.abs.const_mul 4).add (hρ.pow 2))
    simpa using h
  have hsq : Tendsto (fun ε => (Real.sqrt (c ε / K ε) - 1) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun ε => sq_nonneg _) ?_ hbound
    filter_upwards [hineq] with ε hε
    exact scalarClosure_sq_le _ _ (by linarith)
  have habs : Tendsto (fun ε => |Real.sqrt (c ε / K ε) - 1|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using h
  have h1 : Tendsto (fun ε => Real.sqrt (c ε / K ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
    simpa using tendsto_sub_nhds_zero_iff.mp h
  refine ⟨h1, ?_⟩
  have h2 : Tendsto (fun ε => Real.sqrt (c ε / K ε) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using h1.pow 2
  refine h2.congr' ?_
  filter_upwards [hK, hc] with ε hKε hcε
  exact Real.sq_sqrt (div_pos hcε hKε).le

end GKEK.Internal.Diffusive
