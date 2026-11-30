/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Basic.ENNReal.Basic

/-! # Uniform transfer of a center asymptotic -/

@[expose] public section

open Filter Topology Asymptotics
open scoped ENNReal

set_option linter.style.longLine false

namespace GKEK.Internal.Examples.WellMass

/-- Remark (rem:ek-uniform): transfer the relative estimate on `V` and the asymptotic at `xa` to a
uniform asymptotic on `V`. -/
theorem remEkUniform {X : Type*} (B V : Set X) (hVB : V ⊆ Bᶜ) (xa : X)
    (T : ℝ → X → ℝ≥0∞) (F : ℝ → ℝ)
    (hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V, T ε x < ∞)
    (hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (T ε xa).toReal)
    (hrelative : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V,
      |(T ε x).toReal / (T ε xa).toReal - 1| ≤ η)
    (hcenter : (fun ε => (T ε xa).toReal) ~[𝓝[>] (0 : ℝ)] F) :
    ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V,
      |(T ε x).toReal / F ε - 1| ≤ η := by
  have _hVB := hVB
  have _hfinite := hfinite
  have hcenterPos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < F ε :=
    hcenter.symm.eventually_pos hpositive
  have hcenterNe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), F ε ≠ 0 :=
    hcenterPos.mono fun ε hε => ne_of_gt hε
  have hratio : Tendsto (fun ε => (T ε xa).toReal / F ε)
      (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hcenterNe).mp hcenter
  intro η hη
  let δ : ℝ := min 1 (η / 4)
  have hδpos : 0 < δ := by
    dsimp [δ]
    exact lt_min (by norm_num) (by positivity)
  have hδnonneg : 0 ≤ δ := le_of_lt hδpos
  have hδleone : δ ≤ 1 := min_le_left _ _
  have hδleη : δ ≤ η / 4 := min_le_right _ _
  have hrelativeδ := hrelative δ hδpos
  have hcenterδ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(T ε xa).toReal / F ε - 1| < δ := by
    have hball : Metric.ball (1 : ℝ) δ ∈ 𝓝 (1 : ℝ) :=
      Metric.ball_mem_nhds _ hδpos
    filter_upwards [hratio hball] with ε hε
    change (T ε xa).toReal / F ε ∈ Metric.ball (1 : ℝ) δ at hε
    simpa only [Real.dist_eq, abs_sub_comm] using Metric.mem_ball.mp hε
  filter_upwards [hpositive, hrelativeδ, hcenterδ, hcenterNe]
    with ε hpos hrel hcent hF
  intro x _hx
  let a : ℝ := (T ε x).toReal / (T ε xa).toReal
  let b : ℝ := (T ε xa).toReal / F ε
  have hA : |a - 1| ≤ δ := hrel x _hx
  have hB : |b - 1| ≤ δ := le_of_lt hcent
  have hBnorm : |b| ≤ δ + 1 := by
    calc
      |b| = |(b - 1) + 1| := by congr 1; ring
      _ ≤ |b - 1| + |(1 : ℝ)| := abs_add_le _ _
      _ = |b - 1| + 1 := by simp
      _ ≤ δ + 1 := add_le_add hB le_rfl
  have hfactor : (T ε x).toReal / F ε = a * b := by
    dsimp [a, b]
    field_simp [ne_of_gt hpos, hF]
  have hsmall : |a * b - 1| ≤ δ * (δ + 1) + δ := by
    calc
      |a * b - 1| = |(a - 1) * b + (b - 1)| := by congr 1; ring
      _ ≤ |(a - 1) * b| + |b - 1| := abs_add_le _ _
      _ = |a - 1| * |b| + |b - 1| := by rw [abs_mul]
      _ ≤ δ * |b| + |b - 1| := by
        exact add_le_add
          (mul_le_mul_of_nonneg_right hA (abs_nonneg b)) le_rfl
      _ ≤ δ * (δ + 1) + δ := by
        exact add_le_add
          (mul_le_mul_of_nonneg_left hBnorm hδnonneg) hB
  have hsum : δ * (δ + 1) + δ ≤ 3 * δ := by
    have hδplus : δ + 1 ≤ 2 := by linarith only [hδleone]
    calc
      δ * (δ + 1) + δ ≤ δ * 2 + δ :=
        add_le_add (mul_le_mul_of_nonneg_left hδplus hδnonneg) le_rfl
      _ = 3 * δ := by ring
  have hfinal : 3 * δ ≤ η := by
    calc
      3 * δ ≤ 3 * (η / 4) := mul_le_mul_of_nonneg_left hδleη (by norm_num)
      _ ≤ η := by linarith only [hη]
  calc
    |(T ε x).toReal / F ε - 1| = |a * b - 1| := by rw [hfactor]
    _ ≤ δ * (δ + 1) + δ := hsmall
    _ ≤ 3 * δ := hsum
    _ ≤ η := hfinal

end GKEK.Internal.Examples.WellMass

end
