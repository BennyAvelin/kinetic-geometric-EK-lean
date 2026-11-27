/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.NhdsSet

/-!
# Smooth reparameterization with image in an open set
-/

@[expose] public section

open Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Diffusive

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): reparameterize a
continuous curve smoothly so its full range lies in the prescribed open set, while fixing it near
the unit interval. -/
theorem accessSmoothRangeIn {F : Type*} [TopologicalSpace F] {S : Set F}
    (hS : IsOpen S) {f : ℝ → F} (hf : Continuous f)
    (himage : MapsTo f (Icc (0 : ℝ) 1) S) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ ρ =ᶠ[nhdsSet (Icc (0 : ℝ) 1)] id ∧
      range (f ∘ ρ) ⊆ S := by
  classical
  let U : Set ℝ := f ⁻¹' S
  have hUopen : IsOpen U := by
    exact hS.preimage hf
  have hzero : (0 : ℝ) ∈ U := himage ⟨le_rfl, zero_le_one⟩
  have hone : (1 : ℝ) ∈ U := himage ⟨zero_le_one, le_rfl⟩
  obtain ⟨ε₀, hε₀, hball₀⟩ := (Metric.isOpen_iff.mp hUopen) 0 hzero
  obtain ⟨ε₁, hε₁, hball₁⟩ := (Metric.isOpen_iff.mp hUopen) 1 hone
  let r : ℝ := min ε₀ ε₁ / 2
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hr₀ : r < ε₀ := by
    dsimp [r]
    linarith [min_le_left ε₀ ε₁]
  have hr₁ : r < ε₁ := by
    dsimp [r]
    linarith [min_le_right ε₀ ε₁]
  let V : Set ℝ := Ioo (-r) (1 + r)
  have hV : V ⊆ U := by
    intro t ht
    by_cases ht₀ : t < 0
    · have hdist : dist t 0 < ε₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_neg ht₀]
        dsimp [V] at ht
        linarith [ht.1, hr₀]
      exact hball₀ (Metric.mem_ball.mpr hdist)
    · by_cases ht₁ : 1 < t
      · have hdist : dist t 1 < ε₁ := by
          rw [Real.dist_eq, abs_of_pos (by linarith : 0 < t - 1)]
          dsimp [V] at ht
          linarith [ht.2, hr₁]
        exact hball₁ (Metric.mem_ball.mpr hdist)
      · apply himage
        constructor <;> linarith
  let K : Set ℝ := Icc (-r / 2) (1 + r / 2)
  have hKV : K ⊆ V := by
    intro t ht
    simp only [K, V, mem_Icc, mem_Ioo] at ht ⊢
    constructor <;> linarith
  obtain ⟨χ, hχsmooth, hχrange, hχsupport, hχone⟩ :
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc (0 : ℝ) 1 ∧
        Function.support χ = V ∧ ∀ t, t ∈ K ↔ χ t = 1 := by
    exact exists_contDiff_support_eq_eq_one_iff isOpen_Ioo isClosed_Icc hKV
  let O : Set ℝ := Ioo (-r / 2) (1 + r / 2)
  have hIO : Icc (0 : ℝ) 1 ⊆ O := by
    intro t ht
    simp only [O, mem_Icc, mem_Ioo] at ht ⊢
    constructor <;> linarith [hr]
  have hOK : O ⊆ K := by
    intro t ht
    simp only [O, K, mem_Ioo, mem_Icc] at ht ⊢
    exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
  have hOone : ∀ t ∈ O, χ t = 1 := by
    intro t ht
    exact (hχone t).1 (hOK ht)
  have hmid : (1 / 2 : ℝ) ∈ V := by
    simp only [V, mem_Ioo]
    constructor <;> dsimp [r] at * <;> linarith
  let ρ : ℝ → ℝ := fun t => 1 / 2 + χ t * (t - 1 / 2)
  have hρsmooth : ContDiff ℝ ∞ ρ := by
    dsimp [ρ]
    exact contDiff_const.add (hχsmooth.mul (contDiff_id.sub contDiff_const))
  have hρV : ∀ t, ρ t ∈ V := by
    intro t
    have hχt : χ t ∈ Icc (0 : ℝ) 1 := hχrange ⟨t, rfl⟩
    by_cases hχzero : χ t = 0
    · simpa [ρ, hχzero] using hmid
    · have htV : t ∈ V := by
        rw [← hχsupport]
        exact Function.mem_support.mpr hχzero
      simpa [ρ, V] using (convex_Ioo (-r) (1 + r)).add_smul_sub_mem hmid htV hχt
  have hρU : ∀ t, ρ t ∈ U := fun t => hV (hρV t)
  have hρeq : ∀ t ∈ O, ρ t = t := by
    intro t ht
    dsimp [ρ]
    rw [hOone t ht]
    ring
  refine ⟨ρ, hρsmooth, ?_, ?_⟩
  · change {t : ℝ | ρ t = id t} ∈ nhdsSet (Icc (0 : ℝ) 1)
    apply mem_nhdsSet_iff_exists.mpr
    refine ⟨O, isOpen_Ioo, hIO, ?_⟩
    intro t ht
    change ρ t = t
    exact hρeq t ht
  · intro y hy
    rcases hy with ⟨t, rfl⟩
    change f (ρ t) ∈ S
    exact hρU t

end GKEK.Internal.Diffusive
