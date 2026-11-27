/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.ShLemProfileOneSidedData

/-!
# Positivity and monotonicity of one-sided cusp profiles

The positive increasing step in the proof of Lemma (sh:lem:profile). -/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Cusp

/-- The positive increasing step in the proof of Lemma (sh:lem:profile): for either sign, the
one-sided profile is positive and strictly increasing on `(0, a₀)`. -/
theorem profilePositiveIncreasing {a₀ : ℝ} (ha₀ : 0 < a₀) (g : ℝ → ℝ)
    (hconvex : ConvexOn ℝ Set.univ g) (hnonneg : ∀ x, 0 ≤ g x) (hzero : g 0 = 0)
    (hsharp : Tendsto (fun x : ℝ => g x / x ^ 2) (𝓝[≠] 0) atTop) :
    ∀ σ ∈ ({-1, 1} : Set ℝ),
      StrictMonoOn (fun t => (cuspProfileData g σ).1 t) (Set.Ioo 0 a₀) ∧
        ∀ t ∈ Set.Ioo 0 a₀, 0 < (cuspProfileData g σ).1 t := by
  intro σ hσ
  have hσcases : σ = -1 ∨ σ = 1 := by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hσ
  have hσsq : σ ^ 2 = 1 := by
    rcases hσcases with h | h
    · simp [h]
    · simp [h]
  have hσne : σ ≠ 0 := by
    rcases hσcases with h | h
    · simp [h]
    · simp [h]
  let f : ℝ → ℝ := fun t => g (σ * t)
  have hfconvex : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    change g (σ * (a * x + b * y)) ≤ a * g (σ * x) + b * g (σ * y)
    have h := hconvex.2 (Set.mem_univ (σ * x)) (Set.mem_univ (σ * y)) ha hb hab
    convert h using 1
    ring_nf
  have hfzero : f 0 = 0 := by
    simp [f, hzero]
  have hside : Tendsto (fun t : ℝ => f t / t ^ 2) (𝓝[>] 0) atTop := by
    have hmap : Tendsto (fun t : ℝ => σ * t) (𝓝[>] 0) (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : ContinuousAt (fun t : ℝ => σ * t) 0 := by fun_prop
        simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact mul_ne_zero hσne (ne_of_gt ht)
    have hcomp : Tendsto (fun t : ℝ => g (σ * t) / (σ * t) ^ 2) (𝓝[>] 0) atTop := by
      change Tendsto ((fun x : ℝ => g x / x ^ 2) ∘ fun t : ℝ => σ * t) (𝓝[>] 0) atTop
      exact hsharp.comp hmap
    simpa [f, mul_pow, hσsq] using hcomp
  have hpositiveEventually : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < f t := by
    filter_upwards [hside.eventually_gt_atTop 0, self_mem_nhdsWithin] with t hratio ht
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
    have hratio' : 0 < f t / t ^ 2 := by simpa using hratio
    exact (div_pos_iff_of_pos_right ht2).mp hratio'
  have hfpositive : ∀ t ∈ Set.Ioo 0 a₀, 0 < f t := by
    intro t ht
    have profilePositiveIncreasingIooNeBot : NeBot (𝓝[Ioo 0 a₀] (0 : ℝ)) :=
      left_nhdsWithin_Ioo_neBot ha₀
    have hnear : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ), 0 < f s :=
      hpositiveEventually.filter_mono (nhdsWithin_mono _ Ioo_subset_Ioi_self)
    have hltNhds : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < t := Iio_mem_nhds ht.1
    have hlt : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ), s < t :=
      hltNhds.filter_mono nhdsWithin_le_nhds
    have hmem : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ), s ∈ Ioo 0 a₀ := by
      exact self_mem_nhdsWithin
    have hcombined : ∀ᶠ s in 𝓝[Ioo 0 a₀] (0 : ℝ), 0 < f s ∧ s < t ∧ s ∈ Ioo 0 a₀ := by
      filter_upwards [hnear, hlt, hmem] with s hsval hst hsIoo
      exact ⟨hsval, hst, hsIoo⟩
    obtain ⟨s, hs⟩ := @Filter.Eventually.exists ℝ
      (fun s => 0 < f s ∧ s < t ∧ s ∈ Ioo 0 a₀)
      (𝓝[Ioo 0 a₀] (0 : ℝ)) profilePositiveIncreasingIooNeBot hcombined
    have hsval : 0 < f s := hs.1
    have hst : s < t := hs.2.1
    have hsIoo : s ∈ Ioo 0 a₀ := hs.2.2
    have hspos : 0 < s := hsIoo.1
    have hsecant := hfconvex.secant_mono (a := 0) (x := s) (y := t)
      (Set.mem_univ 0) (Set.mem_univ s) (Set.mem_univ t) (ne_of_gt hspos) (ne_of_gt ht.1) hst.le
    have hsecant' : f s / s ≤ f t / t := by simpa [hfzero] using hsecant
    have hratio : 0 < f s / s := div_pos hsval hspos
    have hratio' : 0 < f t / t := hratio.trans_le hsecant'
    have hftne : f t ≠ 0 := by
      intro hft
      rw [hft] at hratio'
      simp at hratio'
    exact lt_of_le_of_ne (hnonneg (σ * t)) (Ne.symm hftne)
  have hstrict : StrictMonoOn f (Set.Ioo 0 a₀) := by
    intro x hx y hy hxy
    have hfx : 0 < f x := hfpositive x hx
    have hsecant := hfconvex.secant_mono (a := 0) (x := x) (y := y)
      (Set.mem_univ 0) (Set.mem_univ x) (Set.mem_univ y) (ne_of_gt hx.1) (ne_of_gt hy.1) hxy.le
    have hsecant' : f x / x ≤ f y / y := by simpa [hfzero] using hsecant
    have hcross : f x * y ≤ f y * x := (div_le_div_iff₀ hx.1 hy.1).mp hsecant'
    have hupper : f x * (y / x) ≤ f y := by
      rw [← mul_div_assoc]
      exact (div_le_iff₀ hx.1).2 hcross
    have hfactor : 1 < y / x := (one_lt_div hx.1).2 hxy
    calc
      f x = f x * 1 := by ring
      _ < f x * (y / x) := mul_lt_mul_of_pos_left hfactor hfx
      _ ≤ f y := hupper
  have hpositive : ∀ t ∈ Set.Ioo 0 a₀, 0 < f t := hfpositive
  change StrictMonoOn f (Set.Ioo 0 a₀) ∧ ∀ t ∈ Set.Ioo 0 a₀, 0 < f t
  exact ⟨hstrict, hpositive⟩

end GKEK.Internal.Cusp
