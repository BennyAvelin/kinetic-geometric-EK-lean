/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs

/-!
# The endpoint description of the diffusive side sets
-/

@[expose] public section

open Set

namespace GKEK.Internal.Assembly

private theorem diffusiveSideCutoffOne_iff {a b : ℝ} (φ₀ : ℝ → ℝ)
    (ha : a < 0) (hb : 0 < b)
    (hrange : ∀ s, φ₀ s ∈ Set.Icc (0 : ℝ) 1)
    (hleft : ∀ s ≤ a, φ₀ s = 1) (hright : ∀ s ≥ b, φ₀ s = 0)
    (hstrict : StrictAntiOn φ₀ (Set.Ioo a b)) :
    ∀ s, φ₀ s = 1 ↔ s ≤ a := by
  intro s
  constructor
  · intro hφ
    by_contra hsa
    have has : a < s := lt_of_not_ge hsa
    by_cases hbs : b ≤ s
    · rw [hright s hbs] at hφ
      norm_num at hφ
    · have hsb : s < b := lt_of_not_ge hbs
      by_cases hs0 : s ≤ 0
      · obtain ⟨t, hat, hts⟩ := exists_between has
        have ht : t ∈ Set.Ioo a b := ⟨hat, lt_trans hts hsb⟩
        have hs : s ∈ Set.Ioo a b := ⟨has, hsb⟩
        have hdecrease : φ₀ s < φ₀ t := hstrict ht hs hts
        have hle : φ₀ t ≤ 1 := (hrange t).2
        have hlt : φ₀ s < 1 := lt_of_lt_of_le hdecrease hle
        rw [hφ] at hlt
        exact (lt_irrefl 1 hlt)
      · have h0s : 0 < s := lt_of_not_ge hs0
        have hzero : (0 : ℝ) ∈ Set.Ioo a b := ⟨ha, hb⟩
        have hs : s ∈ Set.Ioo a b := ⟨lt_trans ha h0s, hsb⟩
        have hdecrease : φ₀ s < φ₀ 0 := hstrict hzero hs h0s
        have hle : φ₀ 0 ≤ 1 := (hrange 0).2
        have hlt : φ₀ s < 1 := lt_of_lt_of_le hdecrease hle
        rw [hφ] at hlt
        exact (lt_irrefl 1 hlt)
  · intro hs
    exact hleft s hs

private theorem diffusiveSideCutoffZero_iff {a b : ℝ} (φ₀ : ℝ → ℝ)
    (ha : a < 0) (hb : 0 < b)
    (hrange : ∀ s, φ₀ s ∈ Set.Icc (0 : ℝ) 1)
    (hleft : ∀ s ≤ a, φ₀ s = 1) (hright : ∀ s ≥ b, φ₀ s = 0)
    (hstrict : StrictAntiOn φ₀ (Set.Ioo a b)) :
    ∀ s, φ₀ s = 0 ↔ b ≤ s := by
  intro s
  constructor
  · intro hφ
    by_contra hbs
    have hsb : s < b := lt_of_not_ge hbs
    by_cases hsa : s ≤ a
    · rw [hleft s hsa] at hφ
      norm_num at hφ
    · have has : a < s := lt_of_not_ge hsa
      by_cases hs0 : s < 0
      · have hzero : (0 : ℝ) ∈ Set.Ioo a b := ⟨ha, hb⟩
        have hs : s ∈ Set.Ioo a b := ⟨has, hsb⟩
        have hdecrease : φ₀ 0 < φ₀ s := hstrict hs hzero hs0
        have hnonneg : 0 ≤ φ₀ 0 := (hrange 0).1
        rw [hφ] at hdecrease
        linarith
      · have hs0 : 0 ≤ s := le_of_not_gt hs0
        obtain ⟨t, hst, htb⟩ := exists_between hsb
        have hs : s ∈ Set.Ioo a b := ⟨has, hsb⟩
        have ht : t ∈ Set.Ioo a b := ⟨lt_trans has hst, htb⟩
        have hdecrease : φ₀ t < φ₀ s := hstrict hs ht hst
        have hnonneg : 0 ≤ φ₀ t := (hrange t).1
        rw [hφ] at hdecrease
        linarith
  · intro hs
    exact hright s hs

/-- The bridge sides from the cutoff endpoint inequalities: the cutoff endpoint conditions identify
the two physical side sets with the corresponding coordinate tails. -/
theorem diffusiveSideSets {d : ℕ} (U : GKEK.Pos d → ℝ)
    (z n xa xb : GKEK.Phase d) (Hstar rstar a b : ℝ)
    (N : Set (GKEK.Phase d)) (φ₀ : ℝ → ℝ)
    (ha : a < 0) (hb : 0 < b)
    (hcont : ContDiff ℝ (⊤ : ℕ∞) φ₀)
    (hrange : ∀ s, φ₀ s ∈ Set.Icc (0 : ℝ) 1)
    (hleft : ∀ s ≤ a, φ₀ s = 1) (hright : ∀ s ≥ b, φ₀ s = 0)
    (hstrict : StrictAntiOn φ₀ (Set.Ioo a b)) :
    ((ekSideSets U z n xa xb Hstar rstar N φ₀).1 =
      insert xa {x | x ∈ frontier N ∧ GKEK.ham U x < Hstar + rstar / 8 ∧
        inner ℝ n (x - z) ≤ a}) ∧
    ((ekSideSets U z n xa xb Hstar rstar N φ₀).2 =
      insert xb {x | x ∈ frontier N ∧ GKEK.ham U x < Hstar + rstar / 8 ∧
        b ≤ inner ℝ n (x - z)}) := by
  -- Retain the source smoothness premise; the endpoint characterization uses the cutoff clauses.
  have _hcontinuous : Continuous φ₀ := hcont.continuous
  have hone := diffusiveSideCutoffOne_iff φ₀ ha hb hrange hleft hright hstrict
  have hzero := diffusiveSideCutoffZero_iff φ₀ ha hb hrange hleft hright hstrict
  constructor
  · ext x
    simp only [ekSideSets, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (hxa | ⟨hxfront, hxlow, hφ⟩)
      · exact Or.inl hxa
      · exact Or.inr ⟨hxfront, hxlow, (hone (inner ℝ n (x - z))).mp hφ⟩
    · rintro (hxa | ⟨hxfront, hxlow, hcoord⟩)
      · exact Or.inl hxa
      · exact Or.inr ⟨hxfront, hxlow, (hone (inner ℝ n (x - z))).mpr hcoord⟩
  · ext x
    simp only [ekSideSets, Set.mem_insert_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (hxb | ⟨hxfront, hxlow, hφ⟩)
      · exact Or.inl hxb
      · exact Or.inr ⟨hxfront, hxlow, (hzero (inner ℝ n (x - z))).mp hφ⟩
    · rintro (hxb | ⟨hxfront, hxlow, hcoord⟩)
      · exact Or.inl hxb
      · exact Or.inr ⟨hxfront, hxlow, (hzero (inner ℝ n (x - z))).mpr hcoord⟩

end GKEK.Internal.Assembly
