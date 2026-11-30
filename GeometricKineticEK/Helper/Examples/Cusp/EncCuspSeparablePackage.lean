/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.CuspSaddleSep
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EncC1LocalGraphs
public import GeometricKineticEK.Helper.Assembly.EncSurfaceMeasure
public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Encoding of the fixed separable cusp package
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Examples.Cusp

/-- The two signed one-sided limits are the sharp profile limit on a punctured neighborhood. -/
private theorem cuspSharpProfile_iff_signed (g : ℝ → ℝ) :
    GKEK.Internal.Cusp.CuspSharpProfile g ↔
      ∀ σ ∈ ({-1, 1} : Set ℝ),
        Tendsto (fun t : ℝ => g (σ * t) / t ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
  let f : ℝ → ℝ := fun t => g t / t ^ 2
  have hnegFilter : Tendsto (fun t : ℝ => -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [neg_zero] using
        (continuous_neg.continuousAt.tendsto (x := (0 : ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change 0 < t at ht
      change -t < 0
      linarith
  have hposFilter : Tendsto (fun t : ℝ => -t) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [neg_zero] using
        (continuous_neg.continuousAt.tendsto (x := (0 : ℝ))).mono_left
          (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change t < 0 at ht
      change 0 < -t
      linarith
  constructor
  · intro h
    have hpunct : Tendsto f (𝓝[≠] (0 : ℝ)) atTop := by
      simpa only [f, GKEK.Internal.Cusp.CuspSharpProfile] using h
    rw [punctured_nhds_eq_nhdsWithin_sup_nhdsWithin] at hpunct
    have hleft : Tendsto f (𝓝[<] (0 : ℝ)) atTop := hpunct.mono_left le_sup_left
    have hright : Tendsto f (𝓝[>] (0 : ℝ)) atTop := hpunct.mono_left le_sup_right
    have hnegative : Tendsto (fun t : ℝ => f (-t)) (𝓝[>] (0 : ℝ)) atTop :=
      hleft.comp hnegFilter
    intro σ hσ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with hσ | hσ
    · subst σ
      simpa only [f, neg_one_mul, neg_sq] using hnegative
    · subst σ
      simpa only [f, one_mul] using hright
  · intro h
    have hpositive : Tendsto f (𝓝[>] (0 : ℝ)) atTop := by
      have hs := h 1 (by simp)
      simpa only [f, one_mul] using hs
    have hnegative : Tendsto (fun t : ℝ => f (-t)) (𝓝[>] (0 : ℝ)) atTop := by
      have hs := h (-1) (by simp)
      simpa only [f, neg_one_mul, neg_sq] using hs
    have hleft : Tendsto f (𝓝[<] (0 : ℝ)) atTop := by
      have hcomp := hnegative.comp hposFilter
      simpa only [Function.comp_def, neg_neg] using hcomp
    have hpunct : Tendsto f (𝓝[≠] (0 : ℝ)) atTop := by
      rw [punctured_nhds_eq_nhdsWithin_sup_nhdsWithin]
      exact hleft.sup hpositive
    simpa only [f, GKEK.Internal.Cusp.CuspSharpProfile] using hpunct

/-- The separable cusp saddle conditions: frozen `CuspSepData`. The frozen wrapper and its
fixed-data package encode the source separator and mixed remainder. -/
theorem cuspSepDataEncoding {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (Ψ : GKEK.Pos d ≃ᵃⁱ[ℝ] GKEK.Chart (d - 1))
    (Hs a₀ r₀ rs : ℝ)
    (Y₀ : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (ω : ℝ → ℝ) :
    (GKEK.CuspSaddleSep hd U qa qb ↔
      GKEK.Internal.Assembly.SeparableCuspSaddle hd U qa qb) ∧
    (GKEK.CuspSepData hd U qa qb Ψ Hs a₀ r₀ rs Y₀ g G ω ↔
      ∃ geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb,
        geo.chart = Ψ ∧ geo.height = Hs ∧ geo.radius = a₀ ∧
        geo.compactRadius = r₀ ∧ geo.saddleRadius = rs ∧
        geo.transverseDomain = Y₀ ∧ geo.unstable = g ∧ geo.transverse = G ∧
        geo.modulus = ω ∧ GKEK.Internal.Cusp.CuspSharpProfile geo.unstable ∧
        ∀ s ∈ Ioo (-a₀) a₀, ∀ y ∈ Y₀,
          GKEK.Internal.Cusp.cuspMixedRemainder geo.chart U geo.height
            geo.unstable geo.transverse s y = 0) := by
  constructor
  · rfl
  · constructor
    · intro hdata
      rcases hdata with ⟨h₀, h₁, h₂, h₃, h₄, hrest⟩
      rcases hrest with ⟨h₅, h₆, h₇, h₈, h₉, hrest⟩
      rcases hrest with ⟨h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, hrest⟩
      rcases hrest with ⟨h₁₅, h₁₆, h₁₇, h₁₈, h₁₉, hrest⟩
      rcases hrest with ⟨h₂₀, hrest⟩
      rcases hrest with ⟨hsep, hrest⟩
      rcases hrest with ⟨hsharp, hmix⟩
      have hsharp' : GKEK.Internal.Cusp.CuspSharpProfile g :=
        (cuspSharpProfile_iff_signed g).2 hsharp
      rcases hsep with
        ⟨ηs, ε₁, Os, hη, hε, hqa, hqb, hc1, harea, hpatch, hnegative, haway⟩
      let geo : GKEK.Internal.Cusp.CuspGeometrySeparation hd U qa qb :=
        { chart := Ψ
          height := Hs
          radius := a₀
          radius_pos := h₀
          transverseDomain := Y₀
          transverseDomain_open := h₁
          transverseDomain_convex := h₂
          zero_mem_transverseDomain := h₃
          unstable := g
          transverse := G
          modulus := ω
          unstable_convex := h₄
          transverse_convex := h₅
          unstable_nonneg := h₆
          transverse_nonneg := h₇
          unstable_zero := h₈
          transverse_zero := h₉
          modulus_monotone := h₁₀
          modulus_nonneg := h₁₁
          modulus_zero := h₁₂
          modulus_small := h₁₃
          split := h₁₄
          compactRadius := r₀
          compactRadius_pos := h₁₅
          compactSublevel := h₁₆
          compactSublevel_subset := h₁₇
          saddleRadius := rs
          saddleRadius_pos := h₁₈
          saddleRadius_le := h₁₉
          modulus_eighth := h₂₀
          separationGap := ηs
          separationGap_pos := hη
          areaScale := ε₁
          areaScale_pos := hε
          separatingDomain := Os
          qa_inside := hqa
          qb_outside := hqb
          separating_c1 := hc1
          separating_area := harea
          separator_patch := hpatch
          negative_slab_inside := hnegative
          away_from_saddle := haway }
      refine ⟨geo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsharp', ?_⟩
      simpa only [GKEK.Internal.Cusp.cuspMixedRemainder,
        GKEK.Internal.Cusp.cuspRemainder, geo] using hmix
    · rintro ⟨geo, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsharp, hmix⟩
      simp only [GKEK.CuspSepData]
      refine ⟨geo.radius_pos, geo.transverseDomain_open, geo.transverseDomain_convex,
        geo.zero_mem_transverseDomain, geo.unstable_convex, geo.transverse_convex,
        geo.unstable_nonneg, geo.transverse_nonneg, geo.unstable_zero,
        geo.transverse_zero, geo.modulus_monotone, geo.modulus_nonneg, geo.modulus_zero,
        geo.modulus_small, geo.split, geo.compactRadius_pos, geo.compactSublevel,
        geo.compactSublevel_subset, geo.saddleRadius_pos, geo.saddleRadius_le,
        geo.modulus_eighth, ?_, ?_, ?_⟩
      · exact ⟨geo.separationGap, geo.areaScale, geo.separatingDomain,
          geo.separationGap_pos, geo.areaScale_pos, geo.qa_inside, geo.qb_outside,
          geo.separating_c1, geo.separating_area, geo.separator_patch,
          geo.negative_slab_inside, geo.away_from_saddle⟩
      · exact (cuspSharpProfile_iff_signed geo.unstable).1 hsharp
      · simpa only [GKEK.Internal.Cusp.cuspMixedRemainder,
          GKEK.Internal.Cusp.cuspRemainder] using hmix

end GKEK.Internal.Examples.Cusp

end
