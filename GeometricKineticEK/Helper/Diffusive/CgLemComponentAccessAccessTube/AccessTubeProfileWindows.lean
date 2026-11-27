/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Convex.Continuous

/-!
# Profile windows for the access tube
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

/-- The access tube step in the proof of Lemma (cg:lem:component-access) (manuscript Lemma
(cg:lem:component-access)): a convex profile that equals `4 * r` at the bridge endpoints has a
slightly wider interval around them on which it stays below `8 * r`. -/
theorem accessTubeProfileWindows (a l u b r : ℝ) (hal : a < l) (hlu : l < u)
    (hub : u < b) (hr : 0 < r) (g : ℝ → ℝ) (hg : Continuous g)
    (hconv : ConvexOn ℝ univ g) (hl : g l = 4 * r) (hu : g u = 4 * r) :
    ∃ c d e f : ℝ, a < c ∧ c < d ∧ d < l ∧ u < e ∧ e < f ∧ f < b ∧
      ∀ t ∈ Icc c f, g t ≤ 8 * r := by
  have hfour_eight : 4 * r < 8 * r := by nlinarith
  have hleftOpen : IsOpen (g ⁻¹' Iio (8 * r)) := isOpen_Iio.preimage hg
  have hrightOpen : IsOpen (g ⁻¹' Iio (8 * r)) := isOpen_Iio.preimage hg
  have hleft : l ∈ g ⁻¹' Iio (8 * r) := by
    change g l < 8 * r
    rw [hl]
    exact hfour_eight
  have hright : u ∈ g ⁻¹' Iio (8 * r) := by
    change g u < 8 * r
    rw [hu]
    exact hfour_eight
  obtain ⟨εl, hεl, hballL⟩ := Metric.isOpen_iff.mp hleftOpen l hleft
  obtain ⟨εu, hεu, hballU⟩ := Metric.isOpen_iff.mp hrightOpen u hright
  let δl := min (εl / 2) ((l - a) / 2)
  let δu := min (εu / 2) ((b - u) / 2)
  let c := l - δl
  let d := (c + l) / 2
  let f := u + δu
  let e := (u + f) / 2
  have hδlpos : 0 < δl := by
    dsimp [δl]
    positivity
  have hδupos : 0 < δu := by
    dsimp [δu]
    positivity
  have hδlε : δl ≤ εl / 2 := min_le_left _ _
  have hδuε : δu ≤ εu / 2 := min_le_left _ _
  have hδla : δl ≤ (l - a) / 2 := min_le_right _ _
  have hδub : δu ≤ (b - u) / 2 := min_le_right _ _
  have hac : a < c := by
    dsimp [c]
    linarith [hδla]
  have hcl : c < l := by
    dsimp [c]
    linarith [hδlpos]
  have huf : u < f := by
    dsimp [f]
    linarith [hδupos]
  have hfb : f < b := by
    dsimp [f]
    linarith [hδub]
  have hcd : c < d := by
    dsimp [d]
    linarith
  have hdl : d < l := by
    dsimp [d]
    linarith
  have hue : u < e := by
    dsimp [e]
    linarith
  have hef : e < f := by
    dsimp [e]
    linarith
  have hcball : c ∈ Metric.ball l εl := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show c - l = -δl by dsimp [c]; ring]
    rw [abs_of_nonpos (by linarith [hδlpos])]
    linarith [hδlε, hεl]
  have hfball : f ∈ Metric.ball u εu := by
    rw [Metric.mem_ball, Real.dist_eq]
    rw [show f - u = δu by dsimp [f]; ring]
    rw [abs_of_nonneg hδupos.le]
    linarith [hδuε, hεu]
  have hgc : g c < 8 * r := hballL hcball
  have hgf : g f < 8 * r := hballU hfball
  refine ⟨c, d, e, f, hac, hcd, hdl, hue, hef, hfb, ?_⟩
  intro t ht
  have hcf : c < f := lt_trans hcl (lt_trans hlu huf)
  have htSegment : t ∈ segment ℝ c f := by
    rw [segment_eq_Icc hcf.le]
    exact ht
  have hmax := hconv.le_max_of_mem_segment (mem_univ c) (mem_univ f) htSegment
  exact hmax.trans (max_le_iff.mpr ⟨hgc.le, hgf.le⟩)

end GKEK.Internal.Diffusive
