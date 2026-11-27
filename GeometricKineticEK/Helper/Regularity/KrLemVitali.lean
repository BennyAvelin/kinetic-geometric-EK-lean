/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrVSel
public import GeometricKineticEK.Helper.Regularity.KrVDiff

/-!
# Kinetic Vitali selection and density
-/

@[expose] public section

open Filter MeasureTheory

namespace GKEK.Internal.Regularity

/-- The kinetic Vitali selection and differentiation lemma: combines the fivefold disjoint selection
and almost-everywhere kinetic density conclusions (the kinetic Vitali selection and differentiation
lemma. -/
theorem kineticVitaliLemma {d : ℕ} {ι : Type*}
    (z : ι → ℝ × GKEK.Phase d) (s : ι → ℝ) (hs : ∀ i, 0 < s i)
    (hz : Bornology.IsBounded (Set.range z)) (hsBound : BddAbove (Set.range s))
    (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E) :
    (∃ J : Set ι, J.Countable ∧
      (∀ i ∈ J, ∀ j ∈ J, i ≠ j →
        Disjoint (coveringCylinder (s i) (hs i) (z i))
          (coveringCylinder (s j) (hs j) (z j))) ∧
      ∀ i, ∃ j ∈ J,
        coveringCylinder (s i) (hs i) (z i) ⊆
          coveringCylinder (5 * s j) (by have hj := hs j; positivity) (z j)) ∧
      ∀ᵐ x ∂volume.restrict E,
        Filter.Tendsto
          (fun r : ℝ => if hr : 0 < r then
            (volume (E ∩ coveringCylinder r hr x)).toReal /
              (volume (coveringCylinder r hr x)).toReal
            else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  exact ⟨kineticVitaliSelection z s hs hz hsBound,
    kineticCylinderLebesgueDensity E hE⟩

end GKEK.Internal.Regularity

end
