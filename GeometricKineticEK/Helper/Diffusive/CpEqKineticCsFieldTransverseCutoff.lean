/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Smooth transverse cutoff for the kinetic capacity field
-/

@[expose] public section

open Set
open scoped ContDiff Manifold

namespace GKEK.Internal.Diffusive

/-- A smooth compactly supported transverse cutoff for the longitudinal kinetic field, the
transverse cutoff step in the proof of equation (cp:eq:kinetic-cs-field). -/
theorem transverseCutoff_exists {m : ℕ} (G : EuclideanSpace ℝ (Fin m) → ℝ)
    (r0 rstar : ℝ) (hr : 0 < rstar ∧ rstar < r0)
    (hGconv : ConvexOn ℝ Set.univ G) (_hGnonneg : ∀ y, 0 ≤ G y)
    (_hGzero : G 0 = 0)
    (hGBounded : Bornology.IsBounded {y | G y < r0}) :
    ∃ χ : EuclideanSpace ℝ (Fin m) → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ y, χ y ∈ Set.Icc (0 : ℝ) 1) ∧
        tsupport χ ⊆ {y | G y < rstar} ∧
        (∀ y, G y ≤ rstar / 2 → χ y = 1) ∧
        (∀ y, 3 * rstar / 4 ≤ G y → χ y = 0) := by
  let K : Set (EuclideanSpace ℝ (Fin m)) := {y | G y ≤ rstar / 2}
  let V : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < 3 * rstar / 4}
  have hGcont : Continuous G := by
    have hGcontOn : ContinuousOn G (Set.univ : Set (EuclideanSpace ℝ (Fin m))) :=
      hGconv.continuousOn isOpen_univ
    simpa only [continuousOn_univ] using hGcontOn
  have hKclosed : IsClosed K := by
    change IsClosed {y | G y ≤ rstar / 2}
    exact isClosed_le hGcont continuous_const
  have hVopen : IsOpen V := by
    change IsOpen {y | G y < 3 * rstar / 4}
    exact isOpen_lt hGcont continuous_const
  have hKV : K ⊆ V := by
    intro y hy
    change G y ≤ rstar / 2 at hy
    change G y < 3 * rstar / 4
    nlinarith [hr.1]
  have hKr0 : K ⊆ {y | G y < r0} := by
    intro y hy
    change G y ≤ rstar / 2 at hy
    change G y < r0
    nlinarith [hr.2]
  have hKbounded : Bornology.IsBounded K := hGBounded.subset hKr0
  have hKcompact : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded hKclosed hKbounded
  obtain ⟨L, hLcompact, hLclosed, hKL, hLV⟩ :=
    exists_compact_closed_between hKcompact hVopen hKV
  obtain ⟨f, hfOne, hfZero, hfRange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin m))) (M := EuclideanSpace ℝ (Fin m))
      (n := (⊤ : ℕ∞)) hKclosed hKL
  let χ : EuclideanSpace ℝ (Fin m) → ℝ := f
  have hχsmooth : ContDiff ℝ ∞ χ := by
    change ContDiff ℝ ∞ (f : EuclideanSpace ℝ (Fin m) → ℝ)
    exact ContMDiff.contDiff f.contMDiff
  have hχcompact : HasCompactSupport χ := by
    apply HasCompactSupport.intro' hLcompact hLclosed
    intro y hy
    exact hfZero y hy
  have hχrange : ∀ y, χ y ∈ Set.Icc (0 : ℝ) 1 := hfRange
  have hχtsupport : tsupport χ ⊆ L := by
    rw [tsupport]
    apply closure_minimal
    · exact Function.support_subset_iff'.2 (by
        intro y hy
        exact hfZero y hy)
    · exact hLclosed
  have hχsupport : tsupport χ ⊆ {y | G y < rstar} := by
    intro y hy
    have hyV : y ∈ V := hLV (hχtsupport hy)
    change G y < 3 * rstar / 4 at hyV
    change G y < rstar
    nlinarith [hr.1]
  have hχone : ∀ y, G y ≤ rstar / 2 → χ y = 1 := by
    intro y hy
    have hyK : y ∈ K := by
      change G y ≤ rstar / 2
      exact hy
    exact Filter.Eventually.self_of_nhdsSet hfOne y hyK
  have hχzero : ∀ y, 3 * rstar / 4 ≤ G y → χ y = 0 := by
    intro y hy
    apply hfZero
    intro hyL
    have hyV : y ∈ V := hLV hyL
    change G y < 3 * rstar / 4 at hyV
    linarith
  exact ⟨χ, hχsmooth, hχcompact, hχrange, hχsupport, hχone, hχzero⟩

end GKEK.Internal.Diffusive
