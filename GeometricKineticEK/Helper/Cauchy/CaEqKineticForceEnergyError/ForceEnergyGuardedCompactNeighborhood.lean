/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase

/-!
# A guarded compact neighborhood for the kinetic force estimate
-/

@[expose] public noncomputable section

open Set

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the compact neighborhood
construction used. -/
theorem forceEnergyGuardedCompactNeighborhood {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (r : ℝ)
    (hguard : ∀ z ∈ K,
      Metric.closedBall z.2 r ⊆ {x : Phase d | (z.1, x) ∈ D}) :
    ∃ K₁ L : Set (ℝ × Phase d), IsCompact K₁ ∧ K ⊆ interior K₁ ∧ IsCompact L ∧
      L ⊆ D ∧ ∀ z ∈ K₁,
        Metric.closedBall z.2 r ⊆ {x : Phase d | (z.1, x) ∈ interior L} := by
  let B : Set (Phase d) := Metric.closedBall 0 r
  let S : Set (ℝ × Phase d) :=
    (fun zy : (ℝ × Phase d) × Phase d => (zy.1.1, zy.1.2 + zy.2)) '' (K ×ˢ B)
  have hB : IsCompact B := by
    change IsCompact (Metric.closedBall (0 : Phase d) r)
    exact isCompact_closedBall _ _
  have hS : IsCompact S := by
    apply (hK.prod hB).image
    exact (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).add continuous_snd)
  have hSD : S ⊆ D := by
    rintro _ ⟨⟨z, y⟩, ⟨hzK, hy⟩, rfl⟩
    have hy' : z.2 + y ∈ Metric.closedBall z.2 r := by
      change y ∈ Metric.closedBall (0 : Phase d) r at hy
      rw [Metric.mem_closedBall] at hy ⊢
      simpa [dist_eq_norm] using hy
    exact (hguard z hzK) hy'
  obtain ⟨δ, hδ, hδS⟩ := hS.exists_cthickening_subset_open hD hSD
  refine ⟨Metric.cthickening (δ / 2) K, Metric.cthickening δ S,
    hK.cthickening, ?_, hS.cthickening, hδS, ?_⟩
  · exact (Metric.self_subset_thickening (half_pos hδ) K).trans
      (Metric.thickening_subset_interior_cthickening (δ / 2) K)
  · intro z hzK₁ x hx
    have hzOpen : z ∈ Metric.thickening δ K :=
      Metric.cthickening_subset_thickening' hδ (by nlinarith) K hzK₁
    obtain ⟨z₀, hz₀K, hzz₀⟩ := Metric.mem_thickening_iff.mp hzOpen
    have hy : x - z.2 ∈ B := by
      change x - z.2 ∈ Metric.closedBall (0 : Phase d) r
      rw [Metric.mem_closedBall] at hx ⊢
      simpa [dist_eq_norm] using hx
    have hdist :
        dist (z.1, x) (z₀.1, z₀.2 + (x - z.2)) = dist z z₀ := by
      have hsub :
          (z.1, x) - (z₀.1, z₀.2 + (x - z.2)) = z - z₀ := by
        ext
        · simp
        · change x - (z₀.2 + (x - z.2)) = z.2 - z₀.2
          abel
      rw [dist_eq_norm, dist_eq_norm, hsub]
    have hpoint : (z.1, x) ∈ Metric.thickening δ S := by
      rw [Metric.mem_thickening_iff]
      refine ⟨(z₀.1, z₀.2 + (x - z.2)), ?_, ?_⟩
      · exact ⟨(z₀, x - z.2), ⟨hz₀K, hy⟩, rfl⟩
      · rw [hdist]
        exact hzz₀
    exact Metric.thickening_subset_interior_cthickening δ S hpoint

end GKEK.Internal.Cauchy
