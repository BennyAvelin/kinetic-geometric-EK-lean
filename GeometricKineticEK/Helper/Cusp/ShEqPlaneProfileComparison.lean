/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.ShEqPlane

/-!
# Comparison of the plane potential with its transverse profile
-/

@[expose] public section

open Set

namespace GKEK.Internal.Cusp

/-- The profile comparison step in the proof of equation (sh:eq:plane): the plane potential differs
from the transverse profile by at most the cusp modulus, and is between `7/8` and `9/8` of that
profile below the fixed saddle radius. -/
theorem cuspPlaneProfileComparison {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (geo : CuspGeometryData hd U) :
    (∀ y ∈ geo.transverseDomain,
      |(cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y -
        geo.transverse y| ≤ geo.modulus (geo.transverse y)) ∧
    ∀ y ∈ {y | geo.transverse y < geo.saddleRadius},
      7 * geo.transverse y / 8 ≤
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y ∧
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y ≤
          9 * geo.transverse y / 8 := by
  have hzero : (0 : ℝ) ∈ Ioo (-geo.radius) geo.radius := by
    constructor <;> linarith [geo.radius_pos]
  have hplane (y : EuclideanSpace ℝ (Fin (d - 1))) :
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y =
        geo.transverse y +
          (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
            (geo.height + geo.transverse y)) := by
    change geo.transverse y +
        (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)) = _
    rw [geo.unstable_zero]
    ring
  have hprofile : ∀ y ∈ geo.transverseDomain,
      |(cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential y -
        geo.transverse y| ≤ geo.modulus (geo.transverse y) := by
    intro y hy
    have hsplit := geo.split 0 hzero y hy
    have hsplit' :
        |U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height + geo.transverse y)| ≤ geo.modulus (geo.transverse y) := by
      simpa [geo.unstable_zero, geo.modulus_zero] using hsplit
    rw [hplane]
    have hcancel :
        geo.transverse y +
            (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
              (geo.height + geo.transverse y)) - geo.transverse y =
          U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
            (geo.height + geo.transverse y) := by
      ring
    rw [hcancel]
    exact hsplit'
  refine ⟨hprofile, ?_⟩
  intro y hy
  have hyCompact : geo.transverse y < geo.compactRadius :=
    lt_of_lt_of_le hy geo.saddleRadius_le
  have hdomain : y ∈ geo.transverseDomain :=
    geo.compactSublevel_subset (subset_closure hyCompact)
  have hprofileY := hprofile y hdomain
  have hmodulus := geo.modulus_eighth (geo.transverse y)
    ⟨geo.transverse_nonneg y, le_of_lt hy⟩
  have habs := abs_le.mp hprofileY
  constructor <;> linarith [habs.1, habs.2, hmodulus]

end GKEK.Internal.Cusp

end
