/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.CuspSaddle
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspGeometry
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspSeparation
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCuspForce

/-!
# Frozen cusp-saddle hypotheses for the one-dimensional cusp example
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Examples.Cusp

/-- Section (sh:subsec:examples); this packages the geometry, separation, and force verification for
the one-dimensional example. -/
theorem cusp1dSaddle {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1} :
    GKEK.CuspSaddle hd GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ))
      (EuclideanSpace.single 0 1) := by
  obtain ⟨geo, hgeo⟩ := cusp1dGeometry (hd := hd)
  obtain ⟨sep, hsep⟩ := cusp1dSeparation geo hgeo
  obtain ⟨force, _⟩ := cusp1dForce geo hgeo
  rcases hsep with
    ⟨hsepChart, hsepHeight, hsepRadius, hsepDomain, _, hsepTransverse, _, _,
      hsepSaddleRadius, _, hgap, _, _⟩
  refine ⟨?data⟩
  refine ⟨geo.chart, geo.height, geo.radius, geo.compactRadius, geo.saddleRadius,
    geo.transverseDomain, geo.unstable, geo.transverse, geo.modulus, ?_⟩
  refine ⟨geo.radius_pos, geo.transverseDomain_open, geo.transverseDomain_convex,
    geo.zero_mem_transverseDomain, geo.unstable_convex, geo.transverse_convex,
    geo.unstable_nonneg, geo.transverse_nonneg, geo.unstable_zero, geo.transverse_zero,
    geo.modulus_monotone, geo.modulus_nonneg, geo.modulus_zero, geo.modulus_small,
    geo.split, geo.compactRadius_pos, geo.compactSublevel, geo.compactSublevel_subset,
    geo.saddleRadius_pos, geo.saddleRadius_le, geo.modulus_eighth, ?_⟩
  constructor
  · refine ⟨sep.separationGap, sep.areaScale, sep.separatingDomain,
      sep.separationGap_pos, sep.areaScale_pos, sep.qa_inside, sep.qb_outside,
      sep.separating_c1, sep.separating_area, ?_, ?_, ?_⟩
    · simpa only [hsepChart, hsepRadius, hsepDomain] using sep.separator_patch
    · simpa only [hsepChart, hsepRadius, hsepDomain] using sep.negative_slab_inside
    · simpa only [hsepChart, hsepHeight, hsepRadius, hsepDomain, hsepTransverse,
        hsepSaddleRadius, hgap] using sep.away_from_saddle
  · refine ⟨force.a₁, force.C, force.a₁_pos, force.a₁_lt, ?_, ?_⟩
    · intro σ hσ
      exact ⟨force.profile_monotone σ hσ, force.profile_integrable σ hσ⟩
    · simpa only [GKEK.Internal.Cusp.cuspMixedRemainder,
        GKEK.Internal.Cusp.cuspRemainder] using force.linear_force

end GKEK.Internal.Examples.Cusp

end
