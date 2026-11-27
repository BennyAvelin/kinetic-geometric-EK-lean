/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqPlaneProfileComparison
public import GeometricKineticEK.Helper.Cusp.ShLemGibbs

/-!
# Gibbs estimates on the saddle plane
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cusp

/-- The cusp specialization step in the proof of Lemma (sh:lem:gibbs). Specializes the transverse
Gibbs estimates to the saddle-plane potential. -/
theorem cuspPlaneGibbsSpecialization {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (geo : CuspGeometryData hd U) (hU : LocallyLipschitz U) :
    ∃ S : CuspGibbsSetup (d - 1),
      S.G = geo.transverse ∧ S.rstar = geo.saddleRadius ∧
      S.Y₀ = geo.transverseDomain ∧
      S.W = (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential ∧
      (∃ c C ε₀, 0 < c ∧ 0 < C ∧ 0 < ε₀ ∧
        (∀ ε ∈ Ioo 0 ε₀,
          c * ε ^ (d - 1) ≤ cuspGibbsIntegral S S.G ε ∧
          cuspGibbsIntegral S S.W ε ≤ C * cuspGibbsIntegral S S.G ε) ∧
        Filter.Tendsto
          (fun ε => cuspGibbsIntegral S S.W ε / cuspGibbsIntegral S S.G ε)
          (nhdsWithin 0 (Ioi 0)) (nhds 1) ∧
        ∀ ε ∈ Ioo 0 ε₀, ∀ T, 0 ≤ T →
          cuspTransverseTail S ε T ≤ C * Real.exp (-T / 2)) ∧
      (∀ t, t < 7 * S.rstar / 8 →
        IsCompact {z : EuclideanSpace ℝ (Fin (d - 1)) × EuclideanSpace ℝ (Fin (d - 1)) |
          z.1 ∈ closure (cuspGibbsWell S) ∧ cuspTransverseEnergy S.W z.1 z.2 ≤ t} ∧
        {z | z.1 ∈ closure (cuspGibbsWell S) ∧
          cuspTransverseEnergy S.W z.1 z.2 ≤ t} ⊆ cuspGibbsWell S ×ˢ Set.univ) := by
  have hprofile := cuspPlaneProfileComparison hd U geo
  have htransverseContinuous : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hUcontinuous : Continuous U := LocallyLipschitz.continuous hU
  have hplaneCoordinates :
      Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
        geo.chart.symm (WithLp.toLp 2 (0, y))) := by
    exact geo.chart.symm.continuous.comp (by fun_prop)
  have hplanePotentialContinuous :
      Continuous (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential := by
    change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.transverse y +
        (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)))
    exact htransverseContinuous.add
      ((hUcontinuous.comp hplaneCoordinates).sub
        (continuous_const.add htransverseContinuous))
  have hsublevel_subset :
      {y : EuclideanSpace ℝ (Fin (d - 1)) |
        y ∈ geo.transverseDomain ∧ geo.transverse y < geo.saddleRadius} ⊆
        {y | geo.transverse y < geo.compactRadius} := by
    intro y hy
    exact lt_of_lt_of_le hy.2 geo.saddleRadius_le
  have hclosure_subset :
      closure {y : EuclideanSpace ℝ (Fin (d - 1)) |
        y ∈ geo.transverseDomain ∧ geo.transverse y < geo.saddleRadius} ⊆
        closure {y | geo.transverse y < geo.compactRadius} :=
    closure_mono hsublevel_subset
  have hcompactSublevel : IsCompact
      (closure {y : EuclideanSpace ℝ (Fin (d - 1)) |
        y ∈ geo.transverseDomain ∧ geo.transverse y < geo.saddleRadius}) :=
    geo.compactSublevel.of_isClosed_subset isClosed_closure hclosure_subset
  have hcompactSublevelSubset :
      closure {y : EuclideanSpace ℝ (Fin (d - 1)) |
        y ∈ geo.transverseDomain ∧ geo.transverse y < geo.saddleRadius} ⊆
        geo.transverseDomain := by
    exact hclosure_subset.trans geo.compactSublevel_subset
  let S : CuspGibbsSetup (d - 1) :=
    { Y₀ := geo.transverseDomain
      G := geo.transverse
      rstar := geo.saddleRadius
      omega := geo.modulus
      W := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
      Y₀_open := geo.transverseDomain_open
      Y₀_convex := geo.transverseDomain_convex
      zero_mem_Y₀ := geo.zero_mem_transverseDomain
      G_convex := by
        constructor
        · exact geo.transverseDomain_convex
        · intro x hx y hy a b ha hb hab
          exact geo.transverse_convex.2 (Set.mem_univ x) (Set.mem_univ y)
            ha hb hab
      G_nonneg := fun y _ => geo.transverse_nonneg y
      G_zero := geo.transverse_zero
      rstar_pos := geo.saddleRadius_pos
      compactSublevel := hcompactSublevel
      compactSublevel_subset := hcompactSublevelSubset
      omega_zero := geo.modulus_zero
      omega_small := geo.modulus_small
      omega_eighth := geo.modulus_eighth
      W_near_continuous := by
        refine ⟨geo.transverseDomain, geo.transverseDomain_open, hcompactSublevelSubset, ?_⟩
        exact hplanePotentialContinuous.continuousOn
      W_modulus := by
        intro y hy
        exact hprofile.1 y (hcompactSublevelSubset hy) }
  obtain ⟨c, C, ε₀, hc, hC, hε₀, hbounds, hratio, htail, hcompact⟩ :=
    cuspGibbsBounds S
  refine ⟨S, rfl, rfl, rfl, rfl, ⟨c, C, ε₀, hc, hC, hε₀, ?_, hratio, htail⟩,
    hcompact⟩
  intro ε hε
  obtain ⟨hG, _hWlower, hWupper⟩ := hbounds ε hε
  exact ⟨hG, hWupper⟩

end GKEK.Internal.Cusp

end
