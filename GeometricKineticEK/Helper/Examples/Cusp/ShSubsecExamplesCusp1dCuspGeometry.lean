/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.cusp1dU
public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Cusp geometry for the one-dimensional example
-/

@[expose] public section

open Filter Set Topology

namespace GKEK.Internal.Examples.Cusp

private abbrev Cusp1dTransverse := EuclideanSpace ℝ (Fin 0)

private theorem cusp1dTransverse_eq_zero (y : Cusp1dTransverse) : y = 0 := by
  ext i
  exact Fin.elim0 i

private theorem cusp1dNorm_eq_abs (q : GKEK.Pos 1) : ‖q‖ = |q.ofLp 0| := by
  have hsq := EuclideanSpace.norm_sq_eq q
  rw [Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
  have habs : |q.ofLp 0| ^ 2 = (q.ofLp 0) ^ 2 := sq_abs _
  nlinarith only [hsq, habs, norm_nonneg q, abs_nonneg (q.ofLp 0)]

private def cusp1dChartLinearMap : GKEK.Pos 1 →ₗ[ℝ] GKEK.Chart 0 where
  toFun q := WithLp.toLp 2 (q.ofLp 0, (0 : Cusp1dTransverse))
  map_add' q r := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp
    · exact Subsingleton.elim _ _
  map_smul' c q := by
    apply (WithLp.ext_iff 2).2
    apply Prod.ext
    · simp
    · exact Subsingleton.elim _ _

private def cusp1dChartLinearIsometry : GKEK.Pos 1 →ₗᵢ[ℝ] GKEK.Chart 0 where
  toLinearMap := cusp1dChartLinearMap
  norm_map' q := by
    simp [cusp1dChartLinearMap, cusp1dNorm_eq_abs]

private theorem cusp1dChartLinearIsometry_surjective :
    Function.Surjective cusp1dChartLinearIsometry := by
  intro x
  refine ⟨EuclideanSpace.single 0 x.ofLp.1, ?_⟩
  apply (WithLp.ext_iff 2).2
  apply Prod.ext
  · simp [cusp1dChartLinearIsometry, cusp1dChartLinearMap]
  · exact Subsingleton.elim _ _

private noncomputable def cusp1dChartLinearEquiv : GKEK.Pos 1 ≃ₗᵢ[ℝ] GKEK.Chart 0 :=
  LinearIsometryEquiv.ofSurjective cusp1dChartLinearIsometry cusp1dChartLinearIsometry_surjective

private noncomputable def cusp1dChart : GKEK.Pos 1 ≃ᵃⁱ[ℝ] GKEK.Chart 0 :=
  cusp1dChartLinearEquiv.toAffineIsometryEquiv

private theorem cusp1dChart_symm (s : ℝ) :
    cusp1dChart.symm (WithLp.toLp 2 (s, (0 : Cusp1dTransverse))) =
      EuclideanSpace.single 0 s := by
  apply cusp1dChart.injective
  simp [cusp1dChart, cusp1dChartLinearEquiv, cusp1dChartLinearIsometry,
    cusp1dChartLinearMap]

private theorem cusp1dUnstable_convex :
    ConvexOn ℝ Set.univ (fun s : ℝ => 2 * |s|) := by
  convert (convexOn_univ_norm (E := ℝ)).smul
    (c := (2 : ℝ)) (by norm_num) using 1

private theorem cusp1dTransverse_convex :
    ConvexOn ℝ Set.univ (fun _ : Cusp1dTransverse => (0 : ℝ)) := by
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  simp

private theorem cusp1dModulus_monotone :
    MonotoneOn (fun t : ℝ => t ^ 2 / 4) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  dsimp only
  apply div_le_div_of_nonneg_right _ (by norm_num : 0 ≤ (4 : ℝ))
  nlinarith only [hx, hxy]

private theorem cusp1dModulus_small :
    Filter.Tendsto (fun t : ℝ => (t ^ 2 / 4) / t)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
  have hlinear : Filter.Tendsto (fun t : ℝ => t / 4)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
    have hid : Filter.Tendsto (id : ℝ → ℝ) (nhds 0) (nhds 0) := tendsto_id
    simpa using
      (hid.div_const (4 : ℝ)).mono_left
        (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))
  apply Filter.Tendsto.congr' ?_ hlinear
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  field_simp

private theorem cusp1dPotential_single (s : ℝ) :
    GKEK.cusp1dU (EuclideanSpace.single 0 s : GKEK.Pos 1) =
      1 - 2 * |s| + s ^ 2 := by
  change (|s| - 1) ^ 2 = 1 - 2 * |s| + s ^ 2
  calc
    (|s| - 1) ^ 2 = 1 - 2 * |s| + |s| ^ 2 := by ring
    _ = 1 - 2 * |s| + s ^ 2 := by rw [sq_abs]

private theorem cusp1dPotential_chart (s : ℝ) :
    GKEK.cusp1dU (cusp1dChart.symm (WithLp.toLp 2 (s, (0 : Cusp1dTransverse)))) =
      1 - 2 * |s| + s ^ 2 := by
  rw [cusp1dChart_symm, cusp1dPotential_single]

private theorem cusp1dSplit_bound (s : ℝ) (y : Cusp1dTransverse)
    (hy : y ∈ ({0} : Set Cusp1dTransverse)) :
    |GKEK.cusp1dU (cusp1dChart.symm (WithLp.toLp 2 (s, y))) -
      (1 - (2 * |s|) + 0)| ≤ (2 * |s|) ^ 2 / 4 + (0 : ℝ) ^ 2 / 4 := by
  have hy0 : y = 0 := by simpa using hy
  subst y
  rw [cusp1dChart_symm, cusp1dPotential_single]
  have hleft : |(1 - 2 * |s| + s ^ 2) - (1 - 2 * |s| + 0)| = s ^ 2 := by
    rw [show (1 - 2 * |s| + s ^ 2) - (1 - 2 * |s| + 0) = s ^ 2 by ring]
    exact abs_of_nonneg (sq_nonneg s)
  have hright : (2 * |s|) ^ 2 / 4 + (0 : ℝ) ^ 2 / 4 = s ^ 2 := by
    calc
      (2 * |s|) ^ 2 / 4 + (0 : ℝ) ^ 2 / 4 = |s| ^ 2 := by ring
      _ = s ^ 2 := sq_abs s
  rw [hleft, hright]

/-- Section (sh:subsec:examples): the one-dimensional potential has the fixed identity-chart cusp
geometry used by the separation and force examples. -/
theorem cusp1dGeometry {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1} :
    ∃ geo : GKEK.Internal.Cusp.CuspGeometryData hd GKEK.cusp1dU,
      geo.height = 1 ∧ geo.radius = 1 ∧
      geo.transverseDomain = ({0} : Set (EuclideanSpace ℝ (Fin 0))) ∧
      geo.unstable = (fun s : ℝ => 2 * |s|) ∧
      geo.transverse = (fun _ : EuclideanSpace ℝ (Fin 0) => 0) ∧
      geo.modulus = (fun t : ℝ => t ^ 2 / 4) ∧
      geo.compactRadius = 1 ∧ geo.saddleRadius = 1 / 2 ∧
      (∀ s : ℝ, geo.chart.symm (WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))) =
        EuclideanSpace.single 0 s) ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ y ∈ geo.transverseDomain,
        GKEK.Internal.Cusp.cuspRemainder geo.chart GKEK.cusp1dU geo.height
          geo.unstable geo.transverse s y = s ^ 2) := by
  have hzero : ({0} : Set Cusp1dTransverse) = Set.univ := by
    ext y
    simp [cusp1dTransverse_eq_zero]
  refine ⟨{
    chart := cusp1dChart
    height := 1
    radius := 1
    radius_pos := by norm_num
    transverseDomain := {0}
    transverseDomain_open := by rw [hzero]; exact isOpen_univ
    transverseDomain_convex := convex_singleton 0
    zero_mem_transverseDomain := Set.mem_singleton 0
    unstable := fun s => 2 * |s|
    transverse := fun _ => 0
    modulus := fun t => t ^ 2 / 4
    unstable_convex := cusp1dUnstable_convex
    transverse_convex := cusp1dTransverse_convex
    unstable_nonneg := by intro s; positivity
    transverse_nonneg := by intro y; norm_num
    unstable_zero := by norm_num
    transverse_zero := by norm_num
    modulus_monotone := cusp1dModulus_monotone
    modulus_nonneg := by intro t ht; positivity
    modulus_zero := by norm_num
    modulus_small := cusp1dModulus_small
    split := by
      intro s hs y hy
      exact cusp1dSplit_bound s y hy
    compactRadius := 1
    compactRadius_pos := by norm_num
    compactSublevel := by
      simp
    compactSublevel_subset := by
      intro y _hy
      have hy0 : y = (0 : Cusp1dTransverse) := cusp1dTransverse_eq_zero y
      simp [hy0]
    saddleRadius := 1 / 2
    saddleRadius_pos := by norm_num
    saddleRadius_le := by norm_num
    modulus_eighth := by
      intro t ht
      have ht0 := ht.1
      have ht1 := ht.2
      change 0 ≤ t at ht0
      change t ≤ 1 / 2 at ht1
      nlinarith only [ht0, ht1]
  }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cusp1dChart_symm, ?_⟩
  intro s _hs y hy
  have hy0 : y = (0 : Cusp1dTransverse) := cusp1dTransverse_eq_zero y
  subst y
  change GKEK.cusp1dU (cusp1dChart.symm (WithLp.toLp 2 (s, (0 : Cusp1dTransverse)))) -
    (1 - (2 * |s|) + 0) = s ^ 2
  rw [cusp1dPotential_chart]
  ring

end GKEK.Internal.Examples.Cusp
