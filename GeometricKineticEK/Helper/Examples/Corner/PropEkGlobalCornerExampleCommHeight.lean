/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.cornerU
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.commHeight
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Helper.Assembly.EncCommunicationHeight

/-!
# Communication height in the corner example
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Corner

private abbrev CornerPaths :=
  {σ : C(unitInterval, GKEK.Phase 1) //
    σ 0 = GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 ∧
      σ 1 = GKEK.Phase.mk (EuclideanSpace.single 0 1) 0}

private def cornerCoordinate (x : GKEK.Phase 1) : ℝ :=
  (WithLp.ofLp x).1 0

private theorem cornerU_continuous :
    Continuous (GKEK.cornerU : GKEK.Pos 1 → ℝ) := by
  change Continuous (fun q : GKEK.Pos 1 => |1 - WithLp.ofLp q 0 ^ 4|)
  fun_prop

private theorem corner_path_crosses_zero (σ : CornerPaths) :
    ∃ t : unitInterval, cornerCoordinate (σ.1 t) = 0 := by
  let f : unitInterval → ℝ := fun t => cornerCoordinate (σ.1 t)
  have hf : Continuous f := by
    dsimp [f, cornerCoordinate]
    fun_prop
  have hzero : f 0 = -1 := by
    dsimp [f, cornerCoordinate]
    rw [σ.2.1]
    simp [GKEK.Phase.mk]
  have hone : f 1 = 1 := by
    dsimp [f, cornerCoordinate]
    rw [σ.2.2]
    simp [GKEK.Phase.mk]
  have hmem : (0 : ℝ) ∈ Set.Icc (f 0) (f 1) := by
    rw [hzero, hone]
    norm_num
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Icc (a := (0 : unitInterval)) (b := 1)
      (by norm_num) hf.continuousOn hmem
  exact ⟨t, hft⟩

private theorem corner_path_height_ge_one (σ : CornerPaths) :
    1 ≤ ⨆ t : unitInterval, GKEK.ham GKEK.cornerU (σ.1 t) := by
  obtain ⟨t, ht⟩ := corner_path_crosses_zero σ
  have hq : (WithLp.ofLp (σ.1 t)).1 = 0 := by
    ext i
    fin_cases i
    simpa [cornerCoordinate] using ht
  have henergy : 1 ≤ GKEK.ham GKEK.cornerU (σ.1 t) := by
    change 1 ≤ GKEK.cornerU (WithLp.ofLp (σ.1 t)).1 +
      ‖(WithLp.ofLp (σ.1 t)).2‖ ^ 2 / 2
    rw [hq]
    have hp : 0 ≤ ‖(WithLp.ofLp (σ.1 t)).2‖ ^ 2 / 2 := by positivity
    simpa [GKEK.cornerU] using
      (le_add_of_nonneg_right hp : 1 ≤ 1 + ‖(WithLp.ofLp (σ.1 t)).2‖ ^ 2 / 2)
  have hpaths := GKEK.Internal.Assembly.communicationHeight_path_maximum
    GKEK.cornerU cornerU_continuous
    (GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0)
    (GKEK.Phase.mk (EuclideanSpace.single 0 1) 0)
  obtain ⟨hpathMax, _, _, _⟩ := hpaths
  obtain ⟨tmax, hmax⟩ := hpathMax ⟨σ.1, σ.2⟩
  have hbdd : BddAbove
      (Set.range fun s : unitInterval => GKEK.ham GKEK.cornerU (σ.1 s)) := by
    refine ⟨GKEK.ham GKEK.cornerU (σ.1 tmax), ?_⟩
    rintro y ⟨r, rfl⟩
    exact hmax r
  exact (henergy.trans (hmax t)).trans (le_ciSup hbdd tmax)

private noncomputable def cornerStraightPath : C(unitInterval, GKEK.Phase 1) :=
  ⟨fun t => GKEK.Phase.mk
      (AffineMap.lineMap (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1)
        (t : ℝ))
      (AffineMap.lineMap (0 : GKEK.Pos 1) 0 (t : ℝ)), by
    change Continuous (fun t : unitInterval =>
      WithLp.toLp 2
        (AffineMap.lineMap (EuclideanSpace.single 0 (-1)) (EuclideanSpace.single 0 1)
          (t : ℝ),
          AffineMap.lineMap (0 : GKEK.Pos 1) 0 (t : ℝ)))
    fun_prop⟩

private theorem cornerStraightPath_zero :
    cornerStraightPath 0 = GKEK.Phase.mk (EuclideanSpace.single 0 (-1)) 0 := by
  apply WithLp.ofLp_injective
  simp only [cornerStraightPath, ContinuousMap.coe_mk, Set.Icc.coe_zero,
    AffineMap.lineMap_apply_zero, GKEK.Phase.mk, WithLp.ofLp_toLp]

private theorem cornerStraightPath_one :
    cornerStraightPath 1 = GKEK.Phase.mk (EuclideanSpace.single 0 1) 0 := by
  apply WithLp.ofLp_injective
  simp only [cornerStraightPath, ContinuousMap.coe_mk, Set.Icc.coe_one,
    AffineMap.lineMap_apply_one, GKEK.Phase.mk, WithLp.ofLp_toLp]

private theorem cornerStraightPath_position (t : unitInterval) :
    (WithLp.ofLp (cornerStraightPath t)).1 =
      EuclideanSpace.single 0 (2 * (t : ℝ) - 1) := by
  ext i
  fin_cases i
  simp [cornerStraightPath, ContinuousMap.coe_mk, GKEK.Phase.mk,
    WithLp.ofLp_toLp, AffineMap.lineMap_apply_module]
  ring

private theorem cornerStraightPath_momentum (t : unitInterval) :
    (WithLp.ofLp (cornerStraightPath t)).2 = 0 := by
  simp [cornerStraightPath, ContinuousMap.coe_mk, GKEK.Phase.mk,
    WithLp.ofLp_toLp, AffineMap.lineMap_apply_module]

private noncomputable def cornerStraightPathEndpoints : CornerPaths :=
  ⟨cornerStraightPath, ⟨cornerStraightPath_zero, cornerStraightPath_one⟩⟩

private theorem cornerStraightPath_height_le_one :
    ∀ t : unitInterval, GKEK.ham GKEK.cornerU (cornerStraightPath t) ≤ 1 := by
  intro t
  let q : ℝ := 2 * (t : ℝ) - 1
  have ht₀ : 0 ≤ (t : ℝ) := t.property.1
  have ht₁ : (t : ℝ) ≤ 1 := t.property.2
  have hqlo : -1 ≤ q := by dsimp [q]; linarith
  have hqhi : q ≤ 1 := by dsimp [q]; linarith
  have hqabs : |q| ≤ 1 := abs_le.mpr ⟨hqlo, hqhi⟩
  have hqpow : q ^ 4 ≤ 1 := by
    calc
      q ^ 4 = |q| ^ 4 := by
        rw [← abs_of_nonneg (show 0 ≤ q ^ 4 by positivity), abs_pow]
      _ ≤ 1 := pow_le_one₀ (abs_nonneg q) hqabs
  have hqpow_nonneg : 0 ≤ q ^ 4 := by positivity
  have habs : |1 - q ^ 4| = 1 - q ^ 4 :=
    abs_of_nonneg (by linarith)
  change GKEK.cornerU (WithLp.ofLp (cornerStraightPath t)).1 +
    ‖(WithLp.ofLp (cornerStraightPath t)).2‖ ^ 2 / 2 ≤ 1
  rw [cornerStraightPath_position, cornerStraightPath_momentum]
  simp only [GKEK.cornerU, PiLp.single_apply, ite_true, norm_zero]
  rw [show (2 * (t : ℝ) - 1) = q by rfl, habs]
  norm_num
  linarith

/-- The comm height step in the proof of Proposition (prop:ek-global-corner-example), sourced: the
two corner minima have communication height one. -/
theorem commHeight :
    let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
    let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
    GKEK.Raw.commHeight GKEK.cornerU
      (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) = 1 := by
  dsimp only
  let qa : GKEK.Pos 1 := EuclideanSpace.single 0 (-1)
  let qb : GKEK.Pos 1 := EuclideanSpace.single 0 1
  have hlower :
      1 ≤ GKEK.Raw.commHeight GKEK.cornerU
        (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) := by
    rw [GKEK.Raw.commHeight]
    change 1 ≤ sInf (Set.range fun σ : CornerPaths =>
      ⨆ t : unitInterval, GKEK.ham GKEK.cornerU (σ.1 t))
    apply le_csInf
    · refine ⟨(⨆ t : unitInterval,
          GKEK.ham GKEK.cornerU (cornerStraightPath t)), ?_⟩
      exact ⟨cornerStraightPathEndpoints, rfl⟩
    · intro y hy
      rcases hy with ⟨σ, rfl⟩
      exact corner_path_height_ge_one σ
  have hupper :
      GKEK.Raw.commHeight GKEK.cornerU
        (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) ≤ 1 := by
    rw [GKEK.Raw.commHeight]
    change sInf (Set.range fun σ : CornerPaths =>
      ⨆ t : unitInterval, GKEK.ham GKEK.cornerU (σ.1 t)) ≤ 1
    have hbdd : BddBelow (Set.range fun σ : CornerPaths =>
        ⨆ t : unitInterval, GKEK.ham GKEK.cornerU (σ.1 t)) := by
      refine ⟨1, ?_⟩
      rintro y ⟨σ, rfl⟩
      exact corner_path_height_ge_one σ
    calc
      sInf (Set.range fun σ : CornerPaths =>
          ⨆ t : unitInterval, GKEK.ham GKEK.cornerU (σ.1 t)) ≤
          ⨆ t : unitInterval, GKEK.ham GKEK.cornerU (cornerStraightPath t) :=
        csInf_le hbdd ⟨cornerStraightPathEndpoints, rfl⟩
      _ ≤ 1 := ciSup_le cornerStraightPath_height_le_one
  exact le_antisymm hupper hlower

end GKEK.Internal.Examples.Corner

end
