/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.Implicit
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Convex.PathConnected

/-!
# Local connectivity of a regular strict sublevel
-/

@[expose] public section

open Set Topology

namespace GKEK.Internal.Examples.Std

/-- At a point where the derivative of a `C¹` scalar function is nonzero, every neighborhood contains an
open neighborhood whose intersection with the strict sublevel is connected and nonempty. -/
theorem implicitFunctionLocalConnectivity {n : ℕ} (H : EuclideanSpace ℝ (Fin n) → ℝ)
    (Y : EuclideanSpace ℝ (Fin n)) (hH : ContDiffAt ℝ 1 H Y)
    (hgrad : fderiv ℝ H Y ≠ 0) :
    ∀ Nbh ∈ 𝓝 Y, ∃ V : Set (EuclideanSpace ℝ (Fin n)), IsOpen V ∧ Y ∈ V ∧ V ⊆ Nbh ∧
      IsConnected (V ∩ {x | H x < H Y}) ∧ (V ∩ {x | H x < H Y}).Nonempty := by
  intro Nbh hNbh
  have hstrict : HasStrictFDerivAt H (fderiv ℝ H Y) Y :=
    hH.hasStrictFDerivAt_fderiv (by norm_num)
  have hgrad' : (fderiv ℝ H Y).toLinearMap ≠ 0 := by
    intro h
    apply hgrad
    ext x
    have hx := congrArg (fun f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ => f x) h
    simpa using hx
  have hrange : (fderiv ℝ H Y).range = ⊤ :=
    Module.Dual.range_eq_top_of_ne_zero hgrad'
  let K := (fderiv ℝ H Y).ker
  let e := hstrict.implicitToOpenPartialHomeomorph H (fderiv ℝ H Y) hrange
  let p : ℝ × K := (H Y, 0)
  have hYsource : Y ∈ e.source := hstrict.mem_implicitToOpenPartialHomeomorph_source hrange
  have hpTarget : p ∈ e.target := by
    exact hstrict.mem_implicitToOpenPartialHomeomorph_target hrange
  have heY : e Y = p := by
    simp [e, p]
  have hsY : e.symm p = Y := by
    rw [← heY]
    exact e.left_inv hYsource
  rcases mem_nhds_iff.mp hNbh with ⟨U, hUN, hUopen, hYU⟩
  have hOopen : IsOpen (e.target ∩ e.symm ⁻¹' U) := e.isOpen_inter_preimage_symm hUopen
  have hpO : p ∈ e.target ∩ e.symm ⁻¹' U := by
    exact ⟨hpTarget, by change e.symm p ∈ U; rw [hsY]; exact hYU⟩
  rcases Metric.mem_nhds_iff.mp (hOopen.mem_nhds hpO) with ⟨r, hr, hrball⟩
  let B : Set (ℝ × K) := Metric.ball p r
  let V : Set (EuclideanSpace ℝ (Fin n)) := e.symm '' B
  have hBtarget : B ⊆ e.target := fun z hz => (hrball hz).1
  have hVopen : IsOpen V := by
    apply e.isOpen_image_symm_of_subset_target Metric.isOpen_ball
    exact hBtarget
  have hpB : p ∈ B := by
    simpa [B] using hr
  have hYV : Y ∈ V := by
    rw [← hsY]
    exact ⟨p, hpB, rfl⟩
  have hVN : V ⊆ Nbh := by
    rintro x ⟨z, hzB, rfl⟩
    exact hUN (hrball hzB).2
  let S : Set (ℝ × K) := B ∩ {z | z.1 < H Y}
  have hSconv : Convex ℝ S := by
    have hhalf : Convex ℝ {z : ℝ × K | z.1 < H Y} := by
      change Convex ℝ ((LinearMap.fst ℝ ℝ K : ℝ × K →ₗ[ℝ] ℝ) ⁻¹' Set.Iio (H Y))
      exact (convex_Iio (H Y)).linear_preimage (LinearMap.fst ℝ ℝ K)
    change Convex ℝ (B ∩ {z : ℝ × K | z.1 < H Y})
    exact (convex_ball p r).inter hhalf
  have hSne : S.Nonempty := by
    refine ⟨(H Y - r / 2, 0), ?_⟩
    constructor
    · change dist (H Y - r / 2, (0 : K)) p < r
      rw [dist_prod_same_right, Real.dist_eq]
      rw [show (H Y - r / 2) - H Y = -(r / 2) by ring, abs_neg,
        abs_of_pos (by positivity : 0 < r / 2)]
      exact half_lt_self hr
    · change H Y - r / 2 < H Y
      linarith
  have hStarget : S ⊆ e.target := by
    intro z hz
    exact hBtarget hz.1
  have hSconn : IsConnected (e.symm '' S) :=
    (hSconv.isPathConnected hSne).isConnected.image e.symm (e.continuousOn_symm.mono hStarget)
  have hEq : V ∩ {x | H x < H Y} = e.symm '' S := by
    ext x
    constructor
    · rintro ⟨⟨z, hzB, rfl⟩, hx⟩
      change H (e.symm z) < H Y at hx
      have hztarget : z ∈ e.target := hBtarget hzB
      have hmap : e (e.symm z) = z := e.right_inv hztarget
      have hfst := hstrict.implicitToOpenPartialHomeomorph_fst hrange (e.symm z)
      rw [hmap] at hfst
      refine ⟨z, ⟨hzB, ?_⟩, rfl⟩
      change z.1 < H Y
      simpa only [← hfst] using hx
    · rintro ⟨z, ⟨hzB, hzlt⟩, rfl⟩
      change z.1 < H Y at hzlt
      have hztarget : z ∈ e.target := hBtarget hzB
      have hmap : e (e.symm z) = z := e.right_inv hztarget
      have hfst := hstrict.implicitToOpenPartialHomeomorph_fst hrange (e.symm z)
      rw [hmap] at hfst
      refine ⟨⟨z, hzB, rfl⟩, ?_⟩
      change H (e.symm z) < H Y
      simpa only [hfst] using hzlt
  refine ⟨V, hVopen, hYV, hVN, ?_, ?_⟩
  · rw [hEq]
    exact hSconn
  · rw [hEq]
    rcases hSne with ⟨z, hz⟩
    exact ⟨e.symm z, z, hz, rfl⟩

end GKEK.Internal.Examples.Std
