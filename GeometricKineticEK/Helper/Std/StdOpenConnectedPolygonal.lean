/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.UnitInterval
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Polygonal paths in open connected sets

The standard-fact adapter polygonal connectivity of open connected sets extracts a finite polygonal
path inside an open connected subset of a finite dimensional real inner product space. -/

@[expose] public section

open Set
open scoped unitInterval

namespace GKEK.Internal.Std

/-- Polygonal connectivity of open connected sets: every two points of an open connected subset of a
finite dimensional real inner product space are joined by a finite polygonal path contained in that
set. -/
theorem openConnectedPolygonal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (U : Set E) (hU : IsOpen U)
    (hconn : IsConnected U) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    ∃ N : ℕ, ∃ v : ℕ → E, v 0 = x ∧ v N = y ∧
      ∀ i < N, segment ℝ (v i) (v (i + 1)) ⊆ U := by
  have hPathConnected : IsPathConnected U := hU.isConnected_iff_isPathConnected.mp hconn
  let pathIn : JoinedIn U x y := hPathConnected.joinedIn x hx y hy
  let γ : Path x y := pathIn.somePath
  have hBalls : ∀ t : ↑unitInterval, ∃ r : ℝ, 0 < r ∧ Metric.ball (γ t) r ⊆ U := by
    intro t
    exact (Metric.isOpen_iff.mp hU) (γ t) (pathIn.somePath_mem t)
  let radius : ↑unitInterval → ℝ := fun t => Classical.choose (hBalls t)
  have hradius : ∀ t : ↑unitInterval, 0 < radius t := fun t => (Classical.choose_spec (hBalls t)).1
  have hradiusBall : ∀ t : ↑unitInterval, Metric.ball (γ t) (radius t) ⊆ U :=
    fun t => (Classical.choose_spec (hBalls t)).2
  let cover : ↑unitInterval → Set (↑unitInterval) := fun t => γ ⁻¹' Metric.ball (γ t) (radius t)
  have hcoverOpen : ∀ t : ↑unitInterval, IsOpen (cover t) := by
    intro t
    exact (Metric.isOpen_ball.preimage γ.continuous)
  have hcover : univ ⊆ ⋃ t : ↑unitInterval, cover t := by
    intro t _
    rw [mem_iUnion]
    refine ⟨t, ?_⟩
    change γ t ∈ Metric.ball (γ t) (radius t)
    exact Metric.mem_ball_self (hradius t)
  obtain ⟨τ, hτ0, hτmono, hτend, hτcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hcoverOpen hcover
  obtain ⟨N, hN⟩ := hτend
  let v : ℕ → E := fun n => γ (τ n)
  refine ⟨N, v, ?_, ?_, ?_⟩
  · change γ (τ 0) = x
    rw [hτ0]
    exact γ.source'
  · change γ (τ N) = y
    rw [hN N le_rfl]
    exact γ.target'
  · intro i hi
    obtain ⟨t, ht⟩ := hτcover i
    have hstep : τ i ≤ τ (i + 1) := hτmono (Nat.le_succ i)
    have hleft : τ i ∈ cover t := ht ⟨le_rfl, hstep⟩
    have hright : τ (i + 1) ∈ cover t := ht ⟨hstep, le_rfl⟩
    change γ (τ i) ∈ Metric.ball (γ t) (radius t) at hleft
    change γ (τ (i + 1)) ∈ Metric.ball (γ t) (radius t) at hright
    have hsegment : segment ℝ (γ (τ i)) (γ (τ (i + 1))) ⊆
        Metric.ball (γ t) (radius t) :=
      (convex_ball (γ t) (radius t)).segment_subset hleft hright
    simpa [v] using hsegment.trans (hradiusBall t)

end GKEK.Internal.Std
