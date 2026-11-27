/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.IsC1Domain

/-!
# Finite chart localization for Gauss–Green
-/

@[expose] public noncomputable section

open Set Topology
open scoped Manifold

namespace GKEK.Internal.Std

private structure GaussGreenBoundaryChartData
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (O : Set E) (x : E) where
  Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m
  h : EuclideanSpace ℝ (Fin m) → ℝ
  smooth : ContDiff ℝ 1 h
  V : Set E
  hV : V ∈ 𝓝 x
  chart : ∀ y ∈ V,
    (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
    (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)

/-- A step in the proof of the divergence theorem on one-sided C¹ domains. A compactly supported C¹
vector field splits into finitely many compactly supported C¹ pieces, each supported in the
interior, exterior, or one local graph chart of the C¹ domain boundary. -/
theorem gaussGreenFiniteChartLocalization
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (O : Set E)
    (hO : GKEK.IsC1Domain O hm) (X : E → E) (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) :
    ∃ (n : ℕ) (Y : Fin n → E → E), (∀ x, X x = ∑ i, Y i x) ∧
      ∀ i, ContDiff ℝ 1 (Y i) ∧ HasCompactSupport (Y i) ∧
        (tsupport (Y i) ⊆ O ∨ tsupport (Y i) ⊆ (closure O)ᶜ ∨
          ∃ (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
            (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E),
            IsOpen V ∧ ContDiff ℝ 1 h ∧ tsupport (Y i) ⊆ V ∧
              ∀ y ∈ V,
                (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
                (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) := by
  classical
  rcases hO with ⟨hOopen, hOboundary⟩
  have hData (z : frontier O) :
      Nonempty (GaussGreenBoundaryChartData (m := m) O z.1) := by
    obtain ⟨Ψ, h, hh, V, hV, hchart⟩ := hOboundary z.1 z.2
    exact ⟨⟨Ψ, h, hh, V, hV, hchart⟩⟩
  let Index := Bool ⊕ (Σ z : frontier O, GaussGreenBoundaryChartData (m := m) O z.1)
  let U : Index → Set E := fun i =>
    match i with
    | Sum.inl true => O
    | Sum.inl false => (closure O)ᶜ
    | Sum.inr z => interior z.2.V
  have hU : ∀ i, IsOpen (U i) := by
    intro i
    cases i with
    | inl b =>
        cases b
        · change IsOpen ((closure O)ᶜ)
          exact isClosed_closure.isOpen_compl
        · simpa [U] using hOopen
    | inr z => exact isOpen_interior
  have hcover : tsupport X ⊆ ⋃ i, U i := by
    intro x hx
    by_cases hxO : x ∈ O
    · exact mem_iUnion.mpr ⟨Sum.inl true, hxO⟩
    by_cases hxcl : x ∈ closure O
    · have hxfc : x ∈ frontier O := by
        rw [frontier_eq_closure_inter_closure]
        exact ⟨hxcl, subset_closure hxO⟩
      let z : frontier O := ⟨x, hxfc⟩
      let d : GaussGreenBoundaryChartData (m := m) O z.1 := Classical.choice (hData z)
      refine mem_iUnion.mpr ⟨Sum.inr ⟨z, d⟩, ?_⟩
      change x ∈ interior d.V
      exact mem_interior_iff_mem_nhds.mpr d.hV
    · exact mem_iUnion.mpr ⟨Sum.inl false, hxcl⟩
  obtain ⟨s, hs⟩ := hXs.elim_finite_subcover U hU hcover
  have hs' : tsupport X ⊆ ⋃ i : s, U i := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hxi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (𝓘(ℝ, E)) (isClosed_tsupport (f := X)) (fun i : s => U i) (fun i => hU i) hs'
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let Y : Fin n → E → E := fun i x => ρ (e.symm i) x • X x
  have hcoeff {x : E} (hx : x ∈ tsupport X) :
      (∑ i : Fin n, ρ (e.symm i) x) = 1 := by
    have hsum : (∑ i : Fin n, ρ (e.symm i) x) = ∑ j : s, ρ j x :=
      Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
    rw [hsum]
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx
  have hdecomp : ∀ x, X x = ∑ i : Fin n, Y i x := by
    intro x
    by_cases hx : x ∈ tsupport X
    · simp only [Y, ← Finset.sum_smul, hcoeff hx, one_smul]
    · have hX0 : X x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [Y, hX0]
  refine ⟨n, Y, hdecomp, ?_⟩
  intro i
  let j := e.symm i
  have hYsmooth : ContDiff ℝ 1 (Y i) := by
    dsimp [Y, j]
    exact ((ρ (e.symm i)).contMDiff.contDiff.of_le (by simp)).smul hX
  have hYcompact : HasCompactSupport (Y i) := by
    dsimp [Y, j]
    exact hXs.smul_left
  refine ⟨hYsmooth, hYcompact, ?_⟩
  cases hidx : e.symm i with
  | mk j hj =>
      have hYsupport : tsupport (Y i) ⊆ U j := by
        dsimp [Y]
        rw [hidx]
        exact (tsupport_smul_subset_left _ _).trans (hρ ⟨j, hj⟩)
      cases j with
      | inl b =>
          cases b
          · exact Or.inr (Or.inl (by simpa [U] using hYsupport))
          · exact Or.inl (by simpa [U] using hYsupport)
      | inr z =>
          refine Or.inr (Or.inr ⟨z.2.Ψ, z.2.h, interior z.2.V, isOpen_interior,
            z.2.smooth, ?_, ?_⟩)
          · simpa [U] using hYsupport
          · intro y hy
            exact z.2.chart y (interior_subset hy)

end GKEK.Internal.Std

end
