/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.LinearAlgebra.Basis.SMul

/-! # Orthonormal frame completion with prescribed orientation -/

@[expose] public section

namespace GKEK.Internal.Examples.Std

/-- Complete a unit vector to an orthonormal frame for the chart. -/
theorem orthonormalFrameCompletion {N : ℕ} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (hN : 1 ≤ N)
    (b : OrthonormalBasis (Fin (N + 1)) ℝ V) (n : V) (hn : ‖n‖ = 1) :
    ∃ E : OrthonormalBasis (Fin N) ℝ (ℝ ∙ n)ᗮ,
      b.toBasis.det (Fin.cons n (fun i => (E i : V))) = 1 := by
  have hdim : Module.finrank ℝ V = N + 1 := by
    rw [Module.finrank_eq_card_basis b.toBasis]
    simp
  let hdimFact : Fact (Module.finrank ℝ V = N + 1) := ⟨hdim⟩
  let hfd : FiniteDimensional ℝ V :=
    @FiniteDimensional.of_fact_finrank_eq_succ ℝ V _ _ _ N hdimFact
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  let E₀ : OrthonormalBasis (Fin N) ℝ (ℝ ∙ n)ᗮ :=
    @OrthonormalBasis.fromOrthogonalSpanSingleton ℝ _ V _ _ N hdimFact n hn0
  let v : Fin (N + 1) → V := Fin.cons n (fun i => (E₀ i : V))
  have hv : Orthonormal ℝ v := by
    change Orthonormal ℝ (Matrix.vecCons n fun i => (E₀ i : V))
    rw [orthonormal_vecCons_iff]
    refine ⟨hn, ?_, E₀.orthonormal⟩
    intro i
    have hi : (E₀ i : V) ∈ (ℝ ∙ n)ᗮ := (E₀ i).property
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hi
    exact hi
  have hcard : Module.finrank ℝ V = Fintype.card (Fin (N + 1)) := by
    simpa using hdim
  have hdom : Orthonormal ℝ (Set.univ.domRestrict v) := by
    exact hv.comp Subtype.val Subtype.val_injective
  obtain ⟨F, hF⟩ := @Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    ℝ inferInstance V inferInstance inferInstance hfd (Fin (N + 1)) inferInstance
    hcard v Set.univ hdom
  have hFv : (F : Fin (N + 1) → V) = v := by
    funext i
    exact hF i (Set.mem_univ i)
  have hdet : b.toBasis.det v = 1 ∨ b.toBasis.det v = -1 := by
    rw [← hFv]
    exact OrthonormalBasis.det_to_matrix_orthonormalBasis_real b F
  rcases hdet with hdet | hdet
  · exact ⟨E₀, by simpa [v] using hdet⟩
  · have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one hN
    let i₀ : Fin N := ⟨0, hNpos⟩
    let j : Fin (N + 1) := Fin.succ i₀
    let uNeg : ℝˣ := Units.mk0 (-1) (by norm_num)
    have huNeg : uNeg = (-1 : ℝˣ) := by
      ext
      simp [uNeg]
    let wTail : Fin N → ℝˣ := fun i => if i = i₀ then uNeg else 1
    let wFull : Fin (N + 1) → ℝˣ :=
      Function.update (fun _ : Fin (N + 1) => (1 : ℝˣ)) j uNeg
    have hTailOrtho : Orthonormal ℝ (E₀.toBasis.unitsSMul wTail) := by
      apply E₀.orthonormal.orthonormal_of_forall_eq_or_eq_neg
      intro i
      rw [Module.Basis.unitsSMul_apply]
      by_cases hi : i = i₀
      · subst i
        simp [wTail, uNeg]
      · simp [wTail, hi]
    let B₀ : Module.Basis (Fin (N + 1)) ℝ V := F.toBasis
    let B₁ : Module.Basis (Fin (N + 1)) ℝ V := B₀.unitsSMul wFull
    let L : V ≃ₗ[ℝ] V := B₀.equiv B₁ (Equiv.refl _)
    have hprod : ∏ k : Fin (N + 1), wFull k = -1 := by
      rw [Finset.prod_update_of_mem (Finset.mem_univ j)]
      simp [huNeg]
    have hprodReal : ∏ k : Fin (N + 1), (wFull k : ℝ) = -1 := by
      simpa using congrArg (fun u : ℝˣ => (u : ℝ)) hprod
    have h0j : (0 : Fin (N + 1)) ≠ j := (Fin.succ_ne_zero i₀).symm
    have hw0 : wFull (0 : Fin (N + 1)) = 1 := by
      simp [wFull, Function.update_of_ne h0j]
    have hwTail : ∀ i, wFull i.succ = wTail i := by
      intro i
      by_cases hi : i = i₀
      · subst i
        simp [wFull, wTail, j]
      · have hne : i.succ ≠ j := by
          intro h
          exact hi (Fin.succ_injective N h)
        simp [wFull, wTail, j, hi]
    let E₁ : OrthonormalBasis (Fin N) ℝ (ℝ ∙ n)ᗮ :=
      (E₀.toBasis.unitsSMul wTail).toOrthonormalBasis hTailOrtho
    have hE1 : ∀ i, (E₁ i : V) = (wTail i : ℝ) • (E₀ i : V) := by
      intro i
      change
        (((E₀.toBasis.unitsSMul wTail).toOrthonormalBasis hTailOrtho) i : V) =
          (wTail i : ℝ) • (E₀ i : V)
      rw [Module.Basis.coe_toOrthonormalBasis, Module.Basis.unitsSMul_apply]
      change (wTail i : ℝ) • (E₀ i : V) = (wTail i : ℝ) • (E₀ i : V)
      rfl
    have hdetL : LinearMap.det (L : V →ₗ[ℝ] V) = -1 := by
      rw [show (L : V →ₗ[ℝ] V) = (B₀.equiv B₁ (Equiv.refl _)).toLinearMap by rfl]
      rw [Module.Basis.det_basis B₁ B₀]
      rw [Module.Basis.det_unitsSMul_self]
      exact hprodReal
    have hL : ∀ k, (L : V →ₗ[ℝ] V) (v k) = wFull k • v k := by
      intro k
      rw [← hFv]
      change (B₀.equiv B₁ (Equiv.refl _)) (B₀ k) = wFull k • B₀ k
      rw [Module.Basis.equiv_apply, Module.Basis.unitsSMul_apply]
      rfl
    have hframe :
        (L : V →ₗ[ℝ] V) ∘ v = Fin.cons n (fun i => (E₁ i : V)) := by
      funext k
      refine Fin.cases ?_ (fun i => ?_) k
      · simp only [Function.comp_apply, Fin.cons_zero]
        rw [hL]
        rw [hw0]
        simp [v]
      · simp only [Function.comp_apply, Fin.cons_succ]
        rw [hL]
        rw [hwTail i, hE1 i]
        change (wTail i : ℝ) • (E₀ i : V) = (wTail i : ℝ) • (E₀ i : V)
        rfl
    have hnewdet : b.toBasis.det (Fin.cons n (fun i => (E₁ i : V))) = 1 := by
      rw [← hframe, Module.Basis.det_comp, hdetL, hdet]
      ring
    exact ⟨E₁, hnewdet⟩

end GKEK.Internal.Examples.Std
