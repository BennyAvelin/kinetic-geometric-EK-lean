/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-! # Transporting an open partial diffeomorphism -/

@[expose] public section

open scoped Manifold
open Set

namespace GKEK.Internal.Diffusive

/-- The access tube step in the proof of Lemma (cg:lem:component-access): transport the open partial
diffeomorphism and its inverse through a continuous linear equivalence, retaining the original map
on the transported points. -/
theorem accessTubeTransportInverse {X X' F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup X'] [NormedSpace ℝ X'] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : X ≃L[ℝ] X') (K : Set X) (T : X → F)
    (Φ : PartialDiffeomorph (𝓘(ℝ, X)) (𝓘(ℝ, F)) X F (⊤ : ℕ∞))
    (hK : K ⊆ Φ.source) (hΦ : (⇑Φ : X → F) = T) :
    ∃ Ψ : X' → F, ∃ Ψinv : F → X', ∃ O : Set X', ∃ V : Set F,
      IsOpen O ∧ IsOpen V ∧ e '' K ⊆ O ∧ MapsTo Ψ O V ∧ MapsTo Ψinv V O ∧
      (∀ c ∈ O, Ψinv (Ψ c) = c) ∧ (∀ x ∈ V, Ψ (Ψinv x) = x) ∧
      ContDiffOn ℝ 1 Ψ O ∧ ContDiffOn ℝ 1 Ψinv V ∧ (∀ p, Ψ (e p) = T p) := by
  let O : Set X' := e.symm ⁻¹' Φ.source
  let V : Set F := Φ.target
  let Ψ : X' → F := Φ ∘ e.symm
  let Ψinv : F → X' := e ∘ Φ.symm
  have hO : IsOpen O := Φ.open_source.preimage e.symm.continuous
  have hV : IsOpen V := Φ.open_target
  have heK : e '' K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    change e.symm (e x) ∈ Φ.source
    rw [e.symm_apply_apply]
    exact hK hx
  have hΨ : MapsTo Ψ O V := by
    intro c hc
    change Φ (e.symm c) ∈ Φ.target
    exact Φ.map_source hc
  have hΨinv : MapsTo Ψinv V O := by
    intro x hx
    change e (Φ.symm x) ∈ e.symm ⁻¹' Φ.source
    simp only [mem_preimage]
    rw [e.symm_apply_apply]
    exact Φ.map_target hx
  have hLeft : ∀ c ∈ O, Ψinv (Ψ c) = c := by
    intro c hc
    change e ((Φ.toPartialEquiv).symm ((Φ.toPartialEquiv) (e.symm c))) = c
    rw [(Φ.toPartialEquiv).left_inv hc, e.apply_symm_apply]
  have hRight : ∀ x ∈ V, Ψ (Ψinv x) = x := by
    intro x hx
    change Φ (e.symm (e (Φ.symm x))) = x
    rw [e.symm_apply_apply]
    exact Φ.right_inv hx
  have hΦsmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Φ : X → F) Φ.source :=
    (contMDiffOn_iff_contDiffOn).mp Φ.contMDiffOn_toFun
  have hΨsmooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψ O := by
    change ContDiffOn ℝ (⊤ : ℕ∞) ((Φ : X → F) ∘ (e.symm : X' → X)) O
    exact hΦsmooth.comp e.symm.contDiff.contDiffOn (by
      intro c hc
      exact hc)
  have hΨinvSmooth : ContDiffOn ℝ (⊤ : ℕ∞) Ψinv V := by
    have hΦinvSmooth : ContDiffOn ℝ (⊤ : ℕ∞) (Φ.symm : F → X) V :=
      (contMDiffOn_iff_contDiffOn).mp Φ.symm.contMDiffOn_toFun
    change ContDiffOn ℝ (⊤ : ℕ∞) ((e : X → X') ∘ (Φ.symm : F → X)) V
    exact e.contDiff.comp_contDiffOn hΦinvSmooth
  have hΨsmoothOne : ContDiffOn ℝ 1 Ψ O := hΨsmooth.of_le (by simp)
  have hΨinvSmoothOne : ContDiffOn ℝ 1 Ψinv V := hΨinvSmooth.of_le (by simp)
  refine ⟨Ψ, Ψinv, O, V, hO, hV, heK, hΨ, hΨinv, hLeft, hRight,
    hΨsmoothOne, hΨinvSmoothOne, ?_⟩
  intro p
  change Φ (e.symm (e p)) = T p
  rw [e.symm_apply_apply]
  exact congrFun hΦ p

end GKEK.Internal.Diffusive
