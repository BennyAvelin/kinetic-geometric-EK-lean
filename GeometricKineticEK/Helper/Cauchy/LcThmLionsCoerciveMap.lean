/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The Riesz map associated to a coercive bilinear form
-/

@[expose] public section

namespace GKEK.Internal.Cauchy

private noncomputable def lionsContinuousSection
    {H Φ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (E : H →ₗ[ℝ] Φ →ₗ[ℝ] ℝ)
    (hsection : ∀ φ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |E h φ| ≤ C * ‖h‖)
    (φ : Φ) : H →L[ℝ] ℝ :=
  (E.flip φ).mkContinuous (Classical.choose (hsection φ)) (by
    intro h
    simpa [LinearMap.flip_apply] using (Classical.choose_spec (hsection φ)).2 h)

private theorem lionsContinuousSection_apply
    {H Φ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (E : H →ₗ[ℝ] Φ →ₗ[ℝ] ℝ)
    (hsection : ∀ φ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |E h φ| ≤ C * ‖h‖)
    (φ : Φ) (h : H) : lionsContinuousSection E hsection φ h = E h φ := by
  simp [lionsContinuousSection, LinearMap.mkContinuous_apply, LinearMap.flip_apply]

private noncomputable def lionsSections
    {H Φ : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (E : H →ₗ[ℝ] Φ →ₗ[ℝ] ℝ)
    (hsection : ∀ φ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |E h φ| ≤ C * ‖h‖) :
    Φ →ₗ[ℝ] StrongDual ℝ H where
  toFun φ := lionsContinuousSection E hsection φ
  map_add' φ ψ := by
    ext h
    simp [lionsContinuousSection_apply]
  map_smul' c φ := by
    ext h
    simp [lionsContinuousSection_apply]

private noncomputable def lionsRieszMap
    {H Φ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (E : H →ₗ[ℝ] Φ →ₗ[ℝ] ℝ)
    (hsection : ∀ φ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |E h φ| ≤ C * ‖h‖) : Φ →ₗ[ℝ] H :=
  ((InnerProductSpace.toDual ℝ H).toLinearEquiv.symm).toLinearMap.comp
    (lionsSections E hsection)

/-- The coercive map step in the proof of the coercive Lions representation theorem. The Riesz
representative of each continuous section of `E` defines a linear map on `Φ`, and coercivity bounds
this map below by `α`. -/
theorem lionsCoerciveMap
    {H Φ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (incl : Φ →ₗ[ℝ] H) (hincl : ∀ φ, ‖incl φ‖ ≤ ‖φ‖)
    (E : H →ₗ[ℝ] Φ →ₗ[ℝ] ℝ)
    (hsection : ∀ φ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |E h φ| ≤ C * ‖h‖)
    (α : ℝ) (hα : 0 < α)
    (hcoercive : ∀ φ, E (incl φ) φ ≥ α * ‖φ‖ ^ 2) :
    ∃ A : Φ →ₗ[ℝ] H, (∀ h φ, E h φ = inner ℝ h (A φ)) ∧
      ∀ φ, α * ‖φ‖ ≤ ‖A φ‖ := by
  let A : Φ →ₗ[ℝ] H := lionsRieszMap E hsection
  have hrepr (h : H) (φ : Φ) : E h φ = inner ℝ h (A φ) := by
    rw [real_inner_comm]
    change E h φ = inner ℝ
      ((InnerProductSpace.toDual ℝ H).symm (lionsSections E hsection φ)) h
    rw [InnerProductSpace.toDual_symm_apply]
    exact (lionsContinuousSection_apply E hsection φ h).symm
  refine ⟨A, hrepr, ?_⟩
  intro φ
  have hbound : α * ‖φ‖ ^ 2 ≤ ‖φ‖ * ‖A φ‖ := by
    calc
      α * ‖φ‖ ^ 2 ≤ E (incl φ) φ := hcoercive φ
      _ = inner ℝ (incl φ) (A φ) := hrepr (incl φ) φ
      _ ≤ ‖incl φ‖ * ‖A φ‖ := by
        calc
          inner ℝ (incl φ) (A φ) ≤ |inner ℝ (incl φ) (A φ)| := le_abs_self _
          _ = ‖inner ℝ (incl φ) (A φ)‖ := by simp
          _ ≤ ‖incl φ‖ * ‖A φ‖ := norm_inner_le_norm _ _
      _ ≤ ‖φ‖ * ‖A φ‖ :=
        mul_le_mul_of_nonneg_right (hincl φ) (norm_nonneg _)
  by_cases hφ : φ = 0
  · simp [hφ]
  · have hnorm : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
    have hboundDiv : ‖φ‖ ^ 2 ≤ (‖φ‖ * ‖A φ‖) / α := by
      apply (le_div_iff₀ hα).2
      simpa [mul_comm] using hbound
    have hratio : ‖φ‖ ≤ ‖A φ‖ / α := by
      apply (mul_le_mul_iff_right₀ hnorm).mp
      calc
        ‖φ‖ * ‖φ‖ = ‖φ‖ ^ 2 := by ring
        _ ≤ (‖φ‖ * ‖A φ‖) / α := hboundDiv
        _ = ‖φ‖ * (‖A φ‖ / α) := by ring
    calc
      α * ‖φ‖ = ‖φ‖ * α := by ring
      _ ≤ ‖A φ‖ := (le_div_iff₀ hα).mp hratio

end GKEK.Internal.Cauchy
