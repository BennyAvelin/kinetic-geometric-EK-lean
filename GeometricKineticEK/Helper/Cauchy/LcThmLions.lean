/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcThmLionsCoerciveMap
public import GeometricKineticEK.Helper.Cauchy.LcThmLionsFunctionalExtension

/-! # Coercive Lions representation -/

@[expose] public section

namespace GKEK.Internal.Cauchy

/-- The coercive Lions representation theorem. The coercive Riesz map and bounded functional
extension provide a representing vector with the source norm bound. -/
theorem lionsRepresentation
    {H Φ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup Φ] [NormedSpace ℝ Φ]
    (incl : Φ →ₗ[ℝ] H) (hincl : ∀ φ, ‖incl φ‖ ≤ ‖φ‖)
    (E : H →ₗ[ℝ] Φ →ₗ[ℝ] ℝ)
    (hEcont : ∀ φ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h, |E h φ| ≤ C * ‖h‖)
    (α : ℝ) (hα : 0 < α)
    (hcoercive : ∀ φ, E (incl φ) φ ≥ α * ‖φ‖ ^ 2)
    (ell : Φ →ₗ[ℝ] ℝ) (Λ : ℝ) (hΛ : 0 ≤ Λ)
    (hell : ∀ φ, |ell φ| ≤ Λ * ‖φ‖) :
    ∃ v : H, ‖v‖ ≤ Λ / α ∧ ∀ φ, E v φ = ell φ := by
  obtain ⟨A, hrepr, hA⟩ :=
    lionsCoerciveMap incl hincl E hEcont α hα hcoercive
  obtain ⟨v, hv, _hvclosure, hfunctional, _horthogonal, _hunique⟩ :=
    lionsFunctionalExtension A ell α Λ hα hΛ hA hell
  refine ⟨v, hv, ?_⟩
  intro φ
  calc
    E v φ = inner ℝ v (A φ) := hrepr v φ
    _ = ell φ := hfunctional φ

end GKEK.Internal.Cauchy
