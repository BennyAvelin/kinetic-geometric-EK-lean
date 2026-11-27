/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.InnerHalfSpace
public import TauCeti.MeasureTheory.Function.AreaFormula.Graph
public import GeometricKineticEK.Frozen.Defs.IsC1Domain
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenNormalField
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenGlobalFluxIdentity

/-!
# Gauss–Green chart normal

A reusable normalized normal vector for the local chart in the divergence theorem on one-sided C¹
domains. -/

@[expose] public noncomputable section

open Set Topology MeasureTheory

namespace GKEK.Internal.Std

/-- The normalized local outward chart normal used in the divergence theorem on one-sided C¹
domains. -/
def gaussGreenChartNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : E) : E :=
  ‖Ψ.linear.symm (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
    Ψ.linear.symm (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ x)).2))

/-- The normal vector from any one-sided chart has unit length for the divergence theorem on
one-sided C¹ domains. -/
theorem gaussGreenChartNormal_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : E) :
    ‖gaussGreenChartNormal Ψ h x‖ = 1 := by
  let v : GKEK.Chart m := WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ x)).2)
  have hv : v ≠ 0 := by
    intro hv
    have hfst := congrArg (fun y : GKEK.Chart m => (WithLp.ofLp y).1) hv
    simp [v] at hfst
  have hw : Ψ.linear.symm v ≠ 0 := fun hw =>
    hv (Ψ.linear.symm.injective (by simpa using hw))
  have hnorm : ‖Ψ.linear.symm v‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  change ‖(‖Ψ.linear.symm v‖⁻¹) • Ψ.linear.symm v‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hw)]
  exact inv_mul_cancel₀ hnorm

/-- The Gauss–Green theorem on one-sided C¹ domains. -/
theorem gaussGreen
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (O : Set E)
    (hO : GKEK.IsC1Domain O hm) (X : E → E) (hX : ContDiff ℝ 1 X)
    (hXs : HasCompactSupport X) :
    ∃ ν : E → E,
      (∀ x ∈ frontier O,
        ‖ν x‖ = 1 ∧
        ∀ (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
          (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E),
          V ∈ 𝓝 x → ContDiff ℝ 1 h →
          (∀ y ∈ V,
            (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
            (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
          ν x =
            ‖Ψ.linear.symm
                (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
              Ψ.linear.symm
                (WithLp.toLp 2 (1, -gradient h (WithLp.ofLp (Ψ x)).2))) ∧
      IntegrableOn
        (fun x ↦ LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) O volume ∧
      IntegrableOn (fun x ↦ inner ℝ (X x) (ν x)) (frontier O) μHE[m] ∧
      (∫ x in O, LinearMap.trace ℝ E (fderiv ℝ X x).toLinearMap) =
        (∫ x in frontier O, inner ℝ (X x) (ν x) ∂μHE[m]) := by
  obtain ⟨ν, hν⟩ := gaussGreenNormalField hm O hO
  have hνchart : ∀ x ∈ frontier O,
      ∀ (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
        (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E),
        V ∈ 𝓝 x → ContDiff ℝ 1 h →
        (∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
        ν x = ‖Ψ.linear.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2
            ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2)) := by
    intro x hx Ψ h V hV hh hchart
    exact (hν x hx).2 Ψ h V hV hh hchart
  refine ⟨ν, hν, ?_, ?_, ?_⟩
  · exact gaussGreenVolumeIntegrable hX hXs O
  · exact gaussGreenBoundaryIntegrable hm O hO X hX hXs ν hνchart
  · exact gaussGreenGlobalFluxIdentity hm O hO X hX hXs ν hνchart

end GKEK.Internal.Std

end
