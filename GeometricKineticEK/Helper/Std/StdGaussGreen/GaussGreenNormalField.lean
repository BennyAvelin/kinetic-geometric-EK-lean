/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.IsC1Domain
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenChartNormalAgreement

/-!
# A global outward normal field for a C¹ domain

Choose one local graph chart at every frontier point. The chart agreement theorem makes the
resulting normal independent of that choice.
-/

@[expose] public noncomputable section

open Set Topology
open scoped Gradient

namespace GKEK.Internal.Std

/-- In a step of the proof of the divergence theorem on one-sided C¹ domains, the chosen chart
normals give a single outward unit-normal field agreeing with every chart formula. Local charts come
from the frozen definition `GKEK.IsC1Domain`. -/
theorem gaussGreenNormalField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (hm : Module.finrank ℝ E = m + 1) (O : Set E)
    (hO : GKEK.IsC1Domain O hm) :
    ∃ ν : E → E, ∀ x ∈ frontier O, ‖ν x‖ = 1 ∧
      ∀ (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
        (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E),
        V ∈ 𝓝 x → ContDiff ℝ 1 h →
        (∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
        ν x = ‖Ψ.linear.symm
            (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
          Ψ.linear.symm (WithLp.toLp 2 ((1 : ℝ),
            -gradient h (WithLp.ofLp (Ψ x)).2)) := by
  classical
  have hlocal : ∀ x : {x : E // x ∈ frontier O},
      ∃ Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m,
      ∃ h : EuclideanSpace ℝ (Fin m) → ℝ,
      ∃ V : Set E, V ∈ 𝓝 (x : E) ∧ ContDiff ℝ 1 h ∧
        ∀ y ∈ V,
          (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
          (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2) := by
    intro x
    rcases hO.2 x x.property with ⟨Ψ, h, hh, V, hV, hchart⟩
    exact ⟨Ψ, h, V, hV, hh, hchart⟩
  choose Ψ h V hV hh hchart using hlocal
  let rawNormal (z : {x : E // x ∈ frontier O}) : E :=
    (Ψ z).linear.symm
      (WithLp.toLp 2 ((1 : ℝ), -gradient (h z) (WithLp.ofLp (Ψ z z)).2))
  let ν : E → E := fun x =>
    if hx : x ∈ frontier O then
      ‖rawNormal ⟨x, hx⟩‖⁻¹ • rawNormal ⟨x, hx⟩
    else 0
  refine ⟨ν, ?_⟩
  intro x hx
  have hraw : rawNormal ⟨x, hx⟩ ≠ 0 := by
    intro hz
    have hcoord := (Ψ ⟨x, hx⟩).linear.symm.injective
      (show rawNormal ⟨x, hx⟩ = (Ψ ⟨x, hx⟩).linear.symm 0 by simpa using hz)
    have hfst := congrArg (fun y : GKEK.Chart m => (WithLp.ofLp y).1) hcoord
    simp at hfst
  have hnorm : ‖ν x‖ = 1 := by
    rw [show ν x = ‖rawNormal ⟨x, hx⟩‖⁻¹ • rawNormal ⟨x, hx⟩ from dite_eq_left hx,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hraw)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hraw)
  refine ⟨hnorm, ?_⟩
  intro Ψ' h' V' hV' hh' hchart'
  have hagree := gaussGreenChartNormalAgreement O x
    (Ψ ⟨x, hx⟩) Ψ' (h ⟨x, hx⟩) h' (V ⟨x, hx⟩) V'
    (hV ⟨x, hx⟩) hV' (hh ⟨x, hx⟩) hh' (hchart ⟨x, hx⟩) hchart' hx
  simpa only [ν, dite_eq_left hx, rawNormal] using hagree

end GKEK.Internal.Std

end
