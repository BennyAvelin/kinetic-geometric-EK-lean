/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Examples.Cusp.ShSubsecExamplesCusp1dCenterTime
public import GeometricKineticEK.Helper.Examples.WellMass.RemEkUniform

/-! # Uniform time of the one-dimensional cusp example -/

@[expose] public section

open Filter Topology Set Asymptotics
open scoped ENNReal NNReal

namespace GKEK.Internal.Examples.Cusp

/-- The exponential relative-time estimate and the center equivalent imply the uniform-time
conclusion. Section (sh:subsec:examples) and the frozen uniform-time conjunct at
`example_cusp_1d.lean`. -/
private theorem tendstoExpError (C c₀ : ℝ) (hc₀ : 0 < c₀) :
    Tendsto (fun ε : ℝ => C * Real.exp (-c₀ / ε)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => c₀ * ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc₀
  have h2 : Tendsto (fun ε : ℝ => -(c₀ * ε⁻¹)) (𝓝[>] 0) atBot :=
    tendsto_neg_atTop_atBot.comp h1
  have h3 : Tendsto (fun ε : ℝ => Real.exp (-(c₀ * ε⁻¹))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2
  have h4 := h3.const_mul C
  simpa [neg_div, div_eq_mul_inv] using h4

set_option linter.unusedVariables false in
set_option linter.style.longLine false in
/-- Section (sh:subsec:examples) and the frozen uniform-time conjunct at `example_cusp_1d.lean`. -/
theorem cusp1dUniformTime {hd : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1} (B Vquad Vlev V₀ : Set (GKEK.Phase 1)) (hVquad : Vquad ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)) (hVlev : Vlev ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)) (hV₀ : V₀ ∈ 𝓝 (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)) (hV₀quad : V₀ ⊆ Vquad) (hV₀lev : V₀ ⊆ Vlev) (hVB : V₀ ⊆ Bᶜ) (ρ b₁ b₂ b₃ rq rp : ℝ) (Q₀ : Set (GKEK.Phase 1)) (Δ₀ : ℝ) (hGeometry : 0 < ρ ∧ Disjoint (Metric.closedBall (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ρ) B ∧ (∀ x ∈ Metric.closedBall (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ρ, GKEK.ham GKEK.cusp1dU (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ≤ GKEK.ham GKEK.cusp1dU x ∧ (GKEK.ham GKEK.cusp1dU x = GKEK.ham GKEK.cusp1dU (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) → x = GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)) ∧ GKEK.ham GKEK.cusp1dU (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧ b₃ < sInf (GKEK.ham GKEK.cusp1dU '' Metric.sphere (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) ρ) ∧ 0 < rq ∧ 0 < rp ∧ Q₀ = GKEK.Internal.Wells.phaseProductCube (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) rq rp ∧ IsOpen Q₀ ∧ IsOpen Vlev ∧ GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0 ∈ Vlev ∧ closure Vlev ⊆ Q₀ ∧ Vlev ⊆ Bᶜ ∧ closure Q₀ ⊆ {x | GKEK.ham GKEK.cusp1dU x < b₁} ∧ Δ₀ = b₁ - sSup (GKEK.ham GKEK.cusp1dU '' Q₀) ∧ 0 < Δ₀) (hLevCallback : ∀ γ, 0 < γ → ∀ lam, GKEK.IsLevel GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) lam → GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B → ∀ (_hcase : (∃ hdP : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1, GKEK.CuspSaddle hdP GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)) ∨ (∃ hdP : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1, GKEK.Internal.Assembly.SeparableCuspSaddle hdP GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)) ∨ ∃ hdΦ : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1, ∃ z n : GKEK.Phase 1, ∃ E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1, ∃ P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ] GKEK.Phase 1, ∃ Hs a rs : ℝ, ∃ I : (Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1)))), GKEK.DiffusiveSaddle hdΦ GKEK.cusp1dU γ (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) z n E P Hs a rs I), ∀ c₀, 0 < c₀ → c₀ < Δ₀ / 4 → ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧ ∀ w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ, (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution GKEK.cusp1dU γ ε B k (w ε k)) → ∀ ε, 0 < ε → ε < ε₀ → (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0) < ⊤ ∧ 0 < (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal ∧ ContinuousOn (fun x => (GKEK.Raw.hitTime (w ε) x).toReal) Vlev ∧ ∀ x ∈ Vlev, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal - 1| ≤ C * Real.exp (-c₀ / ε))) (hSaddle : GKEK.CuspSaddle hd GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)) (lam γ : ℝ) (hlevel : GKEK.IsLevel GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1) lam) (hB : GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 1) B) (hγ : 0 < γ) (c₀ : ℝ) (hc₀ : 0 < c₀) (hcΔ : c₀ < Δ₀ / 4) (A : Set (GKEK.Phase 1)) (hAV₀ : A ⊆ V₀) (hA : GKEK.IsTerminal GKEK.cusp1dU lam (EuclideanSpace.single 0 (-1 : ℝ)) A) (w : ℝ → ℝ → ℝ → GKEK.Phase 1 → ℝ) (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution GKEK.cusp1dU γ ε B k (w ε k)) (hCenter : ((fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0)).toReal) ~[𝓝[>] (0 : ℝ)] (fun ε => Real.sqrt 2 * Real.pi * Real.exp (1 / ε)))) : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, GKEK.Raw.hitTime (w ε) x < ⊤ ∧ |(GKEK.Raw.hitTime (w ε) x).toReal / (Real.sqrt 2 * Real.pi * Real.exp (1 / ε)) - 1| ≤ η := by
  let xa : GKEK.Phase 1 := GKEK.Phase.mk (EuclideanSpace.single 0 (-1 : ℝ)) 0
  have hcase :
      (∃ hdP : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1,
        GKEK.CuspSaddle hdP GKEK.cusp1dU (EuclideanSpace.single 0 (-1 : ℝ))
          (EuclideanSpace.single 0 1)) ∨
      (∃ hdP : Module.finrank ℝ (GKEK.Pos 1) = (1 - 1) + 1,
        GKEK.Internal.Assembly.SeparableCuspSaddle hdP GKEK.cusp1dU
          (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)) ∨
      ∃ hdΦ : Module.finrank ℝ (GKEK.Phase 1) = (2 * 1 - 1) + 1,
        ∃ z n : GKEK.Phase 1,
        ∃ E : EuclideanSpace ℝ (Fin (2 * 1 - 1)) →ₗᵢ[ℝ] GKEK.Phase 1,
        ∃ P : GKEK.Chart (2 * 1 - 1) ≃L[ℝ] GKEK.Phase 1,
        ∃ Hs a rs : ℝ,
        ∃ I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * 1 - 1))),
          GKEK.DiffusiveSaddle hdΦ GKEK.cusp1dU γ
            (EuclideanSpace.single 0 (-1 : ℝ)) (EuclideanSpace.single 0 1)
            z n E P Hs a rs I := by
    exact Or.inl ⟨hd, hSaddle⟩
  obtain ⟨C, ε₀, hC, hε₀, hmain⟩ :=
    hLevCallback γ hγ lam hlevel hB hcase c₀ hc₀ hcΔ
  have hmain := hmain w hw
  have hsmall : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.exp (-c₀ / ε) < η := by
    intro η hη
    exact (tendstoExpError C c₀ hc₀).eventually (Iio_mem_nhds hη)
  have hIoo : Set.Ioo (0 : ℝ) ε₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε₀
  have hfinite : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
      GKEK.Raw.hitTime (w ε) x < ⊤ := by
    filter_upwards [hIoo] with ε hε x hx
    obtain ⟨_, _, _, hpoint⟩ := hmain ε hε.1 hε.2
    exact (hpoint x (hV₀lev hx)).1
  have hpositive : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < (GKEK.Raw.hitTime (w ε) xa).toReal := by
    filter_upwards [hIoo] with ε hε
    exact (hmain ε hε.1 hε.2).2.1
  have hrelative : ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀,
      |(GKEK.Raw.hitTime (w ε) x).toReal /
          (GKEK.Raw.hitTime (w ε) xa).toReal - 1| ≤ η := by
    intro η hη
    filter_upwards [hIoo, hsmall η hη] with ε hε herror x hx
    obtain ⟨_, _, _, hpoint⟩ := hmain ε hε.1 hε.2
    exact le_trans (hpoint x (hV₀lev hx)).2 herror.le
  have huniform := GKEK.Internal.Examples.WellMass.remEkUniform B V₀ hVB xa
    (fun ε x => GKEK.Raw.hitTime (w ε) x)
    (fun ε => Real.sqrt 2 * Real.pi * Real.exp (1 / ε))
    hfinite hpositive hrelative hCenter
  intro η hη
  filter_upwards [hfinite, huniform η hη] with ε hfiniteε huniformε x hx
  exact ⟨hfiniteε x hx, huniformε x hx⟩

end GKEK.Internal.Examples.Cusp

end
