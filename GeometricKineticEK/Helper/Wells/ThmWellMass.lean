/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqWellIndicatorError
public import GeometricKineticEK.Helper.Wells.EqWellMass
public import GeometricKineticEK.Helper.Wells.EqLocalWellMass

/-! # Gibbs measure of the starting well

Theorem (thm:well-mass). The three conclusions are the absolute localization bound equation
(eq:well-indicator-error), the relative full-well estimate equation (eq:well-mass) and the local
Gaussian estimate equation (eq:local-well-mass), all for the same selected adjoint potential `h*_ε`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace GKEK.Internal.Wells

/-- Theorem (thm:well-mass). For the selected adjoint potential `h*_ε` of the terminals
`A ⊆ K_a(λ)`, `B ⊆ K_b(λ)`: (1) for every `η > 0` there are `C_η, ε_η` with
`∫ |h*_ε - 1_{K_a(λ)}| dμ_ε ≤ C_η ε⁻² e^{-(λ-η)/ε}` for `0 < ε < ε_η`; (2)
`∫ h*_ε dμ_ε = (1 + o(1)) μ_ε(K_a(λ))` as `ε ↓ 0`; (3) there is `r₀ > 0` such that for every
`0 < r ≤ r₀`, `∫ h*_ε dμ_ε = (1 + o(1)) (2πε)^{d/2} ∫_{B_d(q_a,r)} e^{-U/ε} dq` as `ε ↓ 0` (stated
with the frozen `GKEK.wellMass U q_a r ε`). The three parts are exactly the exports of equation
(eq:well-indicator-error), equation (eq:well-mass) and equation (eq:local-well-mass). -/
theorem well_mass_theorem {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam : ℝ) (hγ : 0 < γ)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    (∀ η : ℝ, 0 < η → ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ εη : ℝ, 0 < εη ∧ ∀ ε : ℝ, 0 < ε → ε < εη →
      ∫ x, |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x -
          (GKEK.well U lam (GKEK.Phase.mk q_a 0)).indicator (fun _ => (1 : ℝ)) x|
          ∂GKEK.gibbs U ε ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε)) ∧
    Filter.Tendsto (fun ε : ℝ =>
      (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ∂GKEK.gibbs U ε) /
        (GKEK.gibbs U ε (GKEK.well U lam (GKEK.Phase.mk q_a 0))).toReal)
      (𝓝[>] 0) (𝓝 1) ∧
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r ∧ r ≤ r₀ →
      Filter.Tendsto (fun ε : ℝ =>
        (∫ x, GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x ∂GKEK.gibbs U ε) /
          GKEK.wellMass U q_a r ε) (𝓝[>] 0) (𝓝 1) := by
  refine ⟨fun η hη => ?_, ?_, ?_⟩
  · exact well_indicator_error U hU_lip hU_nonneg hU_confined q_a q_b hStanding γ lam η hγ hη
      hlam A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  · exact well_mass_asymptotic U hU_lip hU_nonneg hU_confined q_a q_b hStanding γ lam hγ
      hlam A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  · exact local_well_mass_asymptotic U hU_lip hU_nonneg hU_confined q_a q_b hStanding γ lam hγ
      hlam A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell

end GKEK.Internal.Wells
