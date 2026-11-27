/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqMassLocalization

/-! # Localization of adjoint equilibrium potentials -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

/-- Proposition (prop:mass-localization). This exports the hard-limit and uniform finite-penalty
localization estimates proved by equation (eq:mass-localization). -/
theorem mass_localization_proposition {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0))
    (f : GKEK.Phase d → ℝ) (hf_smooth : ContDiff ℝ ∞ f)
    (hf_compact : HasCompactSupport f) (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfA : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_a 0), f x = 1)
    (hfB : ∀ x ∈ GKEK.well U lam (GKEK.Phase.mk q_b 0), f x = 0)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n →
      tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf) :
    ∃ Cη : ℝ, 0 ≤ Cη ∧ ∃ εη : ℝ, 0 < εη ∧ εη ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε < εη →
        (∫ x, |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x - f x|
            ∂GKEK.gibbs U ε ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε) ∧
          ∀ k : ℝ, 1 ≤ k →
            ∫ x, |GKEK.Internal.Wells.penalizedAdjointPotential U γ ε k A.1 B.1 x - f x|
              ∂GKEK.gibbs U ε ≤ Cη * ε⁻¹ * ε⁻¹ * Real.exp (-(lam - η) / ε)) := by
  exact GKEK.Internal.Wells.mass_localization U hU_lip hU_nonneg hU_confined
    q_a q_b hStanding γ lam η hγ hη hlam A B hAB r_a r_b hra hrb hA_ball hB_ball
    hAwell hBwell f hf_smooth hf_compact hf_range hfA hfB Kf hKf_compact hKf_high hKf_deriv

end GKEK.Internal.Wells
