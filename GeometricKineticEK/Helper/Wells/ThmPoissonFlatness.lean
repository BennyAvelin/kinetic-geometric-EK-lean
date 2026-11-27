/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqPoissonFlatnessPolynomial
public import GeometricKineticEK.Helper.Wells.EqPoissonFlatnessExponential

/-! # Relative exponential leveling near a strict minimum -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Wells

/-- Theorem (thm:poisson-flatness): combine the polynomial relative estimate with its strict-margin
exponential improvement. -/
theorem poisson_flatness {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ : ℝ) (hγ : 0 < γ) (q₀ : GKEK.Pos d)
    (hU_strict : ∃ r : ℝ, 0 < r ∧
      ∀ q, ‖q - q₀‖ < r → q ≠ q₀ → U q₀ < U q)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (hx₀D : GKEK.Phase.mk q₀ 0 ∈ D) (ϱ : ℝ) (hϱ : 0 < ϱ)
    (hballD : Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ ⊆ D)
    (hbarrier : ∀ x ∈ Metric.closedBall (GKEK.Phase.mk q₀ 0) ϱ,
      x ≠ GKEK.Phase.mk q₀ 0 →
        GKEK.ham U (GKEK.Phase.mk q₀ 0) < GKEK.ham U x)
    (b₁ b₂ b₃ r_q r_p : ℝ) (xQ : GKEK.Phase d)
    (hlevels : GKEK.ham U (GKEK.Phase.mk q₀ 0) < b₁ ∧ b₁ < b₂ ∧ b₂ < b₃ ∧
      ∀ x, dist x (GKEK.Phase.mk q₀ 0) = ϱ → b₃ < GKEK.ham U x)
    (h_rq : 0 < r_q) (h_rp : 0 < r_p)
    (Q V : Set (GKEK.Phase d))
    (hQ : Q = GKEK.Internal.Wells.phaseProductCube xQ r_q r_p)
    (hQ_open : IsOpen Q) (hx₀Q : GKEK.Phase.mk q₀ 0 ∈ Q)
    (hQsub : closure Q ⊆ {x | GKEK.ham U x < b₁})
    (hV_open : IsOpen V) (hx₀V : GKEK.Phase.mk q₀ 0 ∈ V)
    (hVQ : closure V ⊆ Q)
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q)) :
    ∃ C₀ : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 ∧
      (∀ ε : ℝ, 0 < ε → ε < ε₀ → ∀ T : GKEK.Phase d → ℝ,
        GKEK.IsLocalPoissonSolution D U γ ε T →
        (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
        ∃ T' : GKEK.Phase d → ℝ,
          ContinuousOn T' D ∧
          (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
          0 < T' (GKEK.Phase.mk q₀ 0) ∧
          sSup (Set.image (fun x =>
            |T' x / T' (GKEK.Phase.mk q₀ 0) - 1|) V) ≤
              C₀ * ε ^ (-(3 * (d : ℝ)) / 2) *
                Real.exp (-(b₁ - sSup (Set.image (GKEK.ham U) Q)) / (4 * ε))) ∧
      (∀ c : ℝ, 0 < c →
        c < (b₁ - sSup (Set.image (GKEK.ham U) Q)) / 4 →
          ∃ C_c : ℝ, ∃ ε_c : ℝ, 0 < ε_c ∧ ε_c ≤ ε₀ ∧
            ∀ ε : ℝ, 0 < ε → ε < ε_c → ∀ T : GKEK.Phase d → ℝ,
              GKEK.IsLocalPoissonSolution D U γ ε T →
              (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
              ∃ T' : GKEK.Phase d → ℝ,
                ContinuousOn T' D ∧
                (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
                0 < T' (GKEK.Phase.mk q₀ 0) ∧
                sSup (Set.image (fun x =>
                  |T' x / T' (GKEK.Phase.mk q₀ 0) - 1|) V) ≤
                    C_c * Real.exp (-c / ε)) := by
  obtain ⟨C₀, ε₀, hε₀, hε₀le, hpoly⟩ :=
    poisson_flatness_polynomial hd U hU_lip γ hγ q₀ hU_strict
      D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels
      h_rq h_rp Q V hQ hQ_open hx₀Q hQsub hV_open hx₀V hVQ hΔ
  refine ⟨C₀, ε₀, hε₀, hε₀le, hpoly, ?_⟩
  exact poisson_flatness_exponential hd U hU_lip γ hγ q₀ hU_strict
    D hD_open hx₀D ϱ hϱ hballD hbarrier b₁ b₂ b₃ r_q r_p xQ hlevels
    h_rq h_rp Q V hQ hQ_open hx₀Q hQsub hV_open hx₀V hVQ hΔ ε₀
    ⟨hε₀, hε₀le⟩

end GKEK.Internal.Wells
