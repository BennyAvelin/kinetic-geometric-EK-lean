/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessThermalHarnackNotes

/-! # Thermal-scale Poisson Harnack estimate -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Wells

set_option linter.unusedVariables false in
/-- **The thermal harnack step in the proof of Theorem (thm:poisson-flatness)**. The fixed thermal
Harnack pair, the thermal projection, the later-cylinder infimum, and the normalized-source bound
give a uniform earlier-cylinder estimate. -/
theorem poisson_flatness_thermal_harnack {d : ℕ} (hd : 0 < d)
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
    (hΔ : 0 < b₁ - sSup (Set.image (GKEK.ham U) Q))
    (V' : Set (GKEK.Phase d)) (hV'_open : IsOpen V')
    (hV'_bounded : Bornology.IsBounded V') (hVclosure' : closure V ⊆ V')
    (hV'Q : closure V' ⊆ Q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ : ℝ, ∃ hε₀le : ε₀ ≤ 1, 0 < ε₀ ∧
      ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < ε₀),
        ∀ T : GKEK.Phase d → ℝ,
          GKEK.IsLocalPoissonSolution D U γ ε T →
          (∀ᵐ x ∂(volume.restrict D), 0 ≤ T x) →
          ∃ T' : GKEK.Phase d → ℝ,
            ContinuousOn T' D ∧
            (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
            (∀ x ∈ D, 0 ≤ T' x) ∧
            ∀ δ : ℝ, 0 < δ → ∀ xbar ∈ closure V',
              let Mδ : ℝ := Real.exp ((volume Q).toReal⁻¹ *
                ∫ x in Q, Real.log (T' x + δ) ∂volume)
              let r₀ : ℝ := 1 / 20
              let a : ℝ := r₀ / 4
              let Φ := GKEK.Internal.Wells.thermalRescaling xbar (-1) ε
                (Or.inr rfl) hε (le_trans (le_of_lt hεsmall) hε₀le)
              let Qminus := GKEK.kineticCylinder a (by positivity)
                (r₀ ^ 2 / 32, (0 : GKEK.Phase d))
              let Qplus := GKEK.kineticCylinder a (by positivity)
                (77 / 32 * r₀ ^ 2, (0 : GKEK.Phase d))
              let Qambient := GKEK.kineticOpenCylinder 1 (by norm_num)
                (77 / 32 * r₀ ^ 2, (0 : GKEK.Phase d))
              (volume Qplus > 0) ∧
              (∀ z ∈ Qambient, (Φ z).2 ∈ Q) ∧
              (∀ᵐ z ∂(volume.restrict Qminus),
                (T' (Φ z).2 + δ) / Mδ ≤ C) := by
  exact GKEK.Internal.Wells.poisson_flatness_thermal_harnack_notes
    hd U hU_lip γ hγ q₀ hU_strict D hD_open hx₀D ϱ hϱ hballD hbarrier
    b₁ b₂ b₃ r_q r_p xQ hlevels h_rq h_rp Q V hQ hQ_open hx₀Q hQsub
    hV_open hx₀V hVQ hΔ V' hV'_open hV'_bounded hVclosure' hV'Q

end GKEK.Internal.Wells

end
