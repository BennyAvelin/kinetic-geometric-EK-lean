/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.PropAbsorbedDecay

/-! # Uniform time bound for the dual evolution -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Equation (eq:localization-time). The absorbed evolution decay estimate gives the uniform
exponential L² bound for the supplied solution. -/
theorem localization_time {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam R η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hlamR : lam < R)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ)
    (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ Cη : ℝ, 0 < Cη ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ _hεle : ε ≤ 1,
      ∀ k : ℝ, 1 ≤ k →
      ∀ (varpi : ℝ → ℝ → GKEK.Phase d → ℝ),
        GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip hU_nonneg
          hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
          (fun x => k * Set.indicator (interior A.1 ∪ interior B.1)
              (fun _ => (1 : ℝ)) x +
            Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x)
          (varpi k) →
        ∀ t : ℝ, 0 ≤ t →
          (eLpNorm (varpi k t) 2 (GKEK.gibbs U ε)).toReal ≤
            2 * Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε))) *
              Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
  have hR : max (U q_a) (U q_b) < R := lt_trans hlam.1 hlamR
  obtain ⟨Cη, hCη, hdecay⟩ :=
    GKEK.Internal.Wells.absorbed_decay_unit U hU_lip hU_nonneg hU_confined
      q_a q_b hStanding γ lam R η hγ hη hlam hR A B hAB r_a r_b hra hrb
      hA_ball hB_ball hAwell hBwell
  refine ⟨Cη, hCη, ?_⟩
  intro ε hε _hεle k hk varpi hvarpi t ht
  exact (hdecay ε hε _hεle k hk (varpi k) hvarpi t ht).2

end GKEK.Internal.Wells
