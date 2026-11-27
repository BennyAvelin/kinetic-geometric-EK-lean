/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqAbsorbedDecay

/-! # Decay of the absorbed evolution -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Proposition (prop:absorbed-decay), proved using. The uniform decay theorem applies to the
supplied solution after existence fills the other penalty values. -/
theorem absorbed_decay_unit {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧
      ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b)
    (γ lam R η : ℝ) (hγ : 0 < γ) (hη : 0 < η)
    (hlam : max (U q_a) (U q_b) < lam ∧
      lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (hR : max (U q_a) (U q_b) < R)
    (A B : {D : Set (GKEK.Phase d) //
      GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ)
    (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hAwell : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hBwell : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) :
    ∃ Cη : ℝ, 0 < Cη ∧ ∀ ε : ℝ, ∀ hε : 0 < ε, ∀ _hεle : ε ≤ 1,
      ∀ k : ℝ, 1 ≤ k → ∀ (varpi : ℝ → GKEK.Phase d → ℝ),
        GKEK.Internal.Wells.kineticCauchySolution .forward U hU_lip hU_nonneg
          hU_confined γ hγ ε hε (fun _ => 1) (fun _ => 0)
          (fun x => k * Set.indicator (interior A.1 ∪ interior B.1)
              (fun _ => (1 : ℝ)) x +
            Set.indicator {x | R ≤ GKEK.ham U x} (fun _ => (1 : ℝ)) x) varpi →
        ∀ t : ℝ, 0 ≤ t →
          (∀ᵐ x ∂GKEK.gibbs U ε, 0 ≤ varpi t x ∧ varpi t x ≤ 1) ∧
          (eLpNorm (varpi t) 2 (GKEK.gibbs U ε)).toReal ≤
            2 * Real.exp (-t / (Cη * ε⁻¹ * Real.exp (η / ε))) *
              Real.sqrt (GKEK.gibbsTotalMass U ε).toReal := by
  classical
  have hd : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    subst d
    exact hStanding.ne (Subsingleton.elim _ _)
  obtain ⟨Cη, hCη, hdecay⟩ := GKEK.Internal.Wells.absorbed_decay hd U
    hU_lip hU_nonneg hU_confined q_a q_b hStanding γ lam R η hγ hη hlam hR
    A B hAB r_a r_b hra hrb hA_ball hB_ball hAwell hBwell
  refine ⟨Cη, hCη, ?_⟩
  intro ε hε _hεle k hk varpi hvarpi
  have hresult := hdecay ε hε _hεle k hk (fun _ => varpi) hvarpi
  simpa using hresult

end GKEK.Internal.Wells
