/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.EqFlatnessExponential

/-! # Equilibrium potentials level exponentially on low-energy sets -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

namespace GKEK.Internal.Wells

set_option linter.style.longLine false in
/-- Theorem (thm:flatness). For every `0 < c < (λ - λ₀)/2` there are `C_c ≥ 0` and `ε_c ∈ (0,1]`
such that, for all `0 < ε < ε_c`, `sup_{V_a}|1 - u_ε| + sup_{V_b}|u_ε| ≤ C_c e^{-c/ε}` holds for
both the selected adjoint potential `u_ε = h*_ε` and the selected forward potential `u_ε = h_ε`,
with both real suprema guarded by the neutral element `0`, and with the same constants `C_c`, `ε_c`
for both potentials.

Proof: this is the statement of equation (eq:flatness-exponential) (`flatness_exponential`), which
combines the adjoint bound `flatness_adjoint_limit` with its momentum-reflected forward application
`flatness_forward_reflection`. -/
theorem flatness_theorem {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hU_lip : LocallyLipschitz U) (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 ≤ C₀ ∧ ∀ q, c₀ * ‖q‖ ^ 2 - C₀ ≤ U q)
    (q_a q_b : GKEK.Pos d) (hStanding : GKEK.Standing U q_a q_b) (γ lam lam₀ : ℝ) (hγ : 0 < γ)
    (hlam : max (U q_a) (U q_b) < lam ∧ lam < GKEK.Raw.commHeight U (GKEK.Phase.mk q_a 0) (GKEK.Phase.mk q_b 0))
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hAB : Disjoint A.1 B.1) (r_a r_b : ℝ) (hra : 0 < r_a) (hrb : 0 < r_b)
    (hA_ball : Metric.ball (GKEK.Phase.mk q_a 0) r_a ⊆ A.1)
    (hB_ball : Metric.ball (GKEK.Phase.mk q_b 0) r_b ⊆ B.1)
    (hA_well : A.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_a 0))
    (hB_well : B.1 ⊆ GKEK.well U lam (GKEK.Phase.mk q_b 0)) (f : GKEK.Phase d → ℝ)
    (hf_smooth : ContDiff ℝ ∞ f) (hf_compact : HasCompactSupport f)
    (hf_range : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hfKa : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_a 0), f x = 1)
    (hfKb : ∀ x ∈ connectedComponentIn {x : GKEK.Phase d | GKEK.ham U x ≤ lam} (GKEK.Phase.mk q_b 0), f x = 0)
    (Kf : Set (GKEK.Phase d)) (hKf_compact : IsCompact Kf)
    (hKf_high : Kf ⊆ {x | lam < GKEK.ham U x})
    (hKf_deriv : ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n f x) ⊆ Kf)
    (Va Vb VaTilde VbTilde : Set (GKEK.Phase d))
    (hVa : IsOpen Va ∧ Bornology.IsBounded Va ∧ closure Va ⊆ VaTilde)
    (hVb : IsOpen Vb ∧ Bornology.IsBounded Vb ∧ closure Vb ⊆ VbTilde)
    (hVaTilde : IsOpen VaTilde ∧ Bornology.IsBounded VaTilde)
    (hVbTilde : IsOpen VbTilde ∧ Bornology.IsBounded VbTilde) (hA_outer : A.1 ⊆ VaTilde)
    (hB_outer : B.1 ⊆ VbTilde) (hfVa : ∀ x ∈ VaTilde, f x = 1) (hfVb : ∀ x ∈ VbTilde, f x = 0)
    (hlam₀ : lam₀ = max (sSup (GKEK.ham U '' VaTilde)) (sSup (GKEK.ham U '' VbTilde)) ∧ lam₀ < lam)
    (c : ℝ) (hc : 0 < c) (hcsmall : c < (lam - lam₀) / 2)
    : ∃ Cc : ℝ, 0 ≤ Cc ∧ ∃ εc : ℝ, 0 < εc ∧ εc ≤ 1 ∧ ∀ ε : ℝ, 0 < ε → ε < εc →
      (sSup (insert (0 : ℝ) (Set.image
        (fun x => |1 - GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x|) Va)) +
      sSup (insert (0 : ℝ) (Set.image
        (fun x => |GKEK.Internal.Wells.selectedAdjointPotential U γ ε A.1 B.1 x|) Vb)) ≤
        Cc * Real.exp (-c / ε)) ∧
      (sSup (insert (0 : ℝ) (Set.image
        (fun x => |1 - GKEK.Internal.Wells.selectedForwardPotential U γ ε A.1 B.1 x|) Va)) +
      sSup (insert (0 : ℝ) (Set.image
        (fun x => |GKEK.Internal.Wells.selectedForwardPotential U γ ε A.1 B.1 x|) Vb)) ≤
        Cc * Real.exp (-c / ε)) :=
  flatness_exponential U hU_lip hU_nonneg hU_confined q_a q_b hStanding γ lam lam₀ hγ hlam A B hAB
    r_a r_b hra hrb hA_ball hB_ball hA_well hB_well f hf_smooth hf_compact hf_range hfKa hfKb Kf
    hKf_compact hKf_high hKf_deriv Va Vb VaTilde VbTilde hVa hVb hVaTilde hVbTilde hA_outer
    hB_outer hfVa hfVb hlam₀ c hc hcsmall

end GKEK.Internal.Wells
