/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.AdjointFluxConversion
import GeometricKineticEK.Helper.Cauchy.CaLemLocalChainRule

/-! # Smooth ordinary pairings for kinetic truncations -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff

namespace GKEK.Internal.Cauchy

/-- The smooth ordinary pairing is nonpositive under the active-set source sign, for the admissible
truncations step in the proof of Lemma (ca:lem:kinetic-local-estimates). -/
theorem kineticTruncation_smoothOrdinaryPairing_nonpos {d : ℕ}
    {D : Set (ℝ × Phase d)} (V : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε)
    (hV : LocallyLipschitzOn (Phase.q '' (Prod.snd '' D)) V)
    (u s : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d)
    (heq : KineticLocalWeakEquation D γ ε
      (fun z => gradient V z.2.q - γ • z.2.p) s u G)
    (hu : LocallyEssentiallyBoundedOn volume D u)
    (hs : LocallyMemLpOn volume D s) (C : ℝ)
    (hsC : ∀ᵐ z ∂volume.restrict D, C < u z → s z ≤ 0)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β)
    (hβ₁ : ∀ t, 0 ≤ deriv β t)
    (hβzero : ∀ t, t ≤ C → deriv β t = 0)
    (hβ₂ : ∀ t, 0 ≤ deriv (deriv β) t)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) (hψ₀ : ∀ z, 0 ≤ ψ z) :
    OrdinaryParabolicTestPairing .adjoint D V γ ε (fun z => β (u z)) ψ ≤ 0 := by
  have hOrdinary :=
    (ordinaryParabolicPairing_adjoint_flux_conversions V γ ε hγ hε hV u s G
      heq.2.2.1 heq.1).1.mpr heq
  have huProd : LocallyEssentiallyBoundedOn (volume.prod volume) D u := by
    simpa only [Measure.volume_eq_prod] using hu
  have hsProd : LocallyMemLpOn (volume.prod volume) D s := by
    simpa only [Measure.volume_eq_prod] using hs
  have hsCProd : ∀ᵐ z ∂(volume.prod volume).restrict D, C < u z → s z ≤ 0 := by
    simpa only [Measure.volume_eq_prod] using hsC
  have hChain := localChainRule V γ ε hγ hε .adjoint β hβ
  have hChainOrdinary := hChain.1 D heq.1.1 hV u s G hOrdinary huProd hsProd
    heq.1 heq.1.2.2.2.1
  have hPairing := hChainOrdinary.1 ψ hψ hψD
  have hIntegrand :
      ∀ᵐ z ∂(volume.prod volume).restrict D,
        (deriv β (u z) * s z -
          γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z ≤ 0 := by
    filter_upwards [hsCProd] with z hz
    have hSource : deriv β (u z) * s z ≤ 0 := by
      by_cases hactive : C < u z
      · exact mul_nonpos_of_nonneg_of_nonpos (hβ₁ (u z)) (hz hactive)
      · rw [hβzero (u z) (le_of_not_gt hactive)]
        simp
    have hγε : 0 ≤ γ * ε := mul_nonneg (le_of_lt hγ) (le_of_lt hε)
    have hγεβ : 0 ≤ γ * ε * deriv (deriv β) (u z) :=
      mul_nonneg hγε (hβ₂ (u z))
    have hDiffusion :
        0 ≤ γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2 :=
      mul_nonneg hγεβ (sq_nonneg ‖G z‖)
    have hCore :
        deriv β (u z) * s z -
          γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2 ≤ 0 :=
      sub_nonpos.mpr (le_trans hSource hDiffusion)
    exact mul_nonpos_of_nonpos_of_nonneg hCore (hψ₀ z)
  calc
    OrdinaryParabolicTestPairing .adjoint D V γ ε (fun z => β (u z)) ψ =
        ∫ z in D,
          (deriv β (u z) * s z -
            γ * ε * deriv (deriv β) (u z) * ‖G z‖ ^ 2) * ψ z
            ∂(volume.prod volume) := hPairing
    _ ≤ 0 := integral_nonpos_of_ae hIntegrand

end GKEK.Internal.Cauchy

end
