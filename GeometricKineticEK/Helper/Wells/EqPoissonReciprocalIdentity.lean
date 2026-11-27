/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessWeightedLogTest

/-! # Reciprocal identity for the regularized Poisson solution -/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

open MeasureTheory
open scoped ContDiff

/-- The reciprocal and momentum-energy identity for the regularized logarithm (equation
(eq:poisson-reciprocal-identity)). -/
theorem poisson_reciprocal_identity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (hD_open : IsOpen D)
    (T : GKEK.Phase d → ℝ) (hT_nonneg : ∀ x ∈ D, 0 ≤ T x)
    (δ : ℝ) (hδ : 0 < δ)
    (ψ : GKEK.Phase d → ℝ) (hψ : ∀ x ∈ D, ψ x = Real.log (T x + δ))
    (hψ_localBound : ∀ K, IsCompact K → K ⊆ D → Bornology.IsBounded (ψ '' K))
    (G : GKEK.Phase d → GKEK.Pos d)
    (hG : GKEK.HasWeakMomentumGradientOn D ψ G)
    (S : GKEK.Phase d → ℝ)
    (hS : ∀ x ∈ D, S x = 1 / (T x + δ) + γ * ε * ‖G x‖ ^ 2)
    (hEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε ψ S)
    (χ : GKEK.Phase d → ℝ) (Lχ : ℝ) (hLχ : 0 ≤ Lχ)
    (hχ_lipschitz : ∀ x y, |χ x - χ y| ≤ Lχ * dist x y)
    (hχ_compact : HasCompactSupport χ) (hχ_support : tsupport χ ⊆ D)
    (hχ_fiber : ∀ q, ContDiff ℝ ∞ (fun p => χ (GKEK.Phase.mk q p)))
    (H : GKEK.Phase d → GKEK.Pos d)
    (hH : GKEK.HasWeakMomentumGradientOn Set.univ χ H)
    (hχ_transport : ∀ᵐ x ∂volume,
      (fderiv ℝ χ x) (GKEK.Phase.mk x.p (-gradient U x.q)) = 0) :
    ∫ x in D, χ x ^ 2 * S x ∂GKEK.gibbs U ε =
      2 * γ * ε * ∫ x in D, χ x * inner ℝ (G x) (H x) ∂GKEK.gibbs U ε := by
  exact (poisson_flatness_weighted_log_test U hU_lip γ ε hγ hε D hD_open T hT_nonneg
    δ hδ ψ hψ hψ_localBound G hG S hS hEq χ Lχ hLχ hχ_lipschitz hχ_compact
    hχ_support hχ_fiber H hH hχ_transport).2

end GKEK.Internal.Wells

end
