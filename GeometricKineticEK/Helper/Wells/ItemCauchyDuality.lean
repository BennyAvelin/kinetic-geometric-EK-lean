/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemDuality

/-! # Stationary forward--adjoint duality pairing -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Wells

/-- Item (item:cauchy-duality). The stationary branch of the Cauchy duality lemma pairs the forward
and adjoint equations. -/
theorem stationary_cauchy_duality {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (hU_nonneg : ∀ q, 0 ≤ U q)
    (hU_confined : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u w r rstar : GKEK.Phase d → ℝ)
    (hu_bound : GKEK.EssentiallyBoundedOn volume Set.univ u)
    (hw_bound : GKEK.EssentiallyBoundedOn volume Set.univ w)
    (hr_bound : GKEK.EssentiallyBoundedOn volume Set.univ r)
    (hrstar_bound : GKEK.EssentiallyBoundedOn volume Set.univ rstar)
    (hu_grad : ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
        MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hw_grad : ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ w G ∧
        MemLp G (2 : ℝ≥0∞) (GKEK.gibbs U ε))
    (hu_eq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε u r)
    (hw_eq : GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε w rstar) :
    ∫ x, r x * w x ∂GKEK.gibbs U ε = ∫ x, u x * rstar x ∂GKEK.gibbs U ε := by
  have hConf : GKEK.Internal.Cauchy.QuadraticallyConfined U := by
    rcases hU_confined with ⟨c, hc, C, hC, hbound⟩
    exact ⟨c, C, hc, hC, hbound⟩
  have hduality := GKEK.Internal.Cauchy.duality hd U γ ε hγ hε hU_lip
  exact hduality.1 hU_nonneg hConf u r w rstar hu_bound hr_bound hw_bound hrstar_bound
    (by
      rcases hu_grad with ⟨G, hG, hGmem⟩
      rcases hw_grad with ⟨H, hH, hHmem⟩
      exact ⟨G, H, hG, hGmem, hH, hHmem⟩)
    hu_eq hw_eq

end GKEK.Internal.Wells

end
