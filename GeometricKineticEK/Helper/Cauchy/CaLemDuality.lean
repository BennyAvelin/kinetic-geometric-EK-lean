/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqStationaryPairing
public import GeometricKineticEK.Helper.Cauchy.CaEqCauchyDuality

/-! # Stationary and finite-strip forward--adjoint duality -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- The stationary and finite-strip forward--adjoint duality statements, Lemma (ca:lem:duality). -/
theorem duality {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hLip : LocallyLipschitz U) :
    ((hU0 : ∀ q, 0 ≤ U q) → (hConf : QuadraticallyConfined U) →
      ∀ w r wStar rStar,
        EssentiallyBoundedOn volume Set.univ w →
        EssentiallyBoundedOn volume Set.univ r →
        EssentiallyBoundedOn volume Set.univ wStar →
        EssentiallyBoundedOn volume Set.univ rStar →
        (∃ G H, HasWeakMomentumGradientOn Set.univ w G ∧
          MemLp G 2 (GKEK.gibbs U ε) ∧
          HasWeakMomentumGradientOn Set.univ wStar H ∧
          MemLp H 2 (GKEK.gibbs U ε)) →
        GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r →
        GKEK.WeakNegativeGeneratorEquationOn .adjoint Set.univ U γ ε wStar rStar →
        ∫ x, r x * wStar x ∂GKEK.gibbs U ε =
          ∫ x, w x * rStar x ∂GKEK.gibbs U ε) ∧
      (∀ T : ℝ, 0 < T → (hU0 : ∀ q, 0 ≤ U q) →
        (hConf : QuadraticallyConfined U) →
        (f fStar : Phase d → ℝ) → (g gStar : ℝ × Phase d → ℝ) →
        (κ : Phase d → ℝ) → ∀ t : ℝ, 0 < t → t ≤ T →
        ∀ u uStar,
          GKEK.IsKineticCauchySolution .forward U γ ε T f g κ u →
          GKEK.IsKineticCauchySolution .adjoint U γ ε T fStar gStar κ uStar →
          (∫ x, u t x * fStar x ∂GKEK.gibbs U ε) -
              ∫ x, f x * uStar t x ∂GKEK.gibbs U ε =
            ∫ τ in Ioo 0 t, ∫ x,
              (g (τ, x) * uStar (t - τ) x - u τ x * gStar (t - τ, x))
                ∂GKEK.gibbs U ε ∂volume) := by
  constructor
  · intro hU0 hConf w r wStar rStar hw hr hwStar hrStar hgrad hforward hadjoint
    rcases hgrad with ⟨G, H, hG, hGmem, hH, hHmem⟩
    exact stationaryPairing hd U γ ε hγ hε hLip hU0 hConf
      w wStar r rStar G H hforward hadjoint hG hH
      ⟨hw, hwStar, hr, hrStar⟩ ⟨hGmem, hHmem⟩
  · intro T hT hU0 hConf f fStar g gStar κ t ht htT u uStar hu huStar
    exact cauchyDuality hd U γ ε T hγ hε hT hLip hU0 hConf
      f fStar g gStar κ u uStar hu huStar t ht htT

end GKEK.Internal.Cauchy
