/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqEnergy
public import GeometricKineticEK.Helper.Cauchy.LcLemBoundsPositivePart

/-! # Energy and boundedness of Lions weak solutions -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- The energy and boundedness estimates for L² weak solutions; source statement, with proof input.
-/
theorem lionsBounds {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ)
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakForm U γ ε T f g κ u) :
    (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
      |u z.1 z.2| ≤ (eLpNorm f ⊤ volume).toReal +
        z.1 * (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
    ∃ G : ℝ × Phase d → Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn (Ioo 0 T ×ˢ Set.univ)
        (Function.uncurry u) G ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        (1 / 2) * ∫ x, (u t x) ^ 2 ∂GKEK.gibbs U ε +
            ∫ s in Ioo 0 t,
              (γ * ε * ∫ x, ‖G (s, x)‖ ^ 2 ∂GKEK.gibbs U ε +
                ∫ x, κ x * (u s x) ^ 2 ∂GKEK.gibbs U ε) ∂volume =
          (1 / 2) * ∫ x, f x ^ 2 ∂GKEK.gibbs U ε +
            ∫ s in Ioo 0 t,
              ∫ x, g (s, x) * u s x ∂GKEK.gibbs U ε ∂volume := by
  obtain ⟨G, hG, henergy⟩ :=
    lionsEnergyIdentity hd U γ ε T hγ hε hT hLip hU0 hConf f g κ u hdata hgraph hweak
  exact ⟨lionsPositivePartBound hd U γ ε T hγ hε hT hLip hU0 hConf f g κ u hdata hgraph hweak,
    ⟨G, hG, henergy⟩⟩

end GKEK.Internal.Cauchy
