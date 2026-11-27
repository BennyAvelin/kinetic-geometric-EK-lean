/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqGlobalChain

/-! # Initial-value Lions chain lemma -/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

/-- The initial-value chain rule for the L² weak class: the initial-value chain rule for the Lions
graph-space solution. -/
theorem lionsChainLemma {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 2 β) (hβ0 : β 0 = 0)
    (hβ'0 : deriv β 0 = 0)
    (hβ'' : ∀ x, 0 ≤ deriv (deriv β) x ∧ deriv (deriv β) x ≤ 1) :
    ∃ G : ℝ × Phase d → Pos d,
      GKEK.HasWeakMomentumGradientSpacetimeOn
          (Ioo 0 T ×ˢ Set.univ) (Function.uncurry u) G ∧
        MemLp G 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
        (∀ᵐ t ∂volume.restrict (Ioo 0 T),
          Integrable (fun x => β (u t x)) (GKEK.gibbs U ε) ∧
            Integrable (fun x => β (f x)) (GKEK.gibbs U ε)) ∧
        ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          ∫ x, β (u t x) ∂GKEK.gibbs U ε +
              γ * ε * ∫ s in Ioo 0 t,
                ∫ x, deriv (deriv β) (u s x) * ‖G (s, x)‖ ^ 2
                  ∂GKEK.gibbs U ε ∂volume =
            ∫ x, β (f x) ∂GKEK.gibbs U ε +
              ∫ s in Ioo 0 t,
                ∫ x, deriv β (u s x) * r (s, x)
                  ∂GKEK.gibbs U ε ∂volume := by
  rcases hgraph with ⟨G, hu, hGmem, hG⟩
  have hgraph' : GKEK.KineticCauchyGraphSpace U ε T u := ⟨G, hu, hGmem, hG⟩
  have hChain :=
    lionsGlobalChain hd U γ ε T hγ hε hT hLip hU0 hConf u r f hf hr G hgraph' hG
      hGmem hweak β hβ hβ0 hβ'0 hβ''
  exact ⟨G, hG, hGmem, hChain.1, hChain.2.2⟩

end GKEK.Internal.Cauchy
