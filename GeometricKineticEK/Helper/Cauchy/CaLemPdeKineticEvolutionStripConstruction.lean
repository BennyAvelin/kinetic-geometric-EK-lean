/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemPdeKineticEvolutionLionsRoute

/-! # Finite-strip output for kinetic evolution -/

@[expose] public section

namespace GKEK.Internal.Cauchy

/-- The strip construction step in the proof of Lemma (ca:lem:pde-kinetic-evolution) and proof ``.
The selected, Lions route supplies the required finite-strip output. -/
theorem pdeKineticEvolutionStripConstruction {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hdata : GKEK.IsBoundedKineticCauchyData T f g κ) :
    ∃ u : ℝ → Phase d → ℝ,
      GKEK.Internal.Cauchy.LionsFiniteStripOutput U γ ε T f g κ u := by
  exact pdeKineticEvolutionLionsRoute hd U γ ε T hγ hε hT hLip hU0 hConf f g κ hdata

end GKEK.Internal.Cauchy
