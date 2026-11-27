/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EncExistenceSpecialization

/-!
# Provider for the frozen anchor `GKEK.penalized_exists`

This provider module proves `GKEK.Internal.penalized_exists` from the helper modules. The frozen
anchor's proof body is `by exact GKEK.Internal.penalized_exists d hd0 γ hγ U hlip hnn hcoer B hB`.
This module does not import the anchor. -/

@[expose] public section

namespace GKEK.Internal

/-- **The existence step in the proof of Lemma (ca:lem:pde-kinetic-evolution)**. This is the
provider for the frozen `GKEK.penalized_exists` anchor. -/
theorem penalized_exists (d : ℕ) (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ)
    (U : GKEK.Pos d → ℝ) (hlip : LocallyLipschitz U) (hnn : ∀ q, 0 ≤ U q)
    (hcoer : ∃ c > 0, ∃ C : ℝ, ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (B : Set (GKEK.Phase d)) (hB : MeasurableSet B) :
    ∃ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
      ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k) := by
  obtain ⟨w, hw⟩ := GKEK.Internal.Assembly.existenceSpecialization
    hd0 U γ hγ hlip hnn hcoer B hB
  refine ⟨w, ?_⟩
  intro ε hε k hk
  exact (hw ε hε k hk).1

end GKEK.Internal
