/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Terminal clearance for the reduced access bridge
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set

/-- The terminal clearance step in the proof of Lemma (cg:lem:component-access) : the smaller bridge
stays clear of the terminals and retains the terminal energy margin. -/
theorem terminalClearance {d : ℕ} (U : GKEK.Pos d → ℝ) (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (rstar rtilde Hstar : ℝ)
    (A B : Set (GKEK.Phase d))
    (hrt : 0 < rtilde ∧ rtilde < rstar)
    (hclear : Disjoint (A ∪ B) (closure ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' ({s | g s < 4 * rstar} ×ˢ {y | G y < rstar})))))
    (henergy : ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rstar) :
    Disjoint (A ∪ B) (closure ((fun c => z + P c) ''
      ((WithLp.toLp 2) '' ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})))) ∧
      ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hstar - rtilde := by
  have hbridge :
      (fun c => z + P c) '' ((WithLp.toLp 2) ''
        ({s | g s < 4 * rtilde} ×ˢ {y | G y < rtilde})) ⊆
      (fun c => z + P c) '' ((WithLp.toLp 2) ''
        ({s | g s < 4 * rstar} ×ˢ {y | G y < rstar})) := by
    apply Set.image_mono
    apply Set.image_mono
    apply Set.prod_mono
    · intro s hs
      change g s < 4 * rtilde at hs
      exact lt_trans hs (by nlinarith [hrt.2])
    · intro y hy
      change G y < rtilde at hy
      exact lt_trans hy hrt.2
  constructor
  · apply Set.disjoint_left.mpr
    intro x hx hxsmall
    exact (Set.disjoint_left.mp hclear) hx (closure_mono hbridge hxsmall)
  · intro x hx
    calc
      GKEK.ham U x ≤ Hstar - rstar := henergy x hx
      _ ≤ Hstar - rtilde := by linarith [hrt.2]

end GKEK.Internal.Diffusive
