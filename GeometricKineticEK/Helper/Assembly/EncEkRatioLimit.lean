/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.wellMass

/-!
# Assembly ratio limit bridge

Convert the source ratio limit to right-filter asymptotic equivalence.
-/

@[expose] public noncomputable section

open Filter Topology Asymptotics
open scoped ENNReal

namespace GKEK.Internal.Assembly

/-- The conversion of the ratio limit to asymptotic equivalence along the right filter: the
selected-time ratio converges to one exactly when the coerced raw hitting time is asymptotic to the
well-mass ratio. -/
theorem ekRatioLimit {d : ℕ} (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (γ r : ℝ) (hγ : 0 < γ) (hr : 0 < r)
    (B : Set (GKEK.Phase d)) (hBmeas : MeasurableSet B)
    (hcenter : GKEK.Phase.mk qa 0 ∉ B)
    (w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ)
    (hw : ∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k))
    (T : ℝ → GKEK.Phase d → ℝ)
    (hTcont : ∀ ε > 0, ContinuousOn (T ε) Bᶜ)
    (hTident : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      GKEK.Raw.hitTime (fun k t y => w ε k t y) (GKEK.Phase.mk qa 0) < ⊤ ∧
        T ε (GKEK.Phase.mk qa 0) =
          (GKEK.Raw.hitTime (fun k t y => w ε k t y) (GKEK.Phase.mk qa 0)).toReal)
    (C : ℝ → ℝ≥0∞)
    (hC : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), C ε < ⊤ ∧ 0 < (C ε).toReal)
    (hwell : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      0 < GKEK.wellMass U qa r ε) :
    Filter.Tendsto
        (fun ε => T ε (GKEK.Phase.mk qa 0) /
          (GKEK.wellMass U qa r ε / (C ε).toReal))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ↔
      (fun ε => (GKEK.Raw.hitTime (fun k t y => w ε k t y)
        (GKEK.Phase.mk qa 0)).toReal) ~[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε => GKEK.wellMass U qa r ε / (C ε).toReal) := by
  have _sourcePremises : GKEK.Standing U qa qb ∧ 0 < γ ∧ 0 < r ∧
      MeasurableSet B ∧ GKEK.Phase.mk qa 0 ∉ B ∧
      (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) ∧
      (∀ ε > 0, ContinuousOn (T ε) Bᶜ) := by
    exact ⟨hU, hγ, hr, hBmeas, hcenter, hw, hTcont⟩
  let l : Filter ℝ := nhdsWithin 0 (Set.Ioi 0)
  let x : GKEK.Phase d := GKEK.Phase.mk qa 0
  let m : ℝ → ℝ := fun ε => GKEK.wellMass U qa r ε / (C ε).toReal
  let H : ℝ → ℝ := fun ε => (GKEK.Raw.hitTime (fun k t y => w ε k t y) x).toReal
  have hm : ∀ᶠ ε in l, m ε ≠ 0 := by
    filter_upwards [hC, hwell] with ε hCε hwellε
    dsimp [m]
    exact div_ne_zero hwellε.ne' hCε.2.ne'
  have heq : (fun ε => T ε x / m ε) =ᶠ[l] (fun ε => H ε / m ε) := by
    filter_upwards [hTident] with ε hε
    dsimp [H]
    rw [hε.2]
  change Filter.Tendsto (fun ε => T ε x / m ε) l (nhds 1) ↔
    (fun ε => H ε) ~[l] fun ε => m ε
  rw [Asymptotics.isEquivalent_iff_tendsto_one hm]
  exact tendsto_congr' heq

end GKEK.Internal.Assembly

end
