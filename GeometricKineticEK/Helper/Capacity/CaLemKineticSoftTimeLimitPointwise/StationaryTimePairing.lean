/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.Defs
import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution.StationaryOrdinaryPairings

/-! # The stationary time pairing for the kinetic soft limit -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace GKEK.Internal.Capacity

/-- The time limit pointwise step in the proof of Lemma (ca:lem:kinetic-soft); the stationary
spacetime pairing identity. -/
theorem kinetic_soft_stationary_time_pairing {d : ℕ} {I : Set ℝ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (hUlip : LocallyLipschitz U) (w r : GKEK.Phase d → ℝ)
    (heq : GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε w r)
    (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : GKEK.IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ I ×ˢ (Set.univ : Set (GKEK.Phase d))) :
    GKEK.OrdinaryParabolicTestPairing .forward (I ×ˢ Set.univ) U γ ε
        (fun z => w z.2) ψ =
      ∫ z in I ×ˢ Set.univ, r z.2 * ψ z ∂(volume.prod volume) := by
  have hLip : LocallyLipschitzOn (GKEK.projQ Set.univ) U := by
    have hGlobal : LocallyLipschitzOn Set.univ U :=
      locallyLipschitzOn_univ.mpr hUlip
    exact hGlobal.mono (by simp [GKEK.projQ])
  have hSlices :=
    GKEK.Internal.Cauchy.ordinaryParabolicPairing_stationary_eq_integral_slices
      isOpen_univ .forward U hLip γ ε hγ hε w r heq.2.1 heq.2.2.1 ψ hψ hψD
  have htime :
      (∫ t in I, GKEK.OrdinaryPhaseTestPairing .forward Set.univ U γ ε w
        (fun x => ψ (t, x)) ∂volume) =
      ∫ t in I, (∫ x in Set.univ, r x * ψ (t, x) ∂volume) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with t
    exact heq.2.2.2 (fun x => ψ (t, x)) (hSlices.1 t).1 (hSlices.1 t).2
  calc
    _ = ∫ t in I, GKEK.OrdinaryPhaseTestPairing .forward Set.univ U γ ε w
          (fun x => ψ (t, x)) ∂volume := hSlices.2.2.2.1
    _ = ∫ t in I, (∫ x in Set.univ, r x * ψ (t, x) ∂volume) ∂volume := htime
    _ = ∫ z in I ×ˢ Set.univ, r z.2 * ψ z ∂(volume.prod volume) :=
      hSlices.2.2.2.2.symm

end GKEK.Internal.Capacity
