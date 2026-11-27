/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Unit-time projection for the kinetic force energy estimate
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

/-- A step in the proof of equation (ca:eq:kinetic-force-energy-error); the measure-preserving
projection. -/
theorem forceEnergyUnitTimeProjection {d : ℕ} (K : Set (Phase d)) (hK : MeasurableSet K) :
    MeasurePreserving Prod.snd
      ((volume.prod volume).restrict (Icc (0 : ℝ) 1 ×ˢ K)) (volume.restrict K) := by
  have _hK : MeasurableSet K := hK
  refine ⟨measurable_snd, ?_⟩
  rw [← Measure.prod_restrict, Measure.map_snd_prod]
  simp [Real.volume_Icc]

end GKEK.Internal.Cauchy
