/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.gibbs

/-!
# Gibbs measure domination by Lebesgue measure
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- The positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution), used in the
proof of the positive part energy step in the proof of Lemma (ca:lem:pde-kinetic-evolution): for a
nonnegative potential and positive temperature, Gibbs measure is bounded by phase-space Lebesgue
measure. -/
theorem positivePartEnergyGibbsLeVolume {d : ℕ} (U : GKEK.Pos d → ℝ)
    (ε : ℝ) (hε : 0 < ε) (_hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) : GKEK.gibbs U ε ≤ volume := by
  rw [GKEK.gibbs]
  calc
    volume.withDensity (fun x =>
        ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) ≤
        volume.withDensity (fun _ : GKEK.Phase d => (1 : ℝ≥0∞)) := by
      apply withDensity_mono
      filter_upwards [] with x
      apply ENNReal.ofReal_le_one.mpr
      rw [Real.exp_le_one_iff]
      have hham : 0 ≤ GKEK.ham U x := by
        rw [GKEK.ham]
        exact add_nonneg (hU0 x.q) (by positivity)
      have hquot : 0 ≤ GKEK.ham U x / ε := div_nonneg hham hε.le
      have hneg : -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
      rw [hneg]
      linarith
    _ = volume := by
      change volume.withDensity (1 : GKEK.Phase d → ℝ≥0∞) = volume
      exact withDensity_one

end GKEK.Internal.Cauchy

end
