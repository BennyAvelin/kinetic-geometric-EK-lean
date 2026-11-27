/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Local integrability from local `L²` membership
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Cauchy

set_option linter.style.haveILetI false in
/-- A step in the proof of equation (ca:eq:kinetic-mollified-equation): local `L²` membership
implies local integrability when the measure is finite on compact sets. -/
theorem locallyIntegrableOn_of_locallyMemLpOn {X E : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [LocallyCompactSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (D : Set X) (hD : IsOpen D)
    (f : X → E) (hf : GKEK.LocallyMemLpOn μ D f) : LocallyIntegrableOn f D μ := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem : MemLp f (2 : ℝ≥0∞) (μ.restrict K) := hf K hK hKD
  have hKfinite : μ K < (⊤ : ℝ≥0∞) := IsFiniteMeasureOnCompacts.lt_top_of_isCompact hK
  haveI cauchyMollifiedEquationLocalL1FiniteRestrict : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

end GKEK.Internal.Cauchy

end
