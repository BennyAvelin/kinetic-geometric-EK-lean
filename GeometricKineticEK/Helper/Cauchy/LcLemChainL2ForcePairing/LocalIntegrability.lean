/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Local integrability for the force-pairing argument
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace GKEK.Internal.Cauchy

/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class:
local `L²` membership implies local integrability for scalar and vector fields, as used with the
momentum product rule. -/
theorem lionsForcePairingLocalMemLpToLocallyIntegrableForNormedSpace {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (u : ℝ × Phase d → E)
    (hu : GKEK.LocallyMemLpOn volume D u) :
    LocallyIntegrableOn u D (volume.prod volume) := by
  change LocallyIntegrableOn u D volume
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hu K hK hKD
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  let instCauchyLionsForcePairingFiniteMeasureOnCompact :
      IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hKfinite⟩
  exact hmem.integrable (by norm_num)

/-- The L² force pairing step in the proof of the initial-value chain rule for the L² weak class:
the scalar local `L²`-to-integrability estimate. -/
theorem lionsForcePairingLocalMemLpToLocallyIntegrable {d : ℕ}
    (D : Set (ℝ × Phase d)) (hD : IsOpen D) (u : ℝ × Phase d → ℝ)
    (hu : GKEK.LocallyMemLpOn volume D u) :
    LocallyIntegrableOn u D (volume.prod volume) :=
  lionsForcePairingLocalMemLpToLocallyIntegrableForNormedSpace D hD u hu

end GKEK.Internal.Cauchy
