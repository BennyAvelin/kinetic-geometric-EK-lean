/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product-cube measure transport

The phase-space coordinates identify a restricted product measure with Lebesgue measure
restricted to the corresponding phase-space product domain.
-/

@[expose] public noncomputable section

open MeasureTheory

namespace GKEK.Internal.Wells

/-- The phase-space identification carries the product of two measurable restrictions of Lebesgue
measure to the restriction on their product domain. This is the product-cube measure transport used
in the explicit momentum coefficient bounds for the Bogovskii moment estimate. -/
theorem bc_moment_phase_mk_measure_preserving {d : ℕ}
    (Qq Qp : Set (GKEK.Pos d)) (hQq : MeasurableSet Qq) (hQp : MeasurableSet Qp) :
    MeasurePreserving
      (fun y : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk y.1 y.2)
      ((volume.restrict Qq).prod (volume.restrict Qp))
      (volume.restrict {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp}) := by
  let f : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d :=
    fun y => GKEK.Phase.mk y.1 y.2
  have hf : MeasurePreserving f (volume : Measure (GKEK.Pos d × GKEK.Pos d)) volume := by
    simpa [f, GKEK.Phase.mk] using
      (WithLp.volume_preserving_toLp (GKEK.Pos d) (GKEK.Pos d))
  have hpre : f ⁻¹' {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp} = Qq ×ˢ Qp := by
    ext y
    simp [f, GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
      (WithLp.ofLp x).2)
    fun_prop
  have hD : MeasurableSet {x : GKEK.Phase d | x.q ∈ Qq ∧ x.p ∈ Qp} :=
    (hQq.preimage hq.measurable).inter (hQp.preimage hp.measurable)
  have hrestrict := hf.restrict_preimage hD
  have hprod : (volume.restrict Qq).prod (volume.restrict Qp) =
      (volume : Measure (GKEK.Pos d × GKEK.Pos d)).restrict (Qq ×ˢ Qp) :=
    Measure.prod_restrict Qq Qp
  simpa only [f, hpre, ← hprod] using hrestrict

end GKEK.Internal.Wells

end
