/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-! # Integrability of scalar test pairings in the smoothing argument -/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace GKEK.Internal.Regularity

/-- The smoothing step in the proof of the whole-space retarded representation. The smooth compact
test makes both scalar multipliers bounded and supported on its compact topological support. -/
theorem integrable_mul_transport_and_lapP {d : ℕ}
    (f φ : ℝ × GKEK.Phase d → ℝ) (hf : Integrable f)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    Integrable (fun w => f w * (-GKEK.kineticTransport φ w)) volume ∧
      Integrable (fun w => f w * GKEK.lapP φ w) volume := by
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hφ.2
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives φ hφ.1
  have htimeContinuous : Continuous (GKEK.dT φ) := hderivs.1.1.continuous
  have hpositionContinuous : Continuous (GKEK.gradQ φ) := hderivs.2.1.1.continuous
  have hmomentumContinuous : Continuous (fun w : ℝ × GKEK.Phase d => w.2.p) := by
    have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
      exact WithLp.contDiff_ofLp.snd
    exact hp.continuous.comp continuous_snd
  have htransportContinuous : Continuous (GKEK.kineticTransport φ) := by
    unfold GKEK.kineticTransport
    exact htimeContinuous.add
      (continuous_inner.comp (hmomentumContinuous.prodMk hpositionContinuous))
  have hlapContinuous : Continuous (GKEK.lapP φ) := hderivs.2.2.2.1
  have htimeZero : ∀ w, w ∉ K → GKEK.dT φ w = 0 := by
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hwt
    exact hw (hderivs.1.2 hwt)
  have hpositionZero : ∀ w, w ∉ K → GKEK.gradQ φ w = 0 := by
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hwp
    exact hw (hderivs.2.1.2 hwp)
  have htransportZero : ∀ w, w ∉ K → GKEK.kineticTransport φ w = 0 := by
    intro w hw
    simp [GKEK.kineticTransport, htimeZero w hw, hpositionZero w hw]
  have hlapZero : ∀ w, w ∉ K → GKEK.lapP φ w = 0 := by
    intro w hw
    apply image_eq_zero_of_notMem_tsupport
    intro hwl
    exact hw (hderivs.2.2.2.2 hwl)
  obtain ⟨Ctransport, hCtransport⟩ :=
    hK.exists_bound_of_continuousOn htransportContinuous.continuousOn
  obtain ⟨Clap, hClap⟩ := hK.exists_bound_of_continuousOn hlapContinuous.continuousOn
  have htransportBound : ∀ w, ‖-GKEK.kineticTransport φ w‖ ≤ max Ctransport 0 := by
    intro w
    by_cases hw : w ∈ K
    · rw [norm_neg]
      exact (hCtransport w hw).trans (le_max_left _ _)
    · rw [htransportZero w hw]
      simp
  have hlapBound : ∀ w, ‖GKEK.lapP φ w‖ ≤ max Clap 0 := by
    intro w
    by_cases hw : w ∈ K
    · exact (hClap w hw).trans (le_max_left _ _)
    · rw [hlapZero w hw]
      simp
  have htransportMeasurable :
      AEStronglyMeasurable (fun w => -GKEK.kineticTransport φ w) volume :=
    htransportContinuous.neg.aestronglyMeasurable
  have hlapMeasurable : AEStronglyMeasurable (GKEK.lapP φ) volume :=
    hlapContinuous.aestronglyMeasurable
  exact ⟨hf.mul_bdd htransportMeasurable (Filter.Eventually.of_forall htransportBound),
    hf.mul_bdd hlapMeasurable (Filter.Eventually.of_forall hlapBound)⟩

end GKEK.Internal.Regularity

end
