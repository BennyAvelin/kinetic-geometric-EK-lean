/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Wells.EqThermalRescaled.TestDerivatives

/-! # Integrability of the transport pairing -/

@[expose] public section

open MeasureTheory
open scoped ContDiff ENNReal

namespace GKEK.Internal.Regularity

set_option linter.style.haveILetI false in
/-- **A step in the proof of the distributional subsolution inequality** (the distributional
subsolution inequality). A smooth compact test has bounded transport on its support, so pairing it
with a locally square-integrable function gives an integrable product. -/
theorem subsolutionTransportPairingIntegrable {d : ℕ}
    (f φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (hf : MemLp f (2 : ℝ≥0∞) (volume.restrict (tsupport φ))) :
    Integrable (fun z => f z * GKEK.kineticTransport φ z) volume := by
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  let μK : Measure (ℝ × GKEK.Phase d) := volume.restrict K
  have hK : IsCompact K := by
    simpa [K, HasCompactSupport] using hφ.2
  have hderivs := GKEK.Internal.Wells.thermal_test_derivatives φ hφ.1
  have htimeContinuous : Continuous (GKEK.dT φ) := hderivs.1.1.continuous
  have hpositionContinuous : Continuous (GKEK.gradQ φ) := hderivs.2.1.1.continuous
  have hmomentumContinuous : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ ∞ (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
      exact WithLp.contDiff_ofLp.snd
    exact hp.continuous.comp continuous_snd
  have htransportContinuous : Continuous (GKEK.kineticTransport φ) := by
    unfold GKEK.kineticTransport
    exact htimeContinuous.add
      (continuous_inner.comp (hmomentumContinuous.prodMk hpositionContinuous))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn htransportContinuous.continuousOn
  have htransportMeasurable : AEStronglyMeasurable (GKEK.kineticTransport φ) μK :=
    htransportContinuous.continuousOn.aestronglyMeasurable hK.measurableSet
  have htransportBound : ∀ᵐ z ∂μK, ‖GKEK.kineticTransport φ z‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact hC z hz
  have htransportMem : MemLp (GKEK.kineticTransport φ) ⊤ μK :=
    memLp_top_of_bound htransportMeasurable C htransportBound
  have hproductTwo : MemLp
      (fun z => f z * GKEK.kineticTransport φ z) (2 : ℝ≥0∞) μK :=
    hf.mul htransportMem
  have hKfinite : volume K < (∞ : ℝ≥0∞) := hK.measure_lt_top
  letI krEqSubTransportFiniteMeasureK : IsFiniteMeasure μK := by
    refine ⟨?_⟩
    simpa [μK] using hKfinite
  have hproductOne : MemLp
      (fun z => f z * GKEK.kineticTransport φ z) (1 : ℝ≥0∞) μK :=
    hproductTwo.mono_exponent (by norm_num)
  have hproductIntegrable : Integrable
      (fun z => f z * GKEK.kineticTransport φ z) μK :=
    memLp_one_iff_integrable.mp hproductOne
  have hproductOnK : IntegrableOn
      (fun z => f z * GKEK.kineticTransport φ z) K volume := by
    simpa [IntegrableOn, μK] using hproductIntegrable
  have htimeZero : ∀ z, z ∉ K → GKEK.dT φ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hz'
    exact hz (hderivs.1.2 hz')
  have hpositionZero : ∀ z, z ∉ K → GKEK.gradQ φ z = 0 := by
    intro z hz
    apply image_eq_zero_of_notMem_tsupport
    intro hz'
    exact hz (hderivs.2.1.2 hz')
  have htransportZero : ∀ z, z ∉ K → GKEK.kineticTransport φ z = 0 := by
    intro z hz
    simp [GKEK.kineticTransport, htimeZero z hz, hpositionZero z hz]
  exact hproductOnK.integrable_of_forall_notMem_eq_zero (by
    intro z hz
    simp [htransportZero z hz])

end GKEK.Internal.Regularity

end
