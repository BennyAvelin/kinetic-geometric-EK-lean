/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase

/-! # Integrability of time-truncated kernels -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

/-- The shift bound step in the proof of the whole-space translation estimate (proof route for ).
Continuity on a measurable time band and an integrable bound for the spatial `L¹` slices imply
measurability and integrability of the zero extension in time. -/
theorem measurable_integrable_truncatedTimeKernel {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (s : Set ℝ) [DecidablePred (· ∈ s)] (hs : MeasurableSet s)
    (k : ℝ × GKEK.Phase d → E) (hk : ContinuousOn k (Prod.fst ⁻¹' s))
    (b : ℝ → ℝ) (hb : IntegrableOn b s volume)
    (hbound : ∀ t ∈ s,
      eLpNorm (fun x : GKEK.Phase d => k (t, x)) 1 volume ≤ ENNReal.ofReal (b t)) :
    let K : ℝ × GKEK.Phase d → E := fun z => if z.1 ∈ s then k z else 0
    Measurable K ∧ Integrable K volume := by
  classical
  let K : ℝ × GKEK.Phase d → E := fun z => if z.1 ∈ s then k z else 0
  change Measurable K ∧ Integrable K volume
  have hKmeas : Measurable K := by
    have hpiece : Measurable ((Prod.fst ⁻¹' s).piecewise k fun _ => (0 : E)) :=
      hk.measurable_piecewise continuousOn_const (hs.preimage measurable_fst)
    have hEq : K = (Prod.fst ⁻¹' s).piecewise k (fun _ => (0 : E)) := by
      funext z
      by_cases hz : z.1 ∈ s <;> simp [K, hz]
    rw [hEq]
    exact hpiece
  have hsection (t : ℝ) :
      (∫⁻ x : GKEK.Phase d, ‖K (t, x)‖ₑ ∂volume) ≤
        s.indicator (fun u => ENNReal.ofReal (b u)) t := by
    by_cases ht : t ∈ s
    · rw [Set.indicator_of_mem ht]
      have hKsection : Measurable (fun x : GKEK.Phase d => K (t, x)) :=
        hKmeas.comp measurable_prodMk_left
      have hksection : Measurable (fun x : GKEK.Phase d => k (t, x)) := by
        simpa [K, ht] using hKsection
      calc
        (∫⁻ x : GKEK.Phase d, ‖K (t, x)‖ₑ ∂volume) =
            ∫⁻ x : GKEK.Phase d, ‖k (t, x)‖ₑ ∂volume := by
              congr 1
              funext x
              simp [K, ht]
        _ = eLpNorm (fun x : GKEK.Phase d => k (t, x)) 1 volume :=
          (eLpNorm_one_eq_lintegral_eNorm hksection.aestronglyMeasurable).symm
        _ ≤ ENNReal.ofReal (b t) := hbound t ht
    · simp [K, ht]
  have hmajorant :
      (∫⁻ t, s.indicator (fun u => ENNReal.ofReal (b u)) t ∂volume) < ∞ := by
    have hpointwise (t : ℝ) :
        s.indicator (fun u => ENNReal.ofReal (b u)) t ≤ ‖s.indicator b t‖ₑ := by
      by_cases ht : t ∈ s
      · simpa [Set.indicator, ht] using Real.ofReal_le_eNorm (b t)
      · simp [Set.indicator, ht]
    have hbI : Integrable (s.indicator b) volume := hb.integrable_indicator hs
    have hbfinite : (∫⁻ t, ‖s.indicator b t‖ₑ ∂volume) < ∞ := hbI.hasFiniteIntegral
    exact (lintegral_mono hpointwise).trans_lt hbfinite
  have hfinite : (∫⁻ z, ‖K z‖ₑ ∂volume) < ∞ := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    calc
      (∫⁻ z, ‖K z‖ₑ ∂(volume.prod volume)) =
          ∫⁻ t, ∫⁻ x, ‖K (t, x)‖ₑ ∂volume ∂volume :=
        lintegral_prod _ hKmeas.eNorm.aemeasurable
      _ ≤ ∫⁻ t, s.indicator (fun u => ENNReal.ofReal (b u)) t ∂volume :=
        lintegral_mono hsection
      _ < ∞ := hmajorant
  refine ⟨hKmeas, ?_⟩
  refine ⟨hKmeas.aestronglyMeasurable, ?_⟩
  rwa [hasFiniteIntegral_iff_eNorm]

end GKEK.Internal.Regularity

end
