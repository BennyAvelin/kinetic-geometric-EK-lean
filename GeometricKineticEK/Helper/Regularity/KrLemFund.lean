/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemFundIntegrate
public import GeometricKineticEK.Helper.Regularity.KrLemFundTerminalLimit

/-! # Fundamental retarded-kernel representation

The fundamental identity. -/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace GKEK.Internal.Regularity

/-- The fundamental representation of a smooth compactly supported test (the fundamental identity).
-/
theorem fundamentalIdentity {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (z : ℝ × GKEK.Phase d) :
    ∃ hInt : Integrable (fun z' =>
      retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z).2 *
        (GKEK.kineticTransport φ z' - GKEK.lapP φ z')) volume,
      groupConvolution (fun w => retardedKernel w.1 w.2)
        (fun w => GKEK.kineticTransport φ w - GKEK.lapP φ w) z hInt = φ z := by
  classical
  let Kφ : ℝ × GKEK.Phase d → ℝ :=
    fun y => GKEK.kineticTransport φ y - GKEK.lapP φ y
  let Ψ : ℝ → ℝ := fun s =>
    ∫ w : GKEK.Phase d,
      retardedKernel (z.1 - s)
        (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
        φ (s, w) ∂volume
  let F : ℝ → ℝ := fun s =>
    ∫ w : GKEK.Phase d,
      retardedKernel (z.1 - s)
        (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
        Kφ (s, w) ∂volume
  have hI := fundamentalIntegralIdentity φ hφ z
  change (∀ s < z.1, HasDerivAt Ψ (F s) s) ∧
    Integrable F (volume.restrict (Iio z.1)) ∧
    ∃ hInt : Integrable (fun y =>
      retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).2 * Kφ y) volume,
      (∫ s in Iio z.1, F s ∂volume) =
        groupConvolution (fun y => retardedKernel y.1 y.2) Kφ z hInt at hI
  rcases hI with ⟨hDeriv, hFInt, hConv⟩
  have hIio : IntegrableOn F (Iio z.1) volume := hFInt
  have hIic : IntegrableOn F (Iic z.1) volume :=
    hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hT := fundamentalTerminalLimit φ hφ z
  change (∃ s₀ : ℝ, ∀ s < s₀, Ψ s = 0) ∧
    Tendsto Ψ (nhdsWithin z.1 (Iio z.1)) (𝓝 (φ z)) at hT
  rcases hT with ⟨⟨s₀, hZero⟩, hLimit⟩
  have hBot : Tendsto Ψ atBot (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Iio_mem_atBot s₀] with s hs
    exact (hZero s hs).symm
  let Ψ' := Function.update Ψ z.1 (φ z)
  have hCont : ContinuousWithinAt Ψ' (Iic z.1) z.1 := by
    rw [continuousWithinAt_update_same]
    simpa only [← Iic_sdiff_right] using hLimit
  have hDeriv' : ∀ s ∈ Iio z.1, HasDerivAt Ψ' (F s) s := by
    intro s hs
    have hs' : s < z.1 := hs
    apply (hDeriv s hs').congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hs'] with s' hs'
    exact Function.update_of_ne (ne_of_lt hs') _ _
  have hBot' : Tendsto Ψ' atBot (𝓝 0) := by
    apply hBot.congr'
    filter_upwards [Iio_mem_atBot z.1] with s hs
    exact (Function.update_of_ne (ne_of_lt hs) _ _).symm
  have hFTC : ∫ s in Iic z.1, F s ∂volume = φ z := by
    have h := integral_Iic_of_hasDerivAt_of_tendsto hCont hDeriv' hIic hBot'
    simpa [Ψ'] using h
  have hIioFTC : ∫ s in Iio z.1, F s ∂volume = φ z := by
    rw [← integral_Iic_eq_integral_Iio]
    exact hFTC
  rcases hConv with ⟨hInt, hConvEq⟩
  refine ⟨hInt, ?_⟩
  calc
    groupConvolution (fun w => retardedKernel w.1 w.2) Kφ z hInt =
        ∫ s in Iio z.1, F s ∂volume := hConvEq.symm
    _ = φ z := hIioFTC

end GKEK.Internal.Regularity

end
