/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import Mathlib.Analysis.Normed.Affine.Isometry
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Almost everywhere zero slices for the positive cusp flux

A step in the proof of equation (sh:eq:positive-flux). -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Cusp

/-- Proves a step in the proof of equation (sh:eq:positive-flux): almost everywhere vanishing in
phase space pulls back through the measure preserving cusp chart, and Fubini gives almost everywhere
vanishing of the iterated slice integrals. -/
theorem cuspPositiveFluxSliceAeZero {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1)))
    (f : Phase d → ℝ)
    (hC : MeasurePreserving
      (fun z : ℝ × (EuclideanSpace ℝ (Fin (d - 1)) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) =>
          cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2)
      volume volume)
    (hf : f =ᵐ[(volume : Measure (Phase d))] 0) :
    (fun s => ∫ y, (∫ p₁, (∫ p', f (cuspChartPhase Ψ s y p₁ p') ∂volume)
      ∂volume) ∂volume) =ᵐ[(volume : Measure ℝ)] 0 := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hpull : ∀ᵐ z : ℝ × (E × (ℝ × E)) ∂volume,
      f (cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) = 0 := by
    have h := hC.quasiMeasurePreserving.ae hf
    filter_upwards [h] with z hz
    change f (cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) = 0 at hz
    exact hz
  have hprod : ∀ᵐ z : ℝ × (E × (ℝ × E)) ∂
      ((volume : Measure ℝ).prod
        ((volume : Measure E).prod ((volume : Measure ℝ).prod (volume : Measure E)))),
      f (cuspChartPhase Ψ z.1 z.2.1 z.2.2.1 z.2.2.2) = 0 := by
    simpa only [Measure.volume_eq_prod] using hpull
  have hiter₁ := Measure.ae_ae_of_ae_prod hprod
  have hresult : ∀ᵐ s ∂(volume : Measure ℝ),
      (∫ y, (∫ p₁, (∫ p', f (cuspChartPhase Ψ s y p₁ p') ∂volume)
        ∂volume) ∂volume) = 0 := by
    filter_upwards [hiter₁] with s hs
    have hiter₂ := Measure.ae_ae_of_ae_prod hs
    have hinner : ∀ᵐ y ∂(volume : Measure E),
        ∫ p₁, (∫ p', f (cuspChartPhase Ψ s y p₁ p') ∂volume) ∂volume = 0 := by
      filter_upwards [hiter₂] with y hy
      have hiter₃ := Measure.ae_ae_of_ae_prod hy
      have hp₁ : ∀ᵐ p₁ ∂(volume : Measure ℝ),
          ∫ p', f (cuspChartPhase Ψ s y p₁ p') ∂volume = 0 := by
        filter_upwards [hiter₃] with p₁ hp₁
        calc
          ∫ p', f (cuspChartPhase Ψ s y p₁ p') ∂volume = ∫ p', (0 : ℝ) ∂volume :=
            integral_congr_ae hp₁
          _ = 0 := by simp
      calc
        ∫ p₁, (∫ p', f (cuspChartPhase Ψ s y p₁ p') ∂volume) ∂volume =
            ∫ p₁, (0 : ℝ) ∂volume := integral_congr_ae hp₁
        _ = 0 := by simp
    calc
      ∫ y, (∫ p₁, (∫ p', f (cuspChartPhase Ψ s y p₁ p') ∂volume)
        ∂volume) ∂volume = ∫ y, (0 : ℝ) ∂volume := integral_congr_ae hinner
      _ = 0 := by simp
  exact hresult

end GKEK.Internal.Cusp

end
