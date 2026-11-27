/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.BandIntegrable
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.RetardedRegularity
public import GeometricKineticEK.Helper.Regularity.KrPropTranslShiftBound.DerivativeRegularity
public import GeometricKineticEK.Helper.Regularity.KrKPos
public import GeometricKineticEK.Helper.Regularity.KrEqK1

/-! # Integrability of truncated retarded kernels -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

private theorem truncatedRetardedScalarSliceBound {d : ℕ} (t : ℝ) (ht : 0 < t) :
    eLpNorm (fun x : GKEK.Phase d => retardedKernel t x) 1 volume ≤ ENNReal.ofReal 1 := by
  have hmass := kernelMassOne (d := d) (t := t) ht
  have hInt : Integrable (fun x : GKEK.Phase d => retardedKernel t x) volume :=
    integrable_of_integral_eq_one hmass
  have hnorm : (∫ x : GKEK.Phase d, ‖retardedKernel t x‖ ∂volume) = 1 := by
    calc
      (∫ x : GKEK.Phase d, ‖retardedKernel t x‖ ∂volume) =
          ∫ x : GKEK.Phase d, retardedKernel t x ∂volume := by
            apply integral_congr_ae
            filter_upwards with x
            rw [Real.norm_eq_abs, abs_of_nonneg (le_of_lt (kernelPositive ht x))]
      _ = 1 := hmass
  have hsm : AEStronglyMeasurable (fun x : GKEK.Phase d => retardedKernel t x) volume :=
    hInt.aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hsm,
    ← ofReal_integral_norm_eq_lintegral_eNorm hInt, hnorm]

private theorem truncatedRetardedRpowIntegrableOn {τ : ℝ} :
    IntegrableOn (fun t : ℝ => Real.rpow t (-(1 / 2 : ℝ))) (Set.Ioc 0 τ) volume := by
  have hpowMax :
      IntegrableOn (fun t : ℝ => Real.rpow t (-(1 / 2 : ℝ)))
        (Set.Ioc 0 (max 0 τ)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_left (0 : ℝ) τ)]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  exact hpowMax.mono_set (Set.Ioc_subset_Ioc_right (le_max_right (0 : ℝ) τ))

/-- The shift bound step in the proof of the whole-space translation estimate, using the retarded
Kolmogorov kernel, the derivative kernel estimates, and the truncated-kernel estimates in the proof
of the whole-space translation estimate. -/
theorem truncatedRetardedKernels_measurable_integrable {d : ℕ} (τ : ℝ) :
    let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
    let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      z.1 • GKEK.gradQ G z + GKEK.gradP G z
    let Gτ : ℝ × GKEK.Phase d → ℝ := fun z => if 0 < z.1 ∧ z.1 ≤ τ then G z else 0
    let k₁τ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
      if 0 < z.1 ∧ z.1 ≤ τ then k₁ z else 0
    (Measurable Gτ ∧ Integrable Gτ volume) ∧
      (Measurable k₁τ ∧ Integrable k₁τ volume) := by
  classical
  let G : ℝ × GKEK.Phase d → ℝ := fun z => retardedKernel z.1 z.2
  let k₁ : ℝ × GKEK.Phase d → GKEK.Pos d := fun z =>
    z.1 • GKEK.gradQ G z + GKEK.gradP G z
  let s : Set ℝ := Set.Ioc 0 τ
  have hs : MeasurableSet s := measurableSet_Ioc
  have hGcont : ContinuousOn G (Prod.fst ⁻¹' s) := by
    apply retardedKernel_contDiffOn_posTime.continuousOn.mono
    rintro z hz
    change z.1 ∈ Set.Ioc 0 τ at hz
    exact hz.1
  have hk₁cont : ContinuousOn k₁ (Prod.fst ⁻¹' s) := by
    apply derivativeKernel_contDiffOn_posTime.continuousOn.mono
    rintro z hz
    change z.1 ∈ Set.Ioc 0 τ at hz
    exact hz.1
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) s volume := by
    exact integrableOn_const (by simp [s])
  have hGbound : ∀ t ∈ s,
      eLpNorm (fun x : GKEK.Phase d => G (t, x)) 1 volume ≤ ENNReal.ofReal (1 : ℝ) := by
    intro t ht
    exact truncatedRetardedScalarSliceBound t ht.1
  have hGband := measurable_integrable_truncatedTimeKernel s hs G hGcont
    (fun _ => (1 : ℝ)) hconst hGbound
  obtain ⟨C, hC, hderiv⟩ := derivativeKernelBounds (d := d)
  obtain ⟨C₁, hC₁, hderiv₁⟩ := hderiv 1 (by norm_num)
  have hpow := truncatedRetardedRpowIntegrableOn (τ := τ)
  have hk₁bound : ∀ t ∈ s,
      eLpNorm (fun x : GKEK.Phase d => k₁ (t, x)) 1 volume ≤
        ENNReal.ofReal (C₁ * Real.rpow t (-(1 / 2 : ℝ))) := by
    intro t ht
    have htpos : 0 < t := ht.1
    have hslice := hderiv₁ t htpos
    have hfinite : eLpNorm (fun x : GKEK.Phase d => k₁ (t, x)) 1 volume < ⊤ := by
      simpa [k₁] using hslice.1
    have hreal : (eLpNorm (fun x : GKEK.Phase d => k₁ (t, x)) 1 volume).toReal ≤
        C₁ * Real.rpow t (-(1 / 2 : ℝ)) := by
      simpa [k₁] using hslice.2.1
    have hnonneg : 0 ≤ C₁ * Real.rpow t (-(1 / 2 : ℝ)) :=
      mul_nonneg hC₁.le (Real.rpow_nonneg (le_of_lt htpos) _)
    calc
      eLpNorm (fun x : GKEK.Phase d => k₁ (t, x)) 1 volume =
          ENNReal.ofReal (eLpNorm (fun x : GKEK.Phase d => k₁ (t, x)) 1 volume).toReal := by
            symm
            exact ENNReal.ofReal_toReal hfinite.ne
      _ ≤ ENNReal.ofReal (C₁ * Real.rpow t (-(1 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal hreal
  have hb₁ : IntegrableOn (fun t : ℝ => C₁ * Real.rpow t (-(1 / 2 : ℝ))) s volume := by
    exact hpow.const_mul C₁
  have hk₁band := measurable_integrable_truncatedTimeKernel s hs k₁ hk₁cont
    (fun t => C₁ * Real.rpow t (-(1 / 2 : ℝ))) hb₁ hk₁bound
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simpa [G, s, Set.mem_Ioc] using hGband.1
  · simpa [G, s, Set.mem_Ioc] using hGband.2
  · simpa [k₁, s, Set.mem_Ioc] using hk₁band.1
  · simpa [k₁, s, Set.mem_Ioc] using hk₁band.2

end GKEK.Internal.Regularity
