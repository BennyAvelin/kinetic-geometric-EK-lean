/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Restriction of a prefix energy identity to a subinterval -/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Wells

private theorem cauchyEnergyIntegralIocSplit (T : ℝ) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioo 0 T) volume) (t₁ t₂ : ℝ)
    (ht₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    ∫ s in Ioc 0 t₂, f s ∂volume =
      (∫ s in Ioc 0 t₁, f s ∂volume) + ∫ s in Ioc t₁ t₂, f s ∂volume := by
  have hfIoc : IntegrableOn f (Ioc 0 T) volume :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp hf
  have h01 : IntervalIntegrable f volume 0 t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁]
    exact hfIoc.mono_set (by
      intro s hs
      exact ⟨hs.1, le_trans hs.2 (le_trans h₁₂ ht₂)⟩)
  have h12 : IntervalIntegrable f volume t₁ t₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h₁₂]
    exact hfIoc.mono_set (by
      intro s hs
      exact ⟨lt_of_le_of_lt ht₁ hs.1, le_trans hs.2 ht₂⟩)
  simpa only [intervalIntegral.integral_of_le ht₁,
    intervalIntegral.integral_of_le h₁₂,
    intervalIntegral.integral_of_le (le_trans ht₁ h₁₂)] using
    (intervalIntegral.integral_add_adjacent_intervals h01 h12).symm

/-- **A step in the proof of equation (eq:cauchy-energy)**: if the energy balance holds on every
prefix of `[0,T]`, subtracting the two prefixes gives the balance on every half-open subinterval
`[t₁,t₂]`. -/
theorem cauchy_energy_subinterval (T : ℝ) (E D S : ℝ → ℝ) (E₀ : ℝ)
    (hD : IntegrableOn D (Ioo 0 T) volume) (hS : IntegrableOn S (Ioo 0 T) volume)
    (hprefix : ∀ t ∈ Icc 0 T,
      E t + ∫ s in Ioo 0 t, D s ∂volume = E₀ + ∫ s in Ioo 0 t, S s ∂volume)
    (t₁ t₂ : ℝ) (ht₁ : 0 ≤ t₁) (h₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    E t₂ + ∫ s in Ioc t₁ t₂, D s ∂volume =
      E t₁ + ∫ s in Ioc t₁ t₂, S s ∂volume := by
  have hpref₁ := hprefix t₁ ⟨ht₁, le_trans h₁₂ ht₂⟩
  have hpref₂ := hprefix t₂ ⟨le_trans ht₁ h₁₂, ht₂⟩
  simp_rw [setIntegral_congr_set Ioo_ae_eq_Ioc] at hpref₁ hpref₂
  have hDsplit := cauchyEnergyIntegralIocSplit T D hD t₁ t₂ ht₁ h₁₂ ht₂
  have hSsplit := cauchyEnergyIntegralIocSplit T S hS t₁ t₂ ht₁ h₁₂ ht₂
  have hDsub : ∫ s in Ioc t₁ t₂, D s ∂volume =
      (∫ s in Ioc 0 t₂, D s ∂volume) - ∫ s in Ioc 0 t₁, D s ∂volume := by
    rw [hDsplit]
    ring
  have hSsub : ∫ s in Ioc t₁ t₂, S s ∂volume =
      (∫ s in Ioc 0 t₂, S s ∂volume) - ∫ s in Ioc 0 t₁, S s ∂volume := by
    rw [hSsplit]
    ring
  rw [hDsub, hSsub]
  linarith

end GKEK.Internal.Wells
