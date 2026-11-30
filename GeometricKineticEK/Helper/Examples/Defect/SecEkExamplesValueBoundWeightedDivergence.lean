/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundScaleWindow
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundDerivativeMass
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundLongitudinalIntegrability
public import GeometricKineticEK.Helper.Examples.Std.StdRealPowerLogLimits
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Divergence of the weighted derivative mass in the value-bound example
-/

@[expose] public section

open Filter MeasureTheory Set Topology

noncomputable section

namespace GKEK.Internal.Examples.Defect

/-- Section (sec:ek-examples). The thermal window carries a logarithmically divergent weighted
derivative mass. -/
theorem weighted_divergence :
    ∃ c : ℝ, 0 < c ∧ ∀ (δ : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → 0 < δ ε) →
      Tendsto δ (𝓝[>] 0) (𝓝 0) →
      Tendsto (fun ε : ℝ => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop →
      (∀ᶠ ε in 𝓝[>] 0,
        c * Real.log (1 / ε) ≤
          (∫ s in {s | valueBoundG s < 2 * δ ε},
            Real.exp (-GKEK.oscRemainder s / ε) *
              |deriv GKEK.oscRemainder s|) / ε) ∧
        Tendsto (fun ε : ℝ =>
          (∫ s in {s | valueBoundG s < 2 * δ ε},
            Real.exp (-GKEK.oscRemainder s / ε) *
              |deriv GKEK.oscRemainder s|) / ε)
          (𝓝[>] 0) atTop := by
  obtain ⟨_, cD, L₀, _, hcD, hL₀, hmass⟩ := derivative_mass
  let c : ℝ := Real.exp (-1) * cD / 4
  have hc : 0 < c := by
    dsimp [c]
    positivity
  refine ⟨c, hc, ?_⟩
  intro δ hδpos hδzero hδratio
  let L : ℝ → ℝ := fun ε => Real.sqrt (ε * Real.log (1 / ε))
  obtain ⟨hL, hwindow, hsmall⟩ := scale_window δ hδpos hδzero hδratio
  have hL₀event : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), L ε < L₀ := by
    exact hL.eventually (Iio_mem_nhds hL₀)
  have hlimits := GKEK.Internal.Examples.Std.realPowerLogLimits
    (a := 1) (by norm_num : (0 : ℝ) < 1)
  have hlog : Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] 0) atTop :=
    hlimits.2.2.2
  have hlogpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / ε) := by
    exact hlog.eventually (Ioi_mem_atTop 0)
  have hLower : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      c * Real.log (1 / ε) ≤
        (∫ s in {s | valueBoundG s < 2 * δ ε},
          Real.exp (-GKEK.oscRemainder s / ε) *
            |deriv GKEK.oscRemainder s|) / ε := by
    filter_upwards [eventually_mem_nhdsWithin, hwindow, hsmall 1 (by norm_num),
      hL₀event, hlogpos] with ε hε hwindowε hsmallε hLsmall hlogε
    have hε : 0 < ε := by simpa using hε
    obtain ⟨hLpos, hLactive⟩ := hwindowε
    let M : ℝ := L ε / 2
    have hMpos : 0 < M := by
      dsimp [M]
      exact div_pos hLpos (by norm_num)
    have hML : M < L ε := by
      dsimp [M]
      linarith
    have hMsmall : M < L₀ := lt_trans hML hLsmall
    have hprod : 0 < ε * Real.log (1 / ε) := mul_pos hε hlogε
    have hLsq : L ε ^ 2 = ε * Real.log (1 / ε) := by
      dsimp [L]
      rw [Real.sq_sqrt hprod.le]
    have hMsq : M ^ 2 = ε * Real.log (1 / ε) / 4 := by
      dsimp [M]
      rw [div_pow, hLsq]
      norm_num
    have hIocActive : Set.Ioc 0 M ⊆ {s : ℝ | valueBoundG s < 2 * δ ε} := by
      intro s hs
      have hsL : s < L ε := lt_of_le_of_lt hs.2 hML
      have hswindow : s ∈ Set.Ioo 0 (L ε) := ⟨hs.1, hsL⟩
      exact hLactive hswindow
    let f : ℝ → ℝ := fun s =>
      Real.exp (-GKEK.oscRemainder s / ε) *
        |deriv GKEK.oscRemainder s|
    have hActiveInt : IntegrableOn f {s : ℝ | valueBoundG s < 2 * δ ε} := by
      simpa only [f] using
        (longitudinal_integrability.2.2 ε (δ ε) hε (hδpos ε hε)).2
    have hActiveNonneg : 0 ≤ᵐ[volume.restrict {s : ℝ | valueBoundG s < 2 * δ ε}] f := by
      filter_upwards with s
      exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)
    have hIocIntegralLe :
        (∫ s in Set.Ioc 0 M, f s) ≤
          ∫ s in {s : ℝ | valueBoundG s < 2 * δ ε}, f s :=
      setIntegral_mono_set hActiveInt hActiveNonneg
        (Filter.Eventually.of_forall hIocActive)
    have hDerivInt : IntegrableOn
        (fun s : ℝ => |deriv GKEK.oscRemainder s|) (Set.Ioc 0 M) := by
      exact (longitudinal_integrability.2.1 0 M hMpos.le).mono_set Ioc_subset_Icc_self
    have hConstInt : IntegrableOn
        (fun s : ℝ => Real.exp (-1) *
          |deriv GKEK.oscRemainder s|) (Set.Ioc 0 M) :=
      hDerivInt.const_mul (Real.exp (-1))
    have hWeightedInt : IntegrableOn f (Set.Ioc 0 M) :=
      hActiveInt.mono_set hIocActive
    have hPointwise : ∀ s ∈ Set.Ioc 0 M,
        Real.exp (-1) * |deriv GKEK.oscRemainder s| ≤ f s := by
      intro s hs
      have hsL : s < L ε := lt_of_le_of_lt hs.2 hML
      have hswindow : s ∈ Set.Ioo 0 (L ε) := ⟨hs.1, hsL⟩
      have hrem := hsmallε s hswindow
      have hremAbs : |GKEK.oscRemainder s| ≤ ε := by
        simpa only [one_mul] using (div_le_iff₀ hε).mp hrem
      have hexpArg : -1 ≤ -GKEK.oscRemainder s / ε := by
        apply (le_div_iff₀ hε).2
        simpa only [neg_one_mul] using neg_le_neg (abs_le.mp hremAbs).2
      dsimp [f]
      exact mul_le_mul_of_nonneg_right (Real.exp_monotone hexpArg) (abs_nonneg _)
    have hWeightedLower :=
      setIntegral_mono_on hConstInt hWeightedInt measurableSet_Ioc hPointwise
    rw [integral_const_mul] at hWeightedLower
    have hMass := hmass M hMpos hMsmall
    have hMassLower : cD * M ^ 2 ≤
        ∫ s in Set.Ioc 0 M, |deriv GKEK.oscRemainder s| :=
      le_trans hMass.2 hMass.1
    have hScaledMass :=
      mul_le_mul_of_nonneg_left hMassLower (le_of_lt (Real.exp_pos (-1)))
    have hIntegralLower : Real.exp (-1) * cD * M ^ 2 ≤
        ∫ s in {s : ℝ | valueBoundG s < 2 * δ ε}, f s := by
      calc
        Real.exp (-1) * cD * M ^ 2 ≤
            Real.exp (-1) *
              ∫ s in Set.Ioc 0 M, |deriv GKEK.oscRemainder s| := by
          simpa only [mul_assoc] using hScaledMass
        _ ≤ ∫ s in Set.Ioc 0 M, f s := hWeightedLower
        _ ≤ ∫ s in {s : ℝ | valueBoundG s < 2 * δ ε}, f s := hIocIntegralLe
    have hFinalCoeff : c * Real.log (1 / ε) =
        (Real.exp (-1) * cD * M ^ 2) / ε := by
      rw [hMsq]
      dsimp [c]
      field_simp [ne_of_gt hε]
    calc
      c * Real.log (1 / ε) =
          (Real.exp (-1) * cD * M ^ 2) / ε := hFinalCoeff
      _ ≤ (∫ s in {s : ℝ | valueBoundG s < 2 * δ ε}, f s) / ε :=
        div_le_div_of_nonneg_right hIntegralLower hε.le
  have hclog : Tendsto (fun ε : ℝ => c * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) atTop := by
    simpa only [mul_comm] using hlog.atTop_mul_const hc
  have hdiverges : Tendsto
      (fun ε : ℝ =>
        (∫ s in {s : ℝ | valueBoundG s < 2 * δ ε},
          Real.exp (-GKEK.oscRemainder s / ε) *
            |deriv GKEK.oscRemainder s|) / ε)
      (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_mono' (𝓝[>] (0 : ℝ)) hLower hclog
  exact ⟨hLower, hdiverges⟩

end GKEK.Internal.Examples.Defect

end
