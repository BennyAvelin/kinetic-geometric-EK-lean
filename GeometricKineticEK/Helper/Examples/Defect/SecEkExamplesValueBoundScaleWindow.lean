/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundRemainderBounds
public import GeometricKineticEK.Helper.Examples.Std.StdRealPowerLogLimits

/-!
# Thermal scale window in the value-bound example
-/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Examples.Defect

/-- Section (sec:ek-examples). The natural thermal window shrinks to zero, lies eventually in the
prescribed active set, and the frozen oscillatory remainder is uniformly small there. -/
theorem scale_window (δ : ℝ → ℝ) (hδpos : ∀ ε : ℝ, 0 < ε → 0 < δ ε)
    (hδzero : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hδratio : Tendsto (fun ε : ℝ => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop) :
    let L : ℝ → ℝ := fun ε => Real.sqrt (ε * Real.log (1 / ε))
    Tendsto L (𝓝[>] 0) (𝓝 0) ∧
      (∀ᶠ ε in 𝓝[>] 0, 0 < L ε ∧
        Set.Ioo 0 (L ε) ⊆ {s | valueBoundG s < 2 * δ ε}) ∧
        ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] 0,
          ∀ s ∈ Set.Ioo 0 (L ε), |GKEK.oscRemainder s| / ε ≤ η := by
  dsimp only
  have hlimits := GKEK.Internal.Examples.Std.realPowerLogLimits (a := 1) (by norm_num)
  have hlogpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < Real.log (1 / ε) := by
    exact hlimits.2.2.2.eventually (Ioi_mem_atTop 0)
  have hprod : Tendsto (fun ε : ℝ => ε * Real.log (1 / ε)) (𝓝[>] 0) (𝓝 0) := by
    have hquot := hδzero.mul hδratio.inv_tendsto_atTop
    have heq : (fun ε : ℝ => δ ε * (δ ε / (ε * Real.log (1 / ε)))⁻¹) =ᶠ[𝓝[>] 0]
        (fun ε : ℝ => ε * Real.log (1 / ε)) := by
      filter_upwards [eventually_mem_nhdsWithin, hlogpos] with ε hε hlog
      have hε : 0 < ε := by simpa using hε
      have hp : 0 < ε * Real.log (1 / ε) := mul_pos hε hlog
      have hδ : 0 < δ ε := hδpos ε hε
      field_simp [ne_of_gt hp, ne_of_gt hδ]
    have hquot0 : Tendsto (fun ε : ℝ => δ ε * (δ ε / (ε * Real.log (1 / ε)))⁻¹)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [Pi.inv_apply, mul_zero] using hquot
    exact (tendsto_congr' heq).1 hquot0
  have hlogsquare : Tendsto (fun ε : ℝ => ε * (Real.log (1 / ε)) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    exact hlimits.2.2.1.congr fun ε => by simp only [Real.rpow_eq_pow, Real.rpow_one]
  have hL : Tendsto (fun ε : ℝ => Real.sqrt (ε * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hprod
    have hcomp0 : Tendsto (Real.sqrt ∘ (fun ε : ℝ => ε * Real.log (1 / ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.sqrt_zero] using hcomp
    have heq : (Real.sqrt ∘ (fun ε : ℝ => ε * Real.log (1 / ε))) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ε : ℝ => Real.sqrt (ε * Real.log (1 / ε))) := by
      filter_upwards [] with ε
      rfl
    exact (tendsto_congr' heq).2 hcomp0
  have hratio : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      1 < δ ε / (ε * Real.log (1 / ε)) := by
    exact hδratio.eventually (Ioi_mem_atTop 1)
  have hwindow : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < Real.sqrt (ε * Real.log (1 / ε)) ∧
        Set.Ioo 0 (Real.sqrt (ε * Real.log (1 / ε))) ⊆
          {s | valueBoundG s < 2 * δ ε} := by
    filter_upwards [eventually_mem_nhdsWithin, hlogpos, hratio] with ε hε hlog hratio
    have hε : 0 < ε := by simpa using hε
    have hp : 0 < ε * Real.log (1 / ε) := mul_pos hε hlog
    have hδ : 0 < δ ε := hδpos ε hε
    have hpδ : ε * Real.log (1 / ε) < δ ε := by
      simpa only [one_mul] using (lt_div_iff₀ hp).mp hratio
    refine ⟨Real.sqrt_pos.2 hp, ?_⟩
    intro s hs
    rcases hs with ⟨hs0, hsL⟩
    change s ^ 2 < 2 * δ ε
    have hsSq : s ^ 2 < ε * Real.log (1 / ε) := by
      have h := (sq_lt_sq₀ (le_of_lt hs0) (Real.sqrt_nonneg _)).2 hsL
      rwa [Real.sq_sqrt hp.le] at h
    exact hsSq.trans (lt_of_lt_of_le hpδ (by linarith))
  have hsmall (η : ℝ) (hη : 0 < η) :
      ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε * (Real.log (1 / ε)) ^ 2 < 4 * η := by
    exact hlogsquare.eventually
      (Iio_mem_nhds (mul_pos (by norm_num : (0 : ℝ) < 4) hη))
  refine ⟨hL, hwindow, ?_⟩
  intro η hη
  filter_upwards [eventually_mem_nhdsWithin, hlogpos, hsmall η hη]
    with ε hε hlog hεsmall s hs
  have hε : 0 < ε := by simpa using hε
  rcases hs with ⟨hs0, hsL⟩
  have hp : 0 < ε * Real.log (1 / ε) := mul_pos hε hlog
  have hsSq : s ^ 2 < ε * Real.log (1 / ε) := by
    have h := (sq_lt_sq₀ (le_of_lt hs0) (Real.sqrt_nonneg _)).2 hsL
    rwa [Real.sq_sqrt hp.le] at h
  have hsFourth : s ^ 4 ≤ (ε * Real.log (1 / ε)) ^ 2 := by
    calc
      s ^ 4 = (s ^ 2) ^ 2 := by ring
      _ ≤ (ε * Real.log (1 / ε)) ^ 2 :=
        (sq_le_sq₀ (sq_nonneg s) hp.le).2 hsSq.le
  have hrem : |GKEK.oscRemainder s| ≤ s ^ 4 / 4 := by
    calc
      |GKEK.oscRemainder s| ≤ valueBoundG s ^ 2 / 4 :=
        GKEK.Internal.Examples.Defect.remainder_bounds.1 s
      _ = s ^ 4 / 4 := by simp only [valueBoundG]; ring
  calc
    |GKEK.oscRemainder s| / ε ≤ (s ^ 4 / 4) / ε :=
      div_le_div_of_nonneg_right hrem hε.le
    _ ≤ ((ε * Real.log (1 / ε)) ^ 2 / 4) / ε := by
      apply div_le_div_of_nonneg_right _ hε.le
      exact div_le_div_of_nonneg_right hsFourth (by norm_num)
    _ = ε * (Real.log (1 / ε)) ^ 2 / 4 := by
      field_simp [ne_of_gt hε]
    _ ≤ η := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).2
      linarith only [hεsmall]

end GKEK.Internal.Examples.Defect
