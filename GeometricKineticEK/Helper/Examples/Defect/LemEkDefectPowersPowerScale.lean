/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import GeometricKineticEK.Helper.Examples.Std.StdRealPowerLogLimits

/-!
# Admissibility of the power scale in the defect estimate
-/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Examples.Defect

/-- The power scale step in the proof of Lemma (lem:ek-defect-powers). -/
theorem power_scale (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    (∀ ε : ℝ, 0 < ε → 0 < ε ^ σ) ∧
      MonotoneOn (fun ε : ℝ => ε ^ σ) (Set.Ioi 0) ∧
        Tendsto (fun ε : ℝ => ε ^ σ) (𝓝[>] 0) (𝓝 0) ∧
          Tendsto (fun ε : ℝ => ε ^ σ / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop := by
  have hlog : 0 < 1 - σ := by linarith
  have hlimits := GKEK.Internal.Examples.Std.realPowerLogLimits hlog
  have hprod : Tendsto (fun ε : ℝ => ε ^ (1 - σ) * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := hlimits.2.1
  have hεlt1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 := by
    exact (eventually_lt_nhds (a := (0 : ℝ)) (b := 1) (by norm_num)).filter_mono
      nhdsWithin_le_nhds
  have hprod_pos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      0 < ε ^ (1 - σ) * Real.log (1 / ε) := by
    filter_upwards [eventually_mem_nhdsWithin, hεlt1] with ε hε hε1
    have hε : 0 < ε := by simpa using hε
    exact mul_pos (Real.rpow_pos_of_pos hε _) (Real.log_pos (one_lt_one_div hε hε1))
  have hprod_within : Tendsto (fun ε : ℝ => ε ^ (1 - σ) * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hprod, hprod_pos⟩
  have hrecip : Tendsto (fun ε : ℝ => (ε ^ (1 - σ) * Real.log (1 / ε))⁻¹)
      (𝓝[>] (0 : ℝ)) atTop := hprod_within.inv_tendsto_nhdsGT_zero
  have hquot_eq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ε ^ σ / (ε * Real.log (1 / ε)) =
        (ε ^ (1 - σ) * Real.log (1 / ε))⁻¹ := by
    filter_upwards [eventually_mem_nhdsWithin, hεlt1] with ε hε hε1
    have hε : 0 < ε := by simpa using hε
    have hlogpos : 0 < Real.log (1 / ε) :=
      Real.log_pos (one_lt_one_div hε hε1)
    have hpowpos : 0 < ε ^ (1 - σ) := Real.rpow_pos_of_pos hε _
    rw [Real.rpow_sub hε 1 σ, Real.rpow_one]
    field_simp
  have hquot : Tendsto (fun ε : ℝ => ε ^ σ / (ε * Real.log (1 / ε)))
      (𝓝[>] (0 : ℝ)) atTop := (tendsto_congr' hquot_eq).mpr hrecip
  refine ⟨?_, ?_, ?_, hquot⟩
  · intro ε hε
    exact Real.rpow_pos_of_pos hε σ
  · intro ε hε δ hδ hεδ
    exact Real.rpow_le_rpow (le_of_lt hε) hεδ hσ0.le
  · exact (GKEK.Internal.Examples.Std.realPowerLogLimits hσ0).1

end GKEK.Internal.Examples.Defect
