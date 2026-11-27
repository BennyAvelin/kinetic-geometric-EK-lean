/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Scale decay for the kinetic Cauchy--Schwarz path-access error

A step in the proof of equation (cp:eq:kinetic-cs-path-access-error). If `δ_ε / (ε log (1/ε)) → ∞`
as `ε ↓ 0`, then `ε < δ_ε` eventually and every coefficient `C ε ^ (-N) exp (-b δ_ε / (4 ε))` with
`b > 0` tends to `0`. -/

@[expose] public section

open Filter Topology

namespace GKEK.Internal.Diffusive

private theorem kineticCsPathAccessScaleDecayLog :
    Tendsto (fun ε : ℝ => Real.log (1 / ε)) (𝓝[>] (0 : ℝ)) atTop := by
  have h : Tendsto (fun ε : ℝ => Real.log (ε⁻¹)) (𝓝[>] (0 : ℝ)) atTop :=
    Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  simpa only [one_div] using h

private theorem kineticCsPathAccessScaleDecayOverEps {δ : ℝ → ℝ}
    (hδ : Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε => δ ε / ε) (𝓝[>] (0 : ℝ)) atTop := by
  have hlog := kineticCsPathAccessScaleDecayLog
  have hprod := hδ.atTop_mul_atTop₀ hlog
  apply (tendsto_congr' ?_).mp hprod
  filter_upwards [self_mem_nhdsWithin, hlog.eventually (eventually_gt_atTop 0)]
    with ε hε hεlog
  have hεne : ε ≠ 0 := ne_of_gt hε
  have hlogne : Real.log (1 / ε) ≠ 0 := ne_of_gt hεlog
  field_simp [hεne, hlogne]

private theorem kineticCsPathAccessScaleDecayGain {δ : ℝ → ℝ} {N b : ℝ} (hb : 0 < b)
    (hδ : Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε => b * δ ε / (4 * ε) - N * Real.log (1 / ε))
      (𝓝[>] (0 : ℝ)) atTop := by
  have hlog := kineticCsPathAccessScaleDecayLog
  rw [tendsto_atTop]
  intro R
  have hratio := hδ.eventually_ge_atTop (4 * (N + max R 0 + 1) / b)
  have hlogevent := hlog.eventually (eventually_ge_atTop 1)
  filter_upwards [hratio, hlogevent, self_mem_nhdsWithin] with ε hratioε hlogε hε
  have hεpos : 0 < ε := hε
  have hlogpos : 0 < Real.log (1 / ε) := lt_of_lt_of_le zero_lt_one hlogε
  have hmul := mul_le_mul_of_nonneg_right hratioε (le_of_lt hlogpos)
  have hratioBound : (N + max R 0 + 1) * Real.log (1 / ε) ≤ b * δ ε / (4 * ε) := by
    calc
      (N + max R 0 + 1) * Real.log (1 / ε) =
          (b / 4) * (4 * (N + max R 0 + 1) / b * Real.log (1 / ε)) := by
            field_simp [ne_of_gt hb]
      _ ≤ (b / 4) * (δ ε / (ε * Real.log (1 / ε)) * Real.log (1 / ε)) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = b * δ ε / (4 * ε) := by
        have hid : δ ε / (ε * Real.log (1 / ε)) * Real.log (1 / ε) = δ ε / ε := by
          field_simp [ne_of_gt hεpos, ne_of_gt hlogpos]
        rw [hid]
        ring
  have hRbound : R ≤ (max R 0 + 1) * Real.log (1 / ε) := by
    have hM : R ≤ max R 0 := le_max_left _ _
    have hmax : 0 ≤ max R 0 := le_max_right _ _
    nlinarith [mul_nonneg hmax (sub_nonneg.mpr hlogε)]
  nlinarith [hratioBound, hRbound]

private theorem kineticCsPathAccessScaleDecayCoeff {δ : ℝ → ℝ} {C N b : ℝ} (hb : 0 < b)
    (hδ : Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] (0 : ℝ)) atTop) :
    Tendsto (fun ε => C * ε ^ (-N) * Real.exp (-b * δ ε / (4 * ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hgain := kineticCsPathAccessScaleDecayGain (N := N) hb hδ
  have hexp := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hgain)
  have heq : (fun ε : ℝ => C * ε ^ (-N) * Real.exp (-b * δ ε / (4 * ε))) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => C * Real.exp (-(b * δ ε / (4 * ε) - N * Real.log (1 / ε))) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεpos : 0 < ε := hε
    have hp : ε ^ (-N) = Real.exp (N * Real.log (1 / ε)) := by
      rw [Real.rpow_def_of_pos hεpos, one_div, Real.log_inv]
      congr 1
      ring
    rw [mul_assoc, hp, ← Real.exp_add]
    congr 2
    ring
  have hconst : Tendsto (fun ε : ℝ =>
      C * Real.exp (-(b * δ ε / (4 * ε) - N * Real.log (1 / ε))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul hexp
  exact hconst.congr' heq.symm

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-access-error). If
`δ_ε / (ε log (1/ε)) → ∞` as `ε ↓ 0`, then `ε < δ_ε` eventually, and for all real `C`, `N` and every
`b > 0` the coefficient `C ε ^ (-N) exp (-b δ_ε / (4 ε))` tends to `0`. -/
theorem kineticCsPathAccessScaleDecay (δ : ℝ → ℝ)
    (hδ : Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] (0 : ℝ)) atTop) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ ε) ∧
      ∀ C N b : ℝ, 0 < b →
        Tendsto (fun ε => C * ε ^ (-N) * Real.exp (-b * δ ε / (4 * ε)))
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  refine ⟨?_, fun C N b hb => kineticCsPathAccessScaleDecayCoeff hb hδ⟩
  filter_upwards [(kineticCsPathAccessScaleDecayOverEps hδ).eventually_gt_atTop 1,
    self_mem_nhdsWithin] with ε h1 hε
  have hεpos : 0 < ε := hε
  rwa [lt_div_iff₀ hεpos, one_mul] at h1

end GKEK.Internal.Diffusive
