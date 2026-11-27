/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Positivity of the profile action from a positive endpoint value

The weak comparison step in the proof of Proposition (sh:prop:branches). The proof follows the last
part of the private `cuspExitProfileActionPos` in `ShPropBranchesExitFlatness`. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology

namespace GKEK.Internal.Cusp

/-- If `f` is positive at `δ` and continuous on `[0, δ]`, then `f` is positive on a left
neighbourhood `(a, δ)` of `δ` with `0 ≤ a < δ`. -/
private theorem cuspProfileActionPosOfValue_left_interval {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 δ)) (hfδ : 0 < f δ) :
    ∃ a : ℝ, 0 ≤ a ∧ a < δ ∧ ∀ s ∈ Ioo a δ, 0 < f s := by
  have hcont : ContinuousWithinAt f (Icc 0 δ) δ := hf δ ⟨hδ.le, le_rfl⟩
  have hev : ∀ᶠ s in 𝓝[Icc 0 δ] δ, 0 < f s := hcont.eventually (lt_mem_nhds hfδ)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hev
  refine ⟨max 0 (δ - r / 2), le_max_left _ _, max_lt hδ (by linarith), ?_⟩
  intro s hs
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs.1
  have hsr : δ - r / 2 < s := lt_of_le_of_lt (le_max_right _ _) hs.1
  refine hsub ⟨?_, ⟨hs0.le, hs.2.le⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.2]

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches) (helper of the
weak comparison step in the proof of Proposition (sh:prop:branches)): if `f` is continuous on
`[0, δ]` and `f δ > 0`, then the profile action `∫₀ᵟ √f` is positive. -/
theorem cuspProfileActionPosOfValue {f : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf : ContinuousOn f (Icc 0 δ)) (hfδ : 0 < f δ) : 0 < cuspProfileAction f δ := by
  obtain ⟨a, ha0, haδ, hpos⟩ := cuspProfileActionPosOfValue_left_interval hδ hf hfδ
  have hsqrt : ContinuousOn (fun s : ℝ => Real.sqrt (f s)) (Icc 0 δ) :=
    Real.continuous_sqrt.comp_continuousOn hf
  have hfi : Integrable (fun s : ℝ => Real.sqrt (f s)) (volume.restrict (Icc (0 : ℝ) δ)) :=
    hsqrt.integrableOn_compact isCompact_Icc
  have hsub : Ioo a δ ⊆ Function.support (fun s : ℝ => Real.sqrt (f s)) := fun s hs =>
    (Real.sqrt_pos.2 (hpos s hs)).ne'
  have hIoo : Ioo a δ ⊆ Icc 0 δ := fun s hs => ⟨ha0.trans hs.1.le, hs.2.le⟩
  have hmeasure : 0 < (volume.restrict (Icc (0 : ℝ) δ))
      (Function.support (fun s : ℝ => Real.sqrt (f s))) := by
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hIoo, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)
  exact (integral_pos_iff_support_of_nonneg (fun _ => Real.sqrt_nonneg _) hfi).2 hmeasure

end GKEK.Internal.Cusp
