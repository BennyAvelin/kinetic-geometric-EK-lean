/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Active interval length for defect powers
-/

@[expose] public section

open MeasureTheory Set

namespace GKEK.Internal.Examples.Defect

private lemma convex_lower_outside_window (ℓ c h : ℝ) {I : Set ℝ} {g : ℝ → ℝ}
    (hconv : ConvexOn ℝ I g) (hzero : (0 : ℝ) ∈ I) (hgzero : g 0 = 0)
    (hgnonneg : ∀ s ∈ I, 0 ≤ g s) (hh : 0 < h) (_hhI : Set.Icc (-h) h ⊆ I)
    (hpower : ∀ s, |s| ≤ h → c * |s| ^ ℓ ≤ g s) {s : ℝ} (hsI : s ∈ I)
    (hsabs : h ≤ |s|) : c * h ^ ℓ ≤ g s := by
  by_cases hs : 0 ≤ s
  · have hhs : h ≤ s := by simpa [abs_of_nonneg hs] using hsabs
    have hseg : h ∈ segment ℝ (0 : ℝ) s :=
      Icc_subset_segment ⟨hh.le, hhs⟩
    have hcv := hconv.le_on_segment hzero hsI hseg
    have habs : |h| ≤ h := by simp [abs_of_pos hh]
    have hend : c * h ^ ℓ ≤ g h := by simpa [abs_of_pos hh] using hpower h habs
    rw [hgzero, max_eq_right (hgnonneg s hsI)] at hcv
    exact hend.trans hcv
  · have hsneg : s < 0 := lt_of_not_ge hs
    have hsh : s ≤ -h := by
      rw [abs_of_neg hsneg] at hsabs
      linarith
    have hseg : -h ∈ segment ℝ s (0 : ℝ) :=
      Icc_subset_segment ⟨hsh, by linarith⟩
    have hcv := hconv.le_on_segment hsI hzero hseg
    have habs : |-h| ≤ h := by simp [abs_neg, abs_of_nonneg hh.le]
    have hend : c * h ^ ℓ ≤ g (-h) := by
      simpa [abs_neg, abs_of_nonneg hh.le] using hpower (-h) habs
    rw [hgzero, max_eq_left (hgnonneg s hsI)] at hcv
    exact hend.trans hcv

/-- The active length step in the proof of Lemma (lem:ek-defect-powers): the convex active set lies
in its power radius, and its longitudinal power integral has the stated scale. -/
theorem active_length (ℓ c r : ℝ) (hℓ : 1 ≤ ℓ) (hc : 0 < c) (hr : 0 ≤ r) :
    ∃ Cᵣ : ℝ, 0 ≤ Cᵣ ∧ ∀ (I : Set ℝ) (g : ℝ → ℝ) (h : ℝ), IsOpen I → ConvexOn ℝ I g →
      (0 : ℝ) ∈ I → g 0 = 0 → (∀ s ∈ I, 0 ≤ g s) → 0 < h → Set.Icc (-h) h ⊆ I →
      (∀ s, |s| ≤ h → c * |s| ^ ℓ ≤ g s) → ∀ δ : ℝ, 0 < 2 * δ → 2 * δ < c * h ^ ℓ →
      let Sδ : Set ℝ := {s | s ∈ I ∧ g s < 2 * δ}
      let Rδ : ℝ := Real.rpow (2 * δ / c) (1 / ℓ)
      MeasurableSet Sδ ∧ Sδ ⊆ {s | |s| < Rδ} ∧ Set.Ioo (-Rδ) Rδ ⊆ Set.Ioo (-h) h ∧
        IntegrableOn (fun s : ℝ => |s| ^ r) (Set.Ioo (-Rδ) Rδ) ∧
        IntegrableOn (fun s : ℝ => |s| ^ r) Sδ ∧
        (∫ s in Sδ, |s| ^ r) ≤ Cᵣ * δ ^ ((r + 1) / ℓ) := by
  let p : ℝ := (r + 1) / ℓ
  let Cᵣ : ℝ := 2 * (2 / c) ^ p
  have hℓpos : 0 < ℓ := by linarith
  have hp : 0 < p := by dsimp [p]; positivity
  have hCᵣ : 0 ≤ Cᵣ := by
    dsimp [Cᵣ]
    positivity
  refine ⟨Cᵣ, hCᵣ, ?_⟩
  intro I g h hI hconv hzero hgzero hgnonneg hh hhI hpower δ hδpos hδrange
  let Sδ : Set ℝ := {s | s ∈ I ∧ g s < 2 * δ}
  let Rδ : ℝ := Real.rpow (2 * δ / c) (1 / ℓ)
  have hqpos : 0 < 2 * δ / c := by positivity
  have hRpos : 0 < Rδ := Real.rpow_pos_of_pos hqpos _
  have hRpow : Rδ ^ ℓ = 2 * δ / c := by
    dsimp [Rδ]
    simpa only [one_div] using Real.rpow_inv_rpow (le_of_lt hqpos) (ne_of_gt hℓpos)
  have hq_lt : 2 * δ / c < h ^ ℓ :=
    (div_lt_iff₀ hc).2 (by simpa only [mul_comm] using hδrange)
  have hRlt : Rδ < h := by
    apply (Real.rpow_lt_rpow_iff (le_of_lt hRpos) hh.le hℓpos).1
    rw [hRpow]
    exact hq_lt
  have hSopen : IsOpen Sδ := by
    change IsOpen (I ∩ g ⁻¹' Set.Iio (2 * δ))
    exact (hconv.continuousOn hI).isOpen_inter_preimage hI isOpen_Iio
  have hSmeas : MeasurableSet Sδ := hSopen.measurableSet
  have hSradius : Sδ ⊆ {s | |s| < Rδ} := by
    intro s hsS
    rcases hsS with ⟨hsI, hgs⟩
    have hsh : |s| < h := by
      by_contra hnot
      have hle : h ≤ |s| := le_of_not_gt hnot
      have houtside := convex_lower_outside_window ℓ c h hconv hzero hgzero hgnonneg hh hhI
        hpower hsI hle
      exact (not_le_of_gt hδrange) (houtside.trans hgs.le)
    have hlocal := (hpower s hsh.le).trans_lt hgs
    have hlocal' : |s| ^ ℓ < 2 * δ / c :=
      (lt_div_iff₀ hc).2 (by simpa only [mul_comm] using hlocal)
    have hspow : |s| ^ ℓ < Rδ ^ ℓ := by rw [hRpow]; exact hlocal'
    exact (Real.rpow_lt_rpow_iff (abs_nonneg s) (le_of_lt hRpos) hℓpos).1 hspow
  have hwindow : Set.Ioo (-Rδ) Rδ ⊆ Set.Ioo (-h) h := by
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfun : Continuous (fun s : ℝ => |s| ^ r) := by
    exact continuous_abs.rpow_const (fun s => Or.inr hr)
  have hwindowInt : IntegrableOn (fun s : ℝ => |s| ^ r) (Set.Ioo (-Rδ) Rδ) := by
    apply (hfun.continuousOn.integrableOn_compact isCompact_Icc).mono_set
    exact Set.Ioo_subset_Icc_self
  have hSradIoo : Sδ ⊆ Set.Ioo (-Rδ) Rδ := by
    intro s hs
    have hsabs : |s| < Rδ := hSradius hs
    exact abs_lt.mp hsabs
  have hSInt : IntegrableOn (fun s : ℝ => |s| ^ r) Sδ :=
    hwindowInt.mono_set (by
      intro s hs
      exact hSradIoo hs)
  have hwindowNonneg : 0 ≤ᵐ[volume.restrict (Set.Ioo (-Rδ) Rδ)]
      (fun s : ℝ => |s| ^ r) := by
    filter_upwards with s
    exact Real.rpow_nonneg (abs_nonneg s) r
  have hsubsetIntegral :
      (∫ s in Sδ, |s| ^ r) ≤ ∫ s in Set.Ioo (-Rδ) Rδ, |s| ^ r :=
    setIntegral_mono_set hwindowInt hwindowNonneg (by
      filter_upwards with s hs
      exact hSradIoo hs)
  have hwindowMeasure : volume (Set.Ioo (-Rδ) Rδ) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hconstInt : IntegrableOn (fun _ : ℝ => Rδ ^ r) (Set.Ioo (-Rδ) Rδ) :=
    integrableOn_const hwindowMeasure
  have hwindowUpper :
      (∫ s in Set.Ioo (-Rδ) Rδ, |s| ^ r) ≤
        ∫ s in Set.Ioo (-Rδ) Rδ, Rδ ^ r := by
    apply setIntegral_mono_on hwindowInt hconstInt measurableSet_Ioo
    intro s hs
    exact Real.rpow_le_rpow (abs_nonneg s) (le_of_lt (abs_lt.mpr hs)) hr
  have hconstIntegral :
      (∫ s in Set.Ioo (-Rδ) Rδ, Rδ ^ r) = 2 * Rδ * Rδ ^ r := by
    rw [MeasureTheory.integral_const, MeasureTheory.measureReal_restrict_apply_univ,
      Real.volume_real_Ioo, max_eq_left (by linarith : 0 ≤ Rδ - -Rδ)]
    simp only [smul_eq_mul]
    ring
  have hpowerIntegral :
      (∫ s in Sδ, |s| ^ r) ≤ 2 * Rδ ^ (r + 1) := by
    calc
      (∫ s in Sδ, |s| ^ r) ≤ ∫ s in Set.Ioo (-Rδ) Rδ, |s| ^ r := hsubsetIntegral
      _ ≤ ∫ s in Set.Ioo (-Rδ) Rδ, Rδ ^ r := hwindowUpper
      _ = 2 * Rδ * Rδ ^ r := hconstIntegral
      _ = 2 * Rδ ^ (r + 1) := by
        have hadd : Rδ ^ (r + 1) = Rδ ^ r * Rδ := by
          rw [Real.rpow_add hRpos r 1]
          simp
        calc
          2 * Rδ * Rδ ^ r = 2 * (Rδ ^ r * Rδ) := by ring
          _ = 2 * Rδ ^ (r + 1) := by rw [hadd]
  have hpExp : (1 / ℓ) * (r + 1) = p := by
    dsimp [p]
    field_simp [ne_of_gt hℓpos]
  have hscale : Rδ ^ (r + 1) = (2 / c) ^ p * δ ^ p := by
    calc
      Rδ ^ (r + 1) = (2 * δ / c) ^ ((1 / ℓ) * (r + 1)) := by
        dsimp [Rδ]
        rw [← Real.rpow_mul (le_of_lt hqpos)]
      _ = (2 * δ / c) ^ p := by rw [hpExp]
      _ = ((2 / c) * δ) ^ p := by
        congr 1
        field_simp [ne_of_gt hc]
      _ = (2 / c) ^ p * δ ^ p := Real.mul_rpow (by positivity) (le_of_lt (by linarith))
  have hfinal :
      (∫ s in Sδ, |s| ^ r) ≤ Cᵣ * δ ^ p := by
    calc
      (∫ s in Sδ, |s| ^ r) ≤ 2 * Rδ ^ (r + 1) := hpowerIntegral
      _ = Cᵣ * δ ^ p := by rw [hscale]; dsimp [Cᵣ]; ring
  change MeasurableSet Sδ ∧ Sδ ⊆ {s | |s| < Rδ} ∧
    Set.Ioo (-Rδ) Rδ ⊆ Set.Ioo (-h) h ∧
    IntegrableOn (fun s : ℝ => |s| ^ r) (Set.Ioo (-Rδ) Rδ) ∧
    IntegrableOn (fun s : ℝ => |s| ^ r) Sδ ∧
    (∫ s in Sδ, |s| ^ r) ≤ Cᵣ * δ ^ ((r + 1) / ℓ)
  exact ⟨hSmeas, hSradius, hwindow, hwindowInt, hSInt, by simpa only [p] using hfinal⟩

end GKEK.Internal.Examples.Defect

end
