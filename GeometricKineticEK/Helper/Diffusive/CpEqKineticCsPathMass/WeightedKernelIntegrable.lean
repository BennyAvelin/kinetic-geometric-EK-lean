/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrability of the weighted kinetic Cauchy--Schwarz kernel
-/

@[expose] public section

open MeasureTheory Set
open scoped Topology ENNReal

namespace GKEK.Internal.Diffusive

/-- A step in the proof of equation (cp:eq:kinetic-cs-path-mass). The weighted path kernel and its
section at longitudinal coordinate zero are integrable on the bounded measurable domains. -/
theorem kineticCsWeightedKernelIntegrable {m : ℕ} {I : Set ℝ}
    {Y : Set (EuclideanSpace ℝ (Fin m))} (hI : MeasurableSet I)
    (hIbdd : Bornology.IsBounded I) (hY : MeasurableSet Y)
    (hYbdd : Bornology.IsBounded Y) (p : ℝ → ℝ) (hp : IntegrableOn p I volume)
    (chi : EuclideanSpace ℝ (Fin m) → ℝ) (hchi : Measurable chi)
    (hchiRange : ∀ y ∈ Y, chi y ∈ Set.Icc (0 : ℝ) 1)
    (F : ℝ × EuclideanSpace ℝ (Fin m) → ℝ) (hF : Continuous F) :
    IntegrableOn (fun c => chi c.2 * p c.1 * F c) (I ×ˢ Y) volume ∧
      IntegrableOn (fun y => chi y * F (0, y)) Y volume := by
  let E := EuclideanSpace ℝ (Fin m)
  let S : Set (ℝ × E) := (insert (0 : ℝ) I) ×ˢ Y
  have hSbdd : Bornology.IsBounded S := by
    exact Bornology.IsBounded.prod (hIbdd.insert 0) hYbdd
  have hScompact : IsCompact (closure S) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hSbdd.closure
  have hFcompact : IsCompact (F '' closure S) := hScompact.image hF
  obtain ⟨C₀, hC₀⟩ := hFcompact.bddAbove_image continuous_norm.continuousOn
  let C : ℝ := max C₀ 1
  have hCpos : 0 < C := by
    dsimp [C]
    exact lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  have hFbound : ∀ c ∈ S, ‖F c‖ ≤ C := by
    intro c hc
    have hbound := hC₀ ⟨F c, ⟨c, subset_closure hc, rfl⟩, rfl⟩
    exact hbound.trans (le_max_left C₀ 1)
  have hchiBound : ∀ y ∈ Y, ‖chi y‖ ≤ 1 := by
    intro y hy
    rw [Real.norm_eq_abs]
    rcases hchiRange y hy with ⟨hlo, hhi⟩
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hYfinite : volume Y < ∞ := hYbdd.measure_lt_top
  let μI : Measure ℝ := volume.restrict I
  let μY : Measure E := volume.restrict Y
  have hpI : Integrable p μI := by
    simpa [μI, IntegrableOn] using hp
  have hconstYOn : IntegrableOn (fun _ : E => (1 : ℝ)) Y volume :=
    IntegrableOn.of_bound hYfinite aestronglyMeasurable_const 1 (ae_of_all _ fun _ => by simp)
  have hconstY : Integrable (fun _ : E => (1 : ℝ)) μY := by
    simpa [μY, IntegrableOn] using hconstYOn
  have hpProd : Integrable (fun c : ℝ × E => p c.1) (μI.prod μY) := by
    simpa using hpI.mul_prod hconstY
  have hfactorMeas : Measurable (fun c : ℝ × E => chi c.2 * F c) := by
    exact (hchi.comp measurable_snd).mul hF.measurable
  have hpathMeas : AEStronglyMeasurable
      (fun c : ℝ × E => p c.1 * (chi c.2 * F c)) (μI.prod μY) := by
    exact hpI.aestronglyMeasurable.comp_fst.mul hfactorMeas.aestronglyMeasurable
  have hpathBound : ∀ᵐ c ∂(μI.prod μY),
      ‖p c.1 * (chi c.2 * F c)‖ ≤ ‖C * p c.1‖ := by
    rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (hI.prod hY)] with c hc
    have hchi := hchiBound c.2 hc.2
    have hF := hFbound c ⟨mem_insert_of_mem 0 hc.1, hc.2⟩
    calc
      ‖p c.1 * (chi c.2 * F c)‖ = ‖p c.1‖ * (‖chi c.2‖ * ‖F c‖) := by simp [norm_mul]
      _ ≤ ‖p c.1‖ * (1 * C) := by gcongr
      _ = ‖C * p c.1‖ := by
        have hnormC : ‖C‖ = C := by
          rw [Real.norm_eq_abs, abs_of_pos hCpos]
        calc
          ‖p c.1‖ * (1 * C) = C * ‖p c.1‖ := by ring
          _ = ‖C‖ * ‖p c.1‖ := by rw [hnormC]
          _ = ‖C * p c.1‖ := (norm_mul C (p c.1)).symm
  have hpath : Integrable
      (fun c : ℝ × E => p c.1 * (chi c.2 * F c)) (μI.prod μY) := by
    apply (hpProd.const_mul C).mono hpathMeas
    exact hpathBound
  have hpathOn : IntegrableOn (fun c : ℝ × E => chi c.2 * p c.1 * F c)
      (I ×ˢ Y) volume := by
    have hpath' : Integrable
        (fun c : ℝ × E => chi c.2 * p c.1 * F c) (μI.prod μY) := by
      convert hpath using 1
      ext c
      ring
    change Integrable _ (volume.restrict (I ×ˢ Y))
    rw [Measure.volume_eq_prod ℝ E, ← Measure.prod_restrict]
    simpa [μI, μY] using hpath'
  have hsectionMeas : Measurable (fun y : E => chi y * F (0, y)) := by
    exact hchi.mul (hF.measurable.comp (measurable_const.prodMk measurable_id))
  have hsection : IntegrableOn (fun y : E => chi y * F (0, y)) Y volume := by
    apply IntegrableOn.of_bound hYfinite hsectionMeas.aestronglyMeasurable C
    filter_upwards [ae_restrict_mem hY] with y hy
    have hF0 : ‖F (0, y)‖ ≤ C := by
      apply hFbound (0, y)
      exact ⟨by simp, hy⟩
    calc
      ‖chi y * F (0, y)‖ = ‖chi y‖ * ‖F (0, y)‖ := norm_mul _ _
      _ ≤ 1 * C := by
        exact mul_le_mul (hchiBound y hy) hF0 (norm_nonneg _) zero_le_one
      _ = C := by ring
  exact ⟨hpathOn, hsection⟩

end GKEK.Internal.Diffusive
