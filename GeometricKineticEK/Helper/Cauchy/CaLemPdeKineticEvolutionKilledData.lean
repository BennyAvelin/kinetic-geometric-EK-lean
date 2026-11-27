/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Bounded data for the killed kinetic evolution
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace GKEK.Internal.Cauchy

/-- The killed evolution has bounded initial datum, zero source, and bounded nonnegative absorption
(the killed data step in the proof of Lemma (ca:lem:pde-kinetic-evolution)). -/
theorem pdeKineticEvolutionKilledData {d : ℕ} (hd : 1 ≤ d) (B : Set (Phase d))
    (hB : MeasurableSet B) (k : ℝ) (hk : 0 < k) :
    ∀ T : ℝ, 0 < T →
      GKEK.IsBoundedKineticCauchyData T (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
        (fun x => k * B.indicator (fun _ => 1) x) := by
  have _hDimension : 1 ≤ d := hd
  have hInitialMeasurable :
      Measurable (Bᶜ.indicator (fun _ : Phase d => (1 : ℝ))) :=
    Measurable.indicator measurable_const hB.compl
  have hSourceMeasurable :
      Measurable (fun _ : ℝ × Phase d => (0 : ℝ)) := measurable_const
  have hAbsorptionMeasurable :
      Measurable (fun x => k * B.indicator (fun _ : Phase d => (1 : ℝ)) x) :=
    measurable_const.mul (Measurable.indicator measurable_const hB)
  intro T hT
  have _hPositiveTime : 0 < T := hT
  refine ⟨?_, ?_, ?_, ?_⟩
  · change MemLp (Bᶜ.indicator (fun _ : Phase d => (1 : ℝ))) ⊤
      (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hInitialMeasurable.aestronglyMeasurable 1
    filter_upwards with x
    by_cases hx : x ∈ Bᶜ <;> simp [hx]
  · change MemLp (fun _ : ℝ × Phase d => (0 : ℝ)) ⊤
      (volume.restrict (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))))
    apply memLp_top_of_bound hSourceMeasurable.aestronglyMeasurable 0
    exact ae_of_all _ (fun _ => by simp)
  · change MemLp (fun x => k * B.indicator (fun _ : Phase d => (1 : ℝ)) x) ⊤
      (volume.restrict Set.univ)
    rw [Measure.restrict_univ]
    apply memLp_top_of_bound hAbsorptionMeasurable.aestronglyMeasurable k
    filter_upwards with x
    by_cases hx : x ∈ B
    · simp [hx, abs_of_pos hk]
    · rw [Set.indicator_of_notMem hx, mul_zero, norm_zero]
      exact hk.le
  · filter_upwards with x
    by_cases hx : x ∈ B
    · simpa [hx] using hk.le
    · simp [hx]

end GKEK.Internal.Cauchy
