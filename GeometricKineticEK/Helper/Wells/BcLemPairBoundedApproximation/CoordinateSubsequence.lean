/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Basic

/-!
# Coordinate subsequences for bounded approximation

The subsequence extraction used in the bounded approximation step in the proof of the extension of
the moment pairing to bounded H₀¹ tests. -/

@[expose] public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace GKEK.Internal.Wells

private theorem bc_pair_eLpNorm_coordinate_le {d : ℕ} (f : GKEK.Pos d → GKEK.Pos d)
    (i : Fin d) (hf : eLpNorm f (2 : ℝ≥0∞) volume ≠ ∞) :
    eLpNorm (fun x => f x i) (2 : ℝ≥0∞) volume ≤ eLpNorm f (2 : ℝ≥0∞) volume := by
  apply eLpNorm_mono
    ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
      (aestronglyMeasurable_of_eLpNorm_ne_top hf))
  intro x
  exact PiLp.norm_apply_le (f x) i

/-- Extract a single subsequence with almost everywhere vector convergence and all coordinate `L²`
convergences for the bounded approximation step in the proof of the extension of the moment pairing
to bounded H₀¹ tests, sourced. -/
theorem bc_exists_subseq_coordinate_tendsto {d : ℕ}
    (Q : Set (GKEK.Pos d)) (hQ : MeasurableSet Q)
    (W : GKEK.Pos d → GKEK.Pos d) (V : ℕ → GKEK.Pos d → GKEK.Pos d)
    (J : ℕ → Fin d → GKEK.Pos d → GKEK.Pos d)
    (D : Fin d → GKEK.Pos d → GKEK.Pos d)
    (hV : Tendsto (fun n => eLpNorm (V n - Q.indicator W) 2 volume) atTop (𝓝 0))
    (hJ : ∀ j, Tendsto (fun n => eLpNorm (J n j - D j) 2 volume) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (∀ i, Tendsto
        (fun n => eLpNorm
          (fun x => Q.indicator (fun y => V (σ n) y i) x -
            Q.indicator (fun y => W y i) x) 2 volume) atTop (𝓝 0)) ∧
      (∀ i j, Tendsto
        (fun n => eLpNorm (fun x => J (σ n) j x i - D j x i) 2 volume)
          atTop (𝓝 0)) ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => V (σ n) x) atTop (𝓝 (Q.indicator W x))) := by
  have hmeasure : TendstoInMeasure volume V atTop (Q.indicator W) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hV
  obtain ⟨σ, hσ, hσae⟩ := hmeasure.exists_seq_tendsto_ae
  refine ⟨σ, hσ, ?_, ?_, hσae⟩
  · intro i
    have hbound (n : ℕ) :
        eLpNorm
          (fun x => Q.indicator (fun y => V n y i) x -
            Q.indicator (fun y => W y i) x) 2 volume ≤
          eLpNorm (V n - Q.indicator W) 2 volume := by
      have heq :
          (fun x => Q.indicator (fun y => V n y i) x -
            Q.indicator (fun y => W y i) x) =
          Q.indicator (fun x => (V n x - Q.indicator W x) i) := by
        funext x
        by_cases hx : x ∈ Q <;> simp [hx]
      rw [heq]
      by_cases hfinite : eLpNorm (V n - Q.indicator W) 2 volume = ∞
      · simp [hfinite]
      · exact (eLpNorm_indicator_le _ hQ.nullMeasurableSet).trans
          (bc_pair_eLpNorm_coordinate_le (V n - Q.indicator W) i hfinite)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hV.comp hσ.tendsto_atTop)
      (fun _ => by positivity)
      (fun n => hbound (σ n))
  · intro i j
    have hbound (n : ℕ) :
        eLpNorm (fun x => J n j x i - D j x i) 2 volume ≤
          eLpNorm (J n j - D j) 2 volume := by
      by_cases hfinite : eLpNorm (J n j - D j) 2 volume = ∞
      · simp [hfinite]
      · simpa using
          (bc_pair_eLpNorm_coordinate_le (J n j - D j) i hfinite)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((hJ j).comp hσ.tendsto_atTop)
      (fun _ => by positivity)
      (fun n => hbound (σ n))

end GKEK.Internal.Wells
