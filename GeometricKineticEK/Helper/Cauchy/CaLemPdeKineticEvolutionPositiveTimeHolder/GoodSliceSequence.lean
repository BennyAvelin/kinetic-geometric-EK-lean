/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Good time slices converging to a terminal time -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Cauchy

/-- The positive time Hölder step in the proof of Lemma (ca:lem:pde-kinetic-evolution). A
representative that agrees locally almost everywhere with the time slices has a sequence of good
slices approaching the terminal time from below. -/
theorem pdeKineticHolderGoodSliceSequence {d : ℕ} (a t : ℝ) (hat : a < t)
    (u : ℝ → Phase d → ℝ) (v : ℝ × Phase d → ℝ)
    (hAE : ∀ K : Set (Phase d), IsCompact K →
      v =ᵐ[volume.restrict (Icc a t ×ˢ K)] Function.uncurry u) :
    ∃ s : ℕ → ℝ,
      (∀ n, s n ∈ Ioo a t ∧ (fun x => v (s n, x)) =ᵐ[volume] u (s n)) ∧
        Tendsto s atTop (𝓝 t) := by
  have hAErect : ∀ᵐ z ∂volume.restrict (Icc a t ×ˢ (Set.univ : Set (Phase d))),
      v z = Function.uncurry u z := by
    have hAEcover :
        ∀ᵐ z ∂volume.restrict
          (⋃ n : ℕ, Icc a t ×ˢ compactCovering (Phase d) n),
          v z = Function.uncurry u z := by
      rw [ae_restrict_iUnion_iff]
      intro n
      exact hAE (compactCovering (Phase d) n) (isCompact_compactCovering (Phase d) n)
    have hcover : (⋃ n : ℕ, compactCovering (Phase d) n) = (Set.univ : Set (Phase d)) :=
      iUnion_compactCovering (Phase d)
    have hsets : (⋃ n : ℕ, Icc a t ×ˢ compactCovering (Phase d) n) =
        Icc a t ×ˢ (Set.univ : Set (Phase d)) := by
      rw [← Set.prod_iUnion, hcover]
    simpa only [hsets, Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
      using hAEcover
  have hGood : ∀ᵐ r ∂volume.restrict (Icc a t),
      (fun x => v (r, x)) =ᵐ[volume] u r := by
    have hAEprod : ∀ᵐ z ∂(volume.restrict (Icc a t)).prod volume,
        v z = Function.uncurry u z := by
      simpa only [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ] using hAErect
    have h := Measure.ae_ae_of_ae_prod hAEprod
    simpa only [Filter.EventuallyEq, Function.uncurry_apply_pair] using h
  let good : Set ℝ := {r | r ∈ Ioo a t ∧ (fun x => v (r, x)) =ᵐ[volume] u r}
  have htClosure : t ∈ closure good := by
    apply Metric.mem_closure_iff.mpr
    intro δ hδ
    let c : ℝ := max a (t - δ)
    have hc : c < t := by
      dsimp [c]
      apply max_lt_iff.mpr
      constructor
      · exact hat
      · linarith
    have hpos : 0 < volume (Ioo c t) := (Measure.measure_Ioo_pos volume).2 hc
    have hsubset : Ioo c t ⊆ Icc a t := by
      intro r hr
      exact ⟨le_trans (le_max_left a (t - δ)) (le_of_lt hr.1), le_of_lt hr.2⟩
    have hmeasure : (volume.restrict (Icc a t)) (Ioo c t) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsubset]
      exact ne_of_gt hpos
    have hGoodOn : ∀ᵐ r ∂(volume.restrict (Icc a t)).restrict (Ioo c t),
        (fun x => v (r, x)) =ᵐ[volume] u r :=
      hGood.filter_mono
        (ae_mono (Measure.restrict_le_self :
          (volume.restrict (Icc a t)).restrict (Ioo c t) ≤ volume.restrict (Icc a t)))
    obtain ⟨r, hr, hrgood⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hmeasure hGoodOn
    refine ⟨r, ?_, ?_⟩
    · exact ⟨⟨lt_of_le_of_lt (le_max_left a (t - δ)) hr.1, hr.2⟩, hrgood⟩
    · have hlow : t - δ < r := lt_of_le_of_lt (le_max_right a (t - δ)) hr.1
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hr.2)]
      linarith
  obtain ⟨s, hs, hstendsto⟩ := (mem_closure_iff_seq_limit).mp htClosure
  refine ⟨s, ?_, hstendsto⟩
  intro n
  simpa [good] using hs n

end GKEK.Internal.Cauchy
