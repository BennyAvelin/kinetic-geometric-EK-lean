/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase
public import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# A local minimum in each open sublevel component
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Wells

/-- Each nonempty component of a strict sublevel has a minimum in the component, and its frontier
lies on the level set (the minimum in component step in the proof of Lemma (lem:sublevel-access)).
-/
theorem sublevel_component_minimum {d : ℕ} (H : GKEK.Phase d → ℝ)
    (hH_continuous : Continuous H)
    (hH_sublevels_compact : ∀ t : ℝ, IsCompact {x | H x ≤ t})
    (t : ℝ) (x₀ : GKEK.Phase d) (hx₀ : H x₀ < t) :
    let C := connectedComponentIn {x | H x < t} x₀
    frontier C ⊆ {x | H x = t} ∧
      ∃ x ∈ C, (∀ y ∈ closure C, H x ≤ H y) ∧ IsLocalMin H x := by
  dsimp only
  let S : Set (GKEK.Phase d) := {x | H x < t}
  let C : Set (GKEK.Phase d) := connectedComponentIn S x₀
  have hx₀S : x₀ ∈ S := hx₀
  have hCsubset : C ⊆ S := connectedComponentIn_subset S x₀
  have hSopen : IsOpen S := isOpen_lt hH_continuous continuous_const
  have hCopen : IsOpen C := by
    exact hSopen.connectedComponentIn
  have hx₀C : x₀ ∈ C := mem_connectedComponentIn hx₀S
  have hsublevel_closed : IsClosed {x | H x ≤ t} :=
    isClosed_le hH_continuous continuous_const
  have hclosureS : closure S ⊆ {x | H x ≤ t} := by
    apply closure_minimal ?_ hsublevel_closed
    intro x hx
    change H x < t at hx
    exact le_of_lt hx
  have hclosureC : closure C ⊆ {x | H x ≤ t} :=
    (closure_mono hCsubset).trans hclosureS
  have hfrontier : frontier C ⊆ {x | H x = t} := by
    intro y hy
    have hy_le : H y ≤ t := hclosureC (frontier_subset_closure hy)
    rcases lt_or_eq_of_le hy_le with hy_lt | hy_eq
    · have hyS : y ∈ S := hy_lt
      have hy_notC : y ∉ C := by
        intro hyC
        have hyint : y ∈ interior C := by
          simpa only [hCopen.interior_eq] using hyC
        exact hy.2 hyint
      obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hSopen y hyS
      obtain ⟨z, hzball, hzC⟩ :=
        (mem_closure_iff_nhds.mp (frontier_subset_closure hy)) _
          (Metric.ball_mem_nhds y hδ)
      have hCeq : C = connectedComponentIn S z := connectedComponentIn_eq hzC
      have hballConnected : IsConnected (Metric.ball y δ) :=
        (convex_ball y δ).isConnected ⟨y, Metric.mem_ball_self hδ⟩
      have hballC : Metric.ball y δ ⊆ C := by
        rw [hCeq]
        exact hballConnected.isPreconnected.subset_connectedComponentIn hzball hδball
      exact (hy_notC (hballC (Metric.mem_ball_self hδ))).elim
    · exact hy_eq
  have hclosureC_compact : IsCompact (closure C) :=
    (hH_sublevels_compact t).of_isClosed_subset isClosed_closure hclosureC
  have hclosureC_nonempty : (closure C).Nonempty :=
    ⟨x₀, subset_closure hx₀C⟩
  obtain ⟨x, hxclosure, hminimum⟩ :=
    hclosureC_compact.exists_isMinOn hclosureC_nonempty hH_continuous.continuousOn
  have hx_lt : H x < t := by
    exact lt_of_le_of_lt (hminimum (subset_closure hx₀C)) hx₀
  have hxS : x ∈ S := hx_lt
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.mp hSopen x hxS
  obtain ⟨z, hzball, hzC⟩ :=
    (mem_closure_iff_nhds.mp hxclosure) _ (Metric.ball_mem_nhds x hδ)
  have hCeq : C = connectedComponentIn S z := connectedComponentIn_eq hzC
  have hballConnected : IsConnected (Metric.ball x δ) :=
    (convex_ball x δ).isConnected ⟨x, Metric.mem_ball_self hδ⟩
  have hballC : Metric.ball x δ ⊆ C := by
    rw [hCeq]
    exact hballConnected.isPreconnected.subset_connectedComponentIn hzball hδball
  have hxC : x ∈ C := hballC (Metric.mem_ball_self hδ)
  have hminimumC : IsMinOn H C x := by
    rw [isMinOn_iff]
    intro y hy
    exact hminimum (subset_closure hy)
  refine ⟨hfrontier, x, hxC, ?_, ?_⟩
  · exact fun y hy => hminimum hy
  · exact hminimumC.isLocalMin (hCopen.mem_nhds hxC)

end GKEK.Internal.Wells

end
