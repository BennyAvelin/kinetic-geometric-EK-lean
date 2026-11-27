/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-! # Compact exterior path domain for kinetic cube chains -/

@[expose] public section

open Set Topology Metric

namespace GKEK.Internal.Diffusive

/-- The exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access). -/
theorem kineticCsExteriorCompactPathDomain {d : ℕ}
    (K N T : Set (GKEK.Phase d)) (hK : IsCompact K)
    (hN : Disjoint (closure N) T)
    (routeMinus routePlus : ℝ → GKEK.Phase d)
    (hRouteMinus : ContinuousOn routeMinus (Set.Icc (0 : ℝ) 1))
    (hRoutePlus : ContinuousOn routePlus (Set.Icc (0 : ℝ) 1))
    (hClearMinus : ∃ η > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball (routeMinus t) η ∩ T = ∅)
    (hClearPlus : ∃ η > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      Metric.ball (routePlus t) η ∩ T = ∅) :
    let D := (K ∩ closure N) ∪
      (routeMinus '' Set.Icc (0 : ℝ) 1 ∪ routePlus '' Set.Icc (0 : ℝ) 1)
    IsCompact D ∧ Disjoint D T := by
  let D : Set (GKEK.Phase d) := (K ∩ closure N) ∪
    (routeMinus '' Set.Icc (0 : ℝ) 1 ∪ routePlus '' Set.Icc (0 : ℝ) 1)
  change IsCompact D ∧ Disjoint D T
  constructor
  · dsimp [D]
    exact (hK.inter_right isClosed_closure).union
      ((isCompact_Icc.image_of_continuousOn hRouteMinus).union
        (isCompact_Icc.image_of_continuousOn hRoutePlus))
  · rw [Set.disjoint_left]
    intro x hx hxT
    change x ∈ (K ∩ closure N) ∪
      (routeMinus '' Set.Icc (0 : ℝ) 1 ∪ routePlus '' Set.Icc (0 : ℝ) 1) at hx
    rcases hx with hx | hx
    · exact (Set.disjoint_left.mp hN) hx.2 hxT
    · rcases hx with hx | hx
      · rcases (Set.mem_image routeMinus _ _).mp hx with ⟨t, ht, rfl⟩
        obtain ⟨η, hη, hClear⟩ := hClearMinus
        have hmem : routeMinus t ∈ Metric.ball (routeMinus t) η ∩ T :=
          ⟨Metric.mem_ball_self hη, hxT⟩
        rw [hClear t ht] at hmem
        exact hmem
      · rcases (Set.mem_image routePlus _ _).mp hx with ⟨t, ht, rfl⟩
        obtain ⟨η, hη, hClear⟩ := hClearPlus
        have hmem : routePlus t ∈ Metric.ball (routePlus t) η ∩ T :=
          ⟨Metric.mem_ball_self hη, hxT⟩
        rw [hClear t ht] at hmem
        exact hmem

end GKEK.Internal.Diffusive
