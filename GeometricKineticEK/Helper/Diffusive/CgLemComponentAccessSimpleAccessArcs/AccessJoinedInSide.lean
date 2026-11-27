/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Topology.Connected.PathConnected

/-!
# Restricting a joined path to one side of a disjoint open cover
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

/-- The simple access arcs step in the proof of Lemma (cg:lem:component-access): a path in a set
covered by two disjoint open sets, starting in the first, stays in the first. -/
theorem accessJoinedIn_inter_of_disjoint_cover {F : Type*} [TopologicalSpace F]
    {Ω S T : Set F} {x y : F} (hS : IsOpen S) (hT : IsOpen T) (hST : Disjoint S T)
    (hcover : Ω ⊆ S ∪ T) (hx : x ∈ S) (hxy : JoinedIn Ω x y) :
    JoinedIn (Ω ∩ S) x y := by
  let p := hxy.somePath
  have hpΩ : Set.range p ⊆ Ω := by
    rintro z ⟨t, rfl⟩
    exact hxy.somePath_mem t
  have hpCover : Set.range p ⊆ S ∪ T := hpΩ.trans hcover
  have hpInter : (Set.range p ∩ S).Nonempty := by
    refine ⟨p 0, ⟨⟨0, by simp⟩, ?_⟩⟩
    simpa [p] using hx
  have hpS : Set.range p ⊆ S :=
    (isPreconnected_range p.continuous).subset_left_of_subset_union hS hT hST
      hpCover hpInter
  refine ⟨p, ?_⟩
  intro t
  exact ⟨hxy.somePath_mem t, hpS ⟨t, rfl⟩⟩

end GKEK.Internal.Diffusive
