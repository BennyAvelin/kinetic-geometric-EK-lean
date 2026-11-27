/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Phase

/-! # A connected set containing a family of paths and their common route -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open Set Topology

private theorem kineticCsExteriorConnectedAttachedUnionPreconnected {d : ℕ} {ι : Type*}
    (R : Set (GKEK.Phase d)) (C : ι → Set (GKEK.Phase d))
    (hR : IsPreconnected R) (hC : ∀ i, IsPreconnected (C i))
    (hAttach : ∀ i, (R ∩ C i).Nonempty) :
    IsPreconnected (R ∪ ⋃ i, C i) := by
  let T : Option ι → Set (GKEK.Phase d) := fun o => o.elim R C
  have hT : ∀ o, IsPreconnected (T o) := by
    intro o
    cases o with
    | none => exact hR
    | some i => exact hC i
  have hrel : ∀ o p : Option ι,
      Relation.ReflTransGen (fun a b => (T a ∩ T b).Nonempty) o p := by
    intro o p
    cases o with
    | none =>
      cases p with
      | none => exact Relation.ReflTransGen.refl
      | some j => exact Relation.ReflTransGen.single (hAttach j)
    | some i =>
      cases p with
      | none =>
        apply Relation.ReflTransGen.single
        simpa [T, Set.inter_comm] using hAttach i
      | some j =>
        have hiR : (T (some i) ∩ T none).Nonempty := by
          simpa [T, Set.inter_comm] using hAttach i
        have hRj : (T none ∩ T (some j)).Nonempty := by
          simpa [T] using hAttach j
        exact (Relation.ReflTransGen.single hiR).trans
          (Relation.ReflTransGen.single hRj)
  have hbig : IsPreconnected (⋃ o : Option ι, T o) :=
    IsPreconnected.iUnion_of_reflTransGen hT hrel
  have hEq : (⋃ o : Option ι, T o) = R ∪ ⋃ i, C i := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨o, ho⟩
      cases o with
      | none => exact Or.inl ho
      | some i => exact Or.inr ⟨i, ho⟩
    · rintro (hx | ⟨i, hx⟩)
      · exact ⟨none, hx⟩
      · exact ⟨some i, hx⟩
  rw [← hEq]
  exact hbig

/-- The exterior cube chains step in the proof of Lemma (cp:lem:kinetic-cs-access): a common route
and continuously parametrized prefixes from every layer point lie in one preconnected low-height
subset of the exterior. -/
theorem kineticCsExteriorConnectedPathSet {d : ℕ} (height : GKEK.Phase d → ℝ)
    (level : ℝ) (D layer : Set (GKEK.Phase d)) (route : ℝ → GKEK.Phase d)
    (hRoute : ContinuousOn route (Set.Icc (0 : ℝ) 1))
    (hRouteValues : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      route t ∈ D ∧ height (route t) ≤ level)
    (hPrefixes : ∀ x ∈ layer, ∃ (τ : ℝ) (σ : ℝ → GKEK.Phase d),
      0 ≤ τ ∧ ContinuousOn σ (Set.Icc (0 : ℝ) τ) ∧ σ 0 = x ∧ σ τ = route 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) τ, σ t ∈ D ∧ height (σ t) ≤ level) :
    ∃ S : Set (GKEK.Phase d), IsPreconnected S ∧ route 1 ∈ S ∧ layer ⊆ S ∧
      S ⊆ D ∧ ∀ x ∈ S, height x ≤ level := by
  classical
  let L := {x : GKEK.Phase d // x ∈ layer}
  let τ : L → ℝ := fun x => Classical.choose (hPrefixes x.1 x.2)
  let σ : L → ℝ → GKEK.Phase d := fun x =>
    Classical.choose (Classical.choose_spec (hPrefixes x.1 x.2))
  have hData : ∀ x : L,
      0 ≤ τ x ∧ ContinuousOn (σ x) (Set.Icc (0 : ℝ) (τ x)) ∧
        (σ x) 0 = x.1 ∧ (σ x) (τ x) = route 0 ∧
        ∀ t ∈ Set.Icc (0 : ℝ) (τ x), (σ x) t ∈ D ∧ height ((σ x) t) ≤ level := by
    intro x
    exact Classical.choose_spec (Classical.choose_spec (hPrefixes x.1 x.2))
  let R : Set (GKEK.Phase d) := route '' Set.Icc (0 : ℝ) 1
  let C : L → Set (GKEK.Phase d) := fun x => σ x '' Set.Icc (0 : ℝ) (τ x)
  let S : Set (GKEK.Phase d) := R ∪ ⋃ x, C x
  have hR : IsPreconnected R := by
    exact isPreconnected_Icc.image route hRoute
  have hC : ∀ x, IsPreconnected (C x) := by
    intro x
    exact isPreconnected_Icc.image (σ x) (hData x).2.1
  have hAttach : ∀ x, (R ∩ C x).Nonempty := by
    intro x
    refine ⟨route 0, ?_, ?_⟩
    · exact ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
    · exact ⟨τ x, ⟨(hData x).1, le_rfl⟩, (hData x).2.2.2.1⟩
  have hSpre : IsPreconnected S := by
    dsimp [S, R, C]
    exact kineticCsExteriorConnectedAttachedUnionPreconnected R C hR hC hAttach
  have hRouteOne : route 1 ∈ S := by
    change route 1 ∈ R ∪ ⋃ x, C x
    apply Set.mem_union_left
    exact ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hLayer : layer ⊆ S := by
    intro y hy
    let x : L := ⟨y, hy⟩
    change y ∈ R ∪ ⋃ x, C x
    apply Set.mem_union_right
    apply Set.mem_iUnion.2
    refine ⟨x, ?_⟩
    exact ⟨0, ⟨le_rfl, (hData x).1⟩, (hData x).2.2.1⟩
  have hSValues : ∀ y ∈ S, y ∈ D ∧ height y ≤ level := by
    intro y hy
    change y ∈ R ∪ ⋃ x, C x at hy
    rcases hy with hyR | hyC
    · obtain ⟨t, ht, rfl⟩ := hyR
      exact hRouteValues t ht
    · obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hyC
      obtain ⟨t, ht, rfl⟩ := hx
      exact (hData x).2.2.2.2 t ht
  refine ⟨S, hSpre, hRouteOne, hLayer, ?_, ?_⟩
  · intro y hy
    exact (hSValues y hy).1
  · intro y hy
    exact (hSValues y hy).2

end GKEK.Internal.Diffusive
