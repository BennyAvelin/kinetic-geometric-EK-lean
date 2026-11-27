/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
public import Mathlib.Topology.Separation.Hausdorff

/-! # Open partial diffeomorphism near a compact set -/

@[expose] public section

open Set
open scoped Manifold

namespace GKEK.Internal.Diffusive

/-- The access tube step in the proof of Lemma (cg:lem:component-access): extend an injective local
diffeomorphism on a compact set to a partial diffeomorphism on an open neighborhood. -/
theorem accessTubeOpenDiffeomorphism {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Set X) (hK : IsCompact K)
    (T : X → F) (_hT : Continuous T) (hInj : InjOn T K)
    (hLocal : ∀ p ∈ K,
      IsLocalDiffeomorphAt (𝓘(ℝ, X)) (𝓘(ℝ, F)) (⊤ : ℕ∞) T p) :
    ∃ Φ : PartialDiffeomorph (𝓘(ℝ, X)) (𝓘(ℝ, F)) X F (⊤ : ℕ∞),
      K ⊆ Φ.source ∧ (⇑Φ : X → F) = T := by
  obtain ⟨U, hUopen, hKU, hUinj, hUlocal⟩ :=
    hInj.exists_isOpen_superset_isLocalDiffeomorphOn hK hLocal
  let Φ := hUlocal.partialDiffeomorphOfInjOn hUopen hUinj
  refine ⟨Φ, ?_, ?_⟩
  · simpa [Φ] using hKU
  · simp [Φ]

end GKEK.Internal.Diffusive
