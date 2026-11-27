/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos

/-!
# Compact bounds for the force in local kinetic estimates
-/

@[expose] public noncomputable section

open Set Topology
open scoped NNReal

namespace GKEK.Internal.Cauchy

/-- The operator substitution step in the proof of Lemma (ca:lem:kinetic-local-estimates); the
locally Lipschitz force is bounded on compact subsets of its domain. -/
theorem exists_norm_gradient_le_on_compact {d : ℕ}
    (U : Pos d → ℝ) (E K : Set (Pos d)) (hE : IsOpen E)
    (hK : IsCompact K) (hKE : K ⊆ E)
    (hLip : LocallyLipschitzOn E U) :
    ∃ C : ℝ≥0, ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  obtain ⟨L, hL, hKL, hLE⟩ := exists_compact_between hK hE hKE
  have hLipL : LocallyLipschitzOn L U := by
    intro q hq
    rcases hLip (hLE hq) with ⟨C, t, ht, hCt⟩
    have htE : t ∈ 𝓝 q := by
      rw [hE.nhdsWithin_eq (hLE hq)] at ht
      exact ht
    exact ⟨C, t, mem_nhdsWithin_of_mem_nhds htE, hCt⟩
  obtain ⟨C, hC⟩ := hLipL.exists_lipschitzOnWith_of_compact hL
  refine ⟨C, fun q hq => ?_⟩
  have hqInterior : q ∈ interior L := hKL hq
  have hqNhd : L ∈ 𝓝 q := mem_interior_iff_mem_nhds.mp hqInterior
  have hderiv : ‖fderiv ℝ U q‖ ≤ C :=
    norm_fderiv_le_of_lipschitzOn ℝ hqNhd hC
  calc
    ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ ≤ C := hderiv

end GKEK.Internal.Cauchy
