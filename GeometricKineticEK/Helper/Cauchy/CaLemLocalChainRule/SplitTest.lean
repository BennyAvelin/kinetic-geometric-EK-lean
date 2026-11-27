/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Finite product localization of compactly supported tests
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace GKEK.Internal.Cauchy

/-- A smooth compactly supported time--phase test supported in an open set is a finite sum of smooth
tests supported in product neighborhoods contained in that open set (a step in the proof of Lemma
(ca:lem:local-chain-rule)). -/
theorem local_chain_split_test {d : ℕ} (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (ψ : ℝ × Phase d → ℝ) (hψ : IsSmoothCompactTimePhaseTest ψ)
    (hψD : tsupport ψ ⊆ D) :
    ∃ (N : ℕ) (I : Fin N → Set ℝ) (V : Fin N → Set (Phase d))
      (ψi : Fin N → ℝ × Phase d → ℝ),
      (∀ i, IsOpen (I i) ∧ IsOpen (V i) ∧ I i ×ˢ V i ⊆ D ∧
        IsSmoothCompactTimePhaseTest (ψi i) ∧ tsupport (ψi i) ⊆ I i ×ˢ V i) ∧
      ψ = fun z => ∑ i, ψi i z := by
  classical
  let K : Set (ℝ × Phase d) := tsupport ψ
  have hK : IsCompact K := by
    dsimp [K]
    exact hψ.2.isCompact
  have hboxes : ∀ z : {z : ℝ × Phase d // z ∈ K},
      ∃ (T : Set ℝ) (W : Set (Phase d)), IsOpen T ∧ IsOpen W ∧
        z.1 ∈ T ×ˢ W ∧ T ×ˢ W ⊆ D := by
    intro z
    obtain ⟨T, W, hT, hW, hzt, hzw, hTW⟩ :=
      (isOpen_prod_iff.mp hD) z.1.1 z.1.2 (hψD z.2)
    exact ⟨T, W, hT, hW, ⟨hzt, hzw⟩, hTW⟩
  choose timeBox phaseBox hTimeBox hPhaseBox hBoxContains hBoxSubset using hboxes
  obtain ⟨ρ, hρsub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, ℝ × Phase d)) hK.isClosed
      (fun z : {z : ℝ × Phase d // z ∈ K} => timeBox z ×ˢ phaseBox z)
      (fun z => (hTimeBox z).prod (hPhaseBox z))
      (by
        intro z hz
        exact mem_iUnion.mpr ⟨⟨z, hz⟩, hBoxContains ⟨z, hz⟩⟩)
  have hindices :
      {j : {z : ℝ × Phase d // z ∈ K} |
        (Function.support (ρ j) ∩ K).Nonempty}.Finite := by
    exact ρ.locallyFinite.finite_nonempty_inter_compact hK
  let F : Finset {z : ℝ × Phase d // z ∈ K} := hindices.toFinset
  let N : ℕ := F.card
  let e : Fin N ≃ {j : {z : ℝ × Phase d // z ∈ K} // j ∈ F} := by
    dsimp [N]
    exact F.equivFin.symm
  let center : Fin N → {z : ℝ × Phase d // z ∈ K} := fun i => (e i).val
  let I : Fin N → Set ℝ := fun i => timeBox (center i)
  let V : Fin N → Set (Phase d) := fun i => phaseBox (center i)
  let ψi : Fin N → ℝ × Phase d → ℝ := fun i z => ψ z * ρ (center i) z
  have hfiniteCover (z : ℝ × Phase d) (hz : z ∈ K) :
      ρ.finsupport z ⊆ F := by
    intro j hj
    apply (hindices.mem_toFinset).2
    refine ⟨z, ?_⟩
    constructor
    · have hj' : j ∈ Function.support
          (fun k : {z : ℝ × Phase d // z ∈ K} => ρ k z) :=
        (ρ.mem_finsupport z).mp hj
      have hjne : ρ j z ≠ 0 := (Function.mem_support).1 hj'
      exact Function.mem_support.mpr hjne
    · exact hz
  have hsumRho (z : ℝ × Phase d) (hz : z ∈ K) :
      (∑ i : Fin N, ρ (center i) z) = 1 := by
    calc
      (∑ i : Fin N, ρ (center i) z) =
          ∑ j : {j : {z : ℝ × Phase d // z ∈ K} // j ∈ F}, ρ j z := by
            exact Equiv.sum_comp e
              (fun j : {j : {z : ℝ × Phase d // z ∈ K} // j ∈ F} => ρ j z)
      _ = ∑ j ∈ F, ρ j z := by
            exact Finset.sum_coe_sort F (fun j => ρ j z)
      _ = 1 := ρ.sum_finsupport' (x₀ := z) hz (hfiniteCover z hz)
  refine ⟨N, I, V, ψi, ?_, ?_⟩
  · intro i
    refine ⟨hTimeBox (center i), hPhaseBox (center i), hBoxSubset (center i), ?_, ?_⟩
    · change IsSmoothCompactTimePhaseTest (fun z => ψ z * ρ (center i) z)
      change ContDiff ℝ ∞ (fun z => ψ z * ρ (center i) z) ∧
        HasCompactSupport (fun z => ψ z * ρ (center i) z)
      constructor
      · apply hψ.1.mul
        exact contMDiff_iff_contDiff.mp (ρ (center i)).contMDiff
      · exact hψ.2.mul_right
    · change tsupport (fun z => ψ z * ρ (center i) z) ⊆
        timeBox (center i) ×ˢ phaseBox (center i)
      exact (tsupport_mul_subset_right).trans (hρsub (center i))
  · funext z
    by_cases hz : z ∈ K
    · calc
        ψ z = ψ z * 1 := (mul_one _).symm
        _ = ψ z * (∑ i : Fin N, ρ (center i) z) := by rw [hsumRho z hz]
        _ = ∑ i : Fin N, ψ z * ρ (center i) z := Finset.mul_sum _ _ _
    · have hψzero : ψ z = 0 := by
        by_contra hne
        exact hz (subset_tsupport (f := ψ) (by simpa using hne))
      simp [ψi, hψzero]

end GKEK.Internal.Cauchy

end
