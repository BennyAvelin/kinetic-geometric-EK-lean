/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.ThmPoissonFlatnessContinuityNotes

/-! # Fixed-temperature continuity of the local Poisson solution -/

@[expose] public noncomputable section

open MeasureTheory Set Topology

namespace GKEK.Internal.Wells

/-- **The continuity step in the proof of Theorem (thm:poisson-flatness)**. Every local weak
solution of the fixed-temperature Poisson equation has a continuous representative on its domain,
bounded on each compact subset. -/
theorem poisson_flatness_continuity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (T : GKEK.Phase d → ℝ)
    (hT : GKEK.IsLocalPoissonSolution D U γ ε T) :
    ∃ T' : GKEK.Phase d → ℝ,
      ContinuousOn T' D ∧
      (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
      ∀ K, IsCompact K → K ⊆ D → Bornology.IsBounded (T' '' K) := by
  by_cases hd : 0 < d
  · exact poisson_flatness_continuity_notes hd U hU_lip γ ε hγ hε D T hT
  · have hd0 : d = 0 := Nat.eq_zero_of_not_pos hd
    subst d
    have hpos : Subsingleton (GKEK.Pos 0) := inferInstance
    have hsub : Subsingleton (GKEK.Phase 0) := by
      refine ⟨fun x y => ?_⟩
      apply WithLp.ofLp_injective
      exact Prod.ext (hpos.elim _ _) (hpos.elim _ _)
    have hcont : ContinuousOn T D := by
      apply continuousOn_of_forall_continuousAt
      intro x _
      have hopen : IsOpen ({x} : Set (GKEK.Phase 0)) := by
        rw [show ({x} : Set (GKEK.Phase 0)) = Set.univ by
          ext y
          simp [hsub.elim y x]]
        exact isOpen_univ
      rw [ContinuousAt, (isOpen_singleton_iff_nhds_eq_pure x).mp hopen]
      exact tendsto_pure_nhds _ _
    refine ⟨T, hcont, Filter.Eventually.of_forall (fun _ => rfl), ?_⟩
    intro K hK hKD
    exact (hK.image_of_continuousOn (hcont.mono hKD)).isBounded

end GKEK.Internal.Wells

end
