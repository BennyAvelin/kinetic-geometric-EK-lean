/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecInterfacePoissonContinuity

/-! # Fixed-temperature continuity of the local Poisson solution -/

@[expose] public noncomputable section

open MeasureTheory Set Topology

namespace GKEK.Internal.Wells

/-- **The continuity notes step in the proof of Theorem (thm:poisson-flatness)**, interface, and the
local Poisson class. The fixed-temperature local solution has one continuous representative on its
whole open domain; that representative is bounded on every compact subset. -/
theorem poisson_flatness_continuity_notes {d : ℕ} (hd : 0 < d)
    (U : GKEK.Pos d → ℝ) (hU_lip : LocallyLipschitz U)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (GKEK.Phase d)) (T : GKEK.Phase d → ℝ)
    (hT : GKEK.IsLocalPoissonSolution D U γ ε T) :
    ∃ T' : GKEK.Phase d → ℝ,
      ContinuousOn T' D ∧
      (∀ᵐ x ∂(volume.restrict D), T' x = T x) ∧
      ∀ K, IsCompact K → K ⊆ D → Bornology.IsBounded (T' '' K) := by
  have hDopen : IsOpen D := hT.2.1
  obtain ⟨T', hT'cont, hT'ae⟩ :=
    GKEK.Internal.Regularity.poissonContinuityInterface
      hd γ ε hγ hε U hU_lip D ∅ hDopen isCompact_empty (Set.empty_subset D)
      T hT.1 hT.2
  refine ⟨T', hT'cont, hT'ae, ?_⟩
  intro K hK hKD
  have hT'contK : ContinuousOn T' K := hT'cont.mono hKD
  exact (hK.image_of_continuousOn hT'contK).isBounded

end GKEK.Internal.Wells

end
