/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkGeometricProfiles

/-! # Raw positivity and finiteness in the quadratic drift rewrite -/

@[expose] public section

namespace GKEK.Internal.Examples.WellMass

open Filter Set Topology

/-- The drift data step in the proof of Corollary (cor:ek-quadratic), sourced from the proof of
Corollary (cor:ek-quadratic): the diffusive profile theorem gives eventual positivity and finiteness
of the raw distance and cut. -/
theorem corEkQuadraticDriftData {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d) (hU : GKEK.Standing U qa qb)
    (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam) (γ : ℝ) (hγ : 0 < γ)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (Hs a rs : ℝ)
    (IY : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hS : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs IY)
    (A B : Set (GKEK.Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B)
    (hBchart : Disjoint B
      (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))))
    (hBenergy : ∀ x ∈ B, GKEK.ham U x ≤ Hs - rs)
    (hAchart : Disjoint A
      (closure ((fun c => z + P c) '' (WithLp.toLp 2 '' (IY.1 ×ˢ IY.2)))))
    (hAenergy : ∀ x ∈ A, GKEK.ham U x ≤ Hs - rs) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε ∧
        GKEK.Raw.distP U
          (P.symm : GKEK.Phase d →L[ℝ] GKEK.Chart (2 * d - 1)) A B ε < ⊤ ∧
        0 < GKEK.cutP hd U P A B ε ∧ GKEK.cutP hd U P A B ε < ⊤ := by
  classical
  let N : Set (GKEK.Phase d) :=
    (fun c => z + P c) '' GKEK.Internal.Assembly.chartPairSet (IY.1 ×ˢ IY.2)
  have hN : N = (fun c => z + P c) ''
      GKEK.Internal.Assembly.chartPairSet (IY.1 ×ˢ IY.2) := rfl
  have hPlacement :
      Disjoint (A ∪ B) (closure N) ∧
        ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs := by
    refine ⟨?_, ?_⟩
    · rw [Set.disjoint_union_left]
      constructor
      · simpa only [N, GKEK.Internal.Assembly.chartPairSet] using hAchart
      · simpa only [N, GKEK.Internal.Assembly.chartPairSet] using hBchart
    · intro x hx
      rcases hx with hx | hx
      · exact hAenergy x hx
      · exact hBenergy x hx
  have hProfiles := GKEK.Internal.Assembly.ekGeometricProfilesFromSaddle
    hd U qa qb hU γ hγ lam hlevel A B hA hB z n E P Hs a rs IY hS N hN hPlacement
  rcases hProfiles with ⟨_, _, _, _, _, _, _, _, hProfiles⟩
  rcases hProfiles with ⟨_, _, _, _, _, _, _, _, hProfiles⟩
  rcases hProfiles with ⟨_, _, _, _, hProfiles⟩
  rcases hProfiles with ⟨_, _, hProfiles⟩
  rcases hProfiles with ⟨hEventual, _, _⟩
  filter_upwards [hEventual] with ε hε
  rcases hε with ⟨hdistReal, hdistFinite, hcutReal, hcutFinite⟩
  exact ⟨(ENNReal.toReal_pos_iff.mp hdistReal).1, hdistFinite,
    (ENNReal.toReal_pos_iff.mp hcutReal).1, hcutFinite⟩

end GKEK.Internal.Examples.WellMass

end
