/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffusiveSaddle
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Helper.Assembly.Defs
public import GeometricKineticEK.Helper.Assembly.EncTerminalDisjointness
public import GeometricKineticEK.Helper.Diffusive.ThmEkGeometricCapacity
public import GeometricKineticEK.Helper.Wells.Defs

/-!
# Diffusive capacity substitution (proof of Theorem (thm:ek-diffusive))

 (proof of Theorem (thm:ek-diffusive), Section (sec:ek-proof)).

The terminals `A`, `B` of the common level are disjoint (the disjointness of terminals admissible at
a common level), so the capacity theorem at diffusive saddles (Theorem (thm:ek-geometric-capacity))
applies. It provides the selected adjoint boundary sources `ηA, ηB`, the ratio limit
`sourceCapacityMass A (ηA ε) / capDiff hd U P Hs a A B ε → 1` in `ℝ≥0∞`, and eventual positivity and
finiteness of both quantities. Taking real parts gives the real ratio limit. -/

@[expose] public section

open MeasureTheory Set Filter Topology

open scoped ENNReal

namespace GKEK.Internal.Assembly

/-- If `m / c → 1` in `ℝ≥0∞`, then `m.toReal / c.toReal → 1`. -/
private theorem toReal_ratio_tendsto {l : Filter ℝ} (m c : ℝ → ℝ≥0∞)
    (h : Tendsto (fun ε => m ε / c ε) l (𝓝 1)) :
    Tendsto (fun ε => (m ε).toReal / (c ε).toReal) l (𝓝 1) := by
  have := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h
  simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one] using this

/-- The capacity substitution step in the proof of Theorem (thm:ek-diffusive): for the diffusive
saddle and the common-level terminals `A`, `B` placed away from the bridge, one family of selected
adjoint boundary sources `ηA, ηB` satisfies
`sourceCapacityMass A (ηA ε) ∼ capDiff hd U P Hs a A B ε` as `ε ↓ 0`, and both are eventually
positive and finite. -/
theorem diffusiveCapacitySubstitution {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1) (U : GKEK.Pos d → ℝ)
    (qa qb : GKEK.Pos d) (γ : ℝ) (hγ : 0 < γ) (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d) (Hs a rs : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (hU : GKEK.Standing U qa qb) (lam : ℝ) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B)
    (hSaddle : GKEK.DiffusiveSaddle hd U γ qa qb z n E P Hs a rs I)
    (N : Set (GKEK.Phase d))
    (hN : N = (fun c => z + P c) '' GKEK.Internal.Assembly.chartPairSet (I.1 ×ˢ I.2))
    (hPlacement : Disjoint (A ∪ B) (closure N) ∧ ∀ x ∈ A ∪ B, GKEK.ham U x ≤ Hs - rs) :
    ∃ ηA ηB : ℝ → Measure (GKEK.Phase d),
      (∀ ε, 0 < ε → GKEK.Internal.Assembly.IsAdjointBoundarySource U γ ε A B
        (GKEK.Internal.Wells.selectedAdjointPotential U γ ε A B) (ηA ε) (ηB ε)) ∧
      Filter.Tendsto (fun ε => (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal /
        (GKEK.capDiff hd U P Hs a A B ε).toReal) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) ∧
      ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        0 < (GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε)).toReal ∧
        0 < (GKEK.capDiff hd U P Hs a A B ε).toReal ∧
        GKEK.Internal.Assembly.sourceCapacityMass A (ηA ε) < ⊤ ∧
        GKEK.capDiff hd U P Hs a A B ε < ⊤ := by
  subst hN
  have hdisj : Disjoint A B :=
    ((terminalDisjointness U qa qb hU lam hlevel B hB).2.2.2 A hA).2.1
  obtain ⟨ηA, ηB, hsrc, hev, -, -, -, hratio⟩ :=
    GKEK.Internal.Diffusive.ekGeometricCapacity hd U γ hγ qa qb z n E P Hs a rs I hU lam hlevel
      A B hA hB hdisj hPlacement hSaddle
  refine ⟨ηA, ηB, hsrc, toReal_ratio_tendsto _ _ hratio, ?_⟩
  obtain ⟨ε₀, hε₀, hall⟩ := hev
  have hmem : Ioo (0 : ℝ) ε₀ ∈ nhdsWithin (0 : ℝ) (Ioi 0) :=
    Ioo_mem_nhdsGT hε₀
  filter_upwards [hmem] with ε hε
  obtain ⟨-, -, -, -, -, -, hm0, hmt, -, hc0, hct⟩ := hall ε hε.1 hε.2
  exact ⟨ENNReal.toReal_pos hm0.ne' hmt.ne, ENNReal.toReal_pos hc0.ne' hct.ne, hmt, hct⟩

end GKEK.Internal.Assembly

end
