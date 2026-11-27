/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemKineticRegularityRegularityNoteRoute

/-! # Forward boundary regularity on the tilted ellipsoids

Lemma (ca:lem:kinetic-regularity). The terminals are given through `GKEK.IsTerminal`, which supplies
the tilt and radius parameters of each ellipsoid. The recentered route `kineticRegularityNoteRoute`
then gives the boundary values and the continuity of the pointwise hard-penalty limit at every
frontier point of `A` and `B`. The pointwise convergence on all of phase space is the hypothesis
`hpoint`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace GKEK.Internal.Capacity

/-- **Lemma (ca:lem:kinetic-regularity)**. For the tilted ellipsoid terminals `A`, `B` and the
finite-rate stationary potentials with their pointwise hard-penalty limit `h`, the limit equals `1`
on `∂A` and `0` on `∂B`, and tends to these values at every frontier point. -/
theorem kineticRegularity {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (qa qb : GKEK.Pos d) (lam : ℝ)
    (A B : {D : Set (GKEK.Phase d) // GKEK.Internal.Capacity.IsBoundedLipschitzDomainClosure D})
    (hA : GKEK.IsTerminal U lam qa A.1) (hB : GKEK.IsTerminal U lam qb B.1)
    (hAB : Disjoint A.1 B.1) (hk : {r : ℝ // 0 < r} → C(GKEK.Phase d, ℝ))
    (hstationary : ∀ k, GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hk k).1
      (fun x => k.1 * A.1.indicator (fun _ => (1 : ℝ)) x -
        k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => (1 : ℝ)) x * (hk k).1 x))
    (hrange : ∀ k x, 0 ≤ (hk k).1 x ∧ (hk k).1 x ≤ 1)
    (henergy : ∃ Cε, 0 ≤ Cε ∧ ∀ k, 0 < k.1 →
      k.1 * (∫ x in A.1, (1 - (hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) +
        k.1 * (∫ x in B.1, ((hk k).1 x) ^ 2 ∂GKEK.gibbs U ε) ≤ Cε)
    (h : GKEK.Phase d → ℝ) (hpoint : ∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x)))
    (hL2 : Tendsto (fun k => ∫ x, ((hk k).1 x - h x) ^ 2 ∂GKEK.gibbs U ε) atTop (𝓝 0)) :
    (∀ x, Tendsto (fun k => (hk k).1 x) atTop (𝓝 (h x))) ∧
      (∀ z ∈ frontier A.1, h z = 1 ∧ Tendsto h (𝓝 z) (𝓝 1)) ∧
      ∀ z ∈ frontier B.1, h z = 0 ∧ Tendsto h (𝓝 z) (𝓝 0) := by
  -- The `L²(gibbs)` convergence `h` is part of the source premises; the route does not need it.
  have _ := hL2
  obtain ⟨⟨θA, rA, hθA, hrA, hAeq⟩, -⟩ := hA
  obtain ⟨⟨θB, rB, hθB, hrB, hBeq⟩, -⟩ := hB
  exact ⟨hpoint, kineticRegularityNoteRoute hd U hUlip hU0 hUconf γ ε hγ hε qa qb θA θB rA rB
    hθA hθB hrA hrB A B hAeq hBeq hAB hk hstationary hrange henergy h hpoint⟩

end GKEK.Internal.Capacity

end
