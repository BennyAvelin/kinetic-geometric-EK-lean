/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import GeometricKineticEK.Frozen.Thm.ek_separable
public import GeometricKineticEK.Helper.Examples.WellMass.CorEkQuadraticNumerator

/-! # Quadratic numerator in the separable base theorem -/

@[expose] public section

open Filter Topology Asymptotics
open scoped ENNReal NNReal

namespace GKEK.Internal.Examples.WellMass

/-- The separable apply step in the proof of Corollary (cor:ek-quadratic). The neighborhood comes
from the separable theorem, and the fixed-radius well-mass asymptotic is evaluated at a radius
shared with the quadratic numerator result. -/
theorem corEkQuadraticSeparableApply (d : ℕ) (hd0 : 0 < d)
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (hU : GKEK.Standing U qa qb) (Qa : Matrix (Fin d) (Fin d) ℝ)
    (hQa : GKEK.QuadMin U qa Qa) (B : Set (GKEK.Phase d)) :
    ∃ V₀ ∈ 𝓝 (GKEK.Phase.mk qa 0), ∀ lam : ℝ,
      GKEK.IsLevel U qa qb lam → GKEK.IsTerminal U lam qb B → ∀ γ > 0,
      GKEK.CuspSaddleSep hd U qa qb → ∀ A ⊆ V₀, GKEK.IsTerminal U lam qa A →
      ∀ w : ℝ → ℝ → ℝ → GKEK.Phase d → ℝ,
        (∀ ε > 0, ∀ k > 0, GKEK.IsPenalizedSolution U γ ε B k (w ε k)) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0) < ∞) ∧
        (∀ᶠ ε in 𝓝[>] (0 : ℝ),
          0 < GKEK.capCusp hd U A B ε ∧ GKEK.capCusp hd U A B ε < ∞) ∧
        (fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          (fun ε => GKEK.quadNumer U qa Qa ε /
            (GKEK.capCusp hd U A B ε).toReal) := by
  obtain ⟨V₀, hV₀, hbase⟩ := GKEK.ek_separable d hd0 hd U qa qb hU B
  refine ⟨V₀, hV₀, ?_⟩
  intro lam hlevel hB γ hγ hSaddle A hAV hA w hw
  obtain ⟨hfinite, hcapacity, hbaseRadius⟩ :=
    hbase lam hlevel hB γ hγ hSaddle A hAV hA w hw
  have hnumerator := corEkQuadraticNumerator U hU.lip qa Qa hQa
  have hfixedRadius : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      0 < r ∧
        ((fun ε => (GKEK.Raw.hitTime (w ε) (GKEK.Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
          (fun ε => GKEK.wellMass U qa r ε /
            (GKEK.capCusp hd U A B ε).toReal)) ∧
        ((fun ε => GKEK.wellMass U qa r ε) ~[𝓝[>] (0 : ℝ)]
          (fun ε => GKEK.quadNumer U qa Qa ε)) := by
    filter_upwards [self_mem_nhdsWithin, hbaseRadius, hnumerator] with r hr hbr hnum
    exact ⟨hr, hbr, hnum⟩
  obtain ⟨r, hr⟩ := hfixedRadius.exists
  rcases hr with ⟨_, hbaseAtRadius, hnumAtRadius⟩
  refine ⟨hfinite, hcapacity, ?_⟩
  exact hbaseAtRadius.trans (hnumAtRadius.div (IsEquivalent.refl))

end GKEK.Internal.Examples.WellMass

end
