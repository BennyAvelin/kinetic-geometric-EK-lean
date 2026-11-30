/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# Source encoding of the frozen cusp capacity
-/

@[expose] public section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK.Internal.Examples.Cusp

/-- The configuration-cut formulation of cusp capacity: the frozen configuration cuts and cusp
capacity expand to the source formulas. -/
theorem encCapCuspSourceEncoding {d : ℕ}
    (hd : Module.finrank ℝ (GKEK.Pos d) = (d - 1) + 1)
    (U : GKEK.Pos d → ℝ) (qa qb : GKEK.Pos d)
    (_hU : GKEK.Standing U qa qb) (lam : ℝ)
    (_hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (GKEK.Phase d))
    (_hA : GKEK.IsTerminal U lam qa A)
    (_hB : GKEK.IsTerminal U lam qb B) :
    GKEK.configCuts hd U A B =
        {Sg | ∃ O : Set (GKEK.Pos d), Sg = frontier O ∧
          GKEK.IsC1Domain O hd ∧ GKEK.projQ A ⊆ O ∧
          GKEK.projQ B ⊆ (closure O)ᶜ ∧
          ∀ᶠ ε in 𝓝[>] (0 : ℝ),
            ∫⁻ q in Sg, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] < ⊤} ∧
      ∀ ε > 0, GKEK.capCusp hd U A B ε =
        ENNReal.ofReal (ε * (2 * Real.pi * ε) ^ (((d : ℝ) - 1) / 2)) *
          ⨅ Sg ∈ GKEK.configCuts hd U A B,
            ∫⁻ q in Sg, ENNReal.ofReal (Real.exp (-U q / ε)) ∂μHE[d - 1] := by
  constructor
  · rfl
  · intro ε hε
    rfl

end GKEK.Internal.Examples.Cusp

end
