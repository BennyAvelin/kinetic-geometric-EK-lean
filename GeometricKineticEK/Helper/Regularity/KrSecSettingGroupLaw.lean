/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-!
# Kolmogorov group law and kinetic operator convention
-/

@[expose] public section

namespace GKEK.Internal.Regularity

/-- The kinetic group law and the transport and Kolmogorov operators: the Kolmogorov product,
inverse, and kinetic operator convention. -/
theorem groupLaw {d : ℕ} (z₀ z : ℝ × GKEK.Phase d) :
    GKEK.kolmogorovMul z₀ z =
        (z₀.1 + z.1,
          GKEK.Phase.mk (z₀.2.q + z.2.q + z.1 • z₀.2.p) (z₀.2.p + z.2.p)) ∧
      GKEK.kolmogorovInv z =
        (-z.1, GKEK.Phase.mk (-z.2.q + z.1 • z.2.p) (-z.2.p)) ∧
      (∀ ψ : ℝ × GKEK.Phase d → ℝ, ContDiff ℝ 2 ψ → ∀ w,
        GKEK.kineticTransport ψ w =
            GKEK.dT ψ w + inner ℝ w.2.p (GKEK.gradQ ψ w) ∧
          GKEK.kineticTransport ψ w - GKEK.lapP ψ w =
            GKEK.dT ψ w + inner ℝ w.2.p (GKEK.gradQ ψ w) - GKEK.lapP ψ w) := by
  constructor
  · rfl
  constructor
  · rfl
  · intro ψ _ w
    constructor <;> rfl

end GKEK.Internal.Regularity

end
