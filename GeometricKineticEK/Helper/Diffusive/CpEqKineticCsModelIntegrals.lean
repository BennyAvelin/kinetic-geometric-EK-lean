/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Kinetic Cauchy–Schwarz model capacity
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

/-- Equation (cp:eq:kinetic-cs-model-integrals). -/
theorem modelIntegrals {γ ε a Hstar ZG Ig : ℝ} (_hγ : 0 < γ) (_hε : 0 < ε)
    (_ha : 0 < a) (_hZG : 0 < ZG) (_hIg : 0 < Ig) :
    GKEK.Internal.Diffusive.modelCapacity ε a Hstar ZG Ig =
      ε * a * Real.exp (-Hstar / ε) * ZG / Ig := by
  rfl

end GKEK.Internal.Diffusive
