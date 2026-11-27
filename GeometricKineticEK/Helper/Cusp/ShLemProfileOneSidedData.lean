/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Helper.Cusp.Defs

/-!
# One-sided cusp profile data

The one sided data step in the proof of Lemma (sh:lem:profile). This module reexports
`GKEK.Internal.Cusp.cuspProfileData`, whose shared definition is owned by `Cusp.Defs`. It pairs
`t ↦ g (σ * t)` with its integrated square-root action. -/

@[expose] public noncomputable section

namespace GKEK.Internal.Cusp

end GKEK.Internal.Cusp

end
