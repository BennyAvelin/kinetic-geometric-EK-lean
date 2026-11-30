/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib

/-!
# Scalar profile used by the value-bound example.
-/

@[expose] public noncomputable section

namespace GKEK.Internal.Examples.Defect

/-- Section (sec:ek-examples): the scalar source profile `g(s) = s^2` in the value-bound example. -/
def valueBoundG (s : ℝ) : ℝ := s ^ 2

end GKEK.Internal.Examples.Defect

end
