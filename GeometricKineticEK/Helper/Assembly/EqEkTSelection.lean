/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.EqEkTSelectionOrderedLimits

/-! # Ordered selection formula for the mean hitting time -/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GKEK.Internal.Assembly

/-- Equation (eq:ek-t-selection): the frozen mean hitting time is the extended ordered limit of the
time integral. -/
theorem ekSelectedTime {d : ℕ} (w : ℝ → ℝ → GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) :
    GKEK.Raw.hitTime w x =
      ⨆ t : ℝ≥0, ⨅ k : {k : ℝ // 0 < k},
        ENNReal.ofReal (∫ s in (0 : ℝ)..(t : ℝ), w k.1 s x) := by
  rfl

end GKEK.Internal.Assembly

end
