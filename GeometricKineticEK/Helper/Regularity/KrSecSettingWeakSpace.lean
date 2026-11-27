/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingCylinders
public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# The local kinetic Sobolev space
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace GKEK.Internal.Regularity

/-- The local weak space and its top-time convention: the open-domain and backward-cylinder meanings
of the kinetic Sobolev space. -/
theorem weakSpace {d : ℕ} (U : Set (ℝ × GKEK.Phase d))
    (f : ℝ × GKEK.Phase d → ℝ) (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) :
    (f ∈ GKEK.HSpace U ↔ GKEK.MomentumSobolevSpacetimeOn U f) ∧
      (GKEK.IsKineticCylinderH r hr z₀ f ↔
        ∃ G : ℝ × GKEK.Phase d → GKEK.Pos d,
          MemLp f (2 : ℝ≥0∞)
              (volume.restrict (GKEK.kineticCylinder r hr z₀)) ∧
            MemLp G (2 : ℝ≥0∞)
              (volume.restrict (GKEK.kineticCylinder r hr z₀)) ∧
            GKEK.HasWeakMomentumGradientSpacetimeOn
              (GKEK.kineticOpenCylinder r hr z₀) f G) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

end GKEK.Internal.Regularity

end
