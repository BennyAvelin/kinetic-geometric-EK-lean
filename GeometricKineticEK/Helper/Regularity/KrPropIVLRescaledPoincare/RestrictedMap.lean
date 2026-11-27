/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrSecSettingPullback

/-! # Restricted pullback measure formula for the IVL rescaling -/

@[expose] public section

open MeasureTheory

namespace GKEK.Internal.Regularity

/-- The rescaled poincare step in the proof of the kinetic intermediate value lemma. This is the
restricted-measure form of the pullback Jacobian used in the rescaled Poincaré proof. -/
theorem ivlPullbackMapRestrict {d : ℕ} (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × GKEK.Phase d) (E : Set (ℝ × GKEK.Phase d)) (hE : MeasurableSet E) :
    let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
      GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
    Measure.map Φ (volume.restrict (Φ ⁻¹' E)) =
      ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) • volume.restrict E := by
  dsimp only
  let Φ : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun z =>
    GKEK.kolmogorovMul z₀ (GKEK.kineticDilation r hr z)
  have hΦ : Measurable Φ := by
    fun_prop [GKEK.kolmogorovMul, GKEK.kineticDilation,
      GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p]
  apply Measure.ext
  intro F hF
  have hsets : Φ ⁻¹' F ∩ Φ ⁻¹' E = Φ ⁻¹' (E ∩ F) := by
    ext z
    simp [and_comm]
  calc
    Measure.map Φ (volume.restrict (Φ ⁻¹' E)) F =
        volume (Φ ⁻¹' F ∩ Φ ⁻¹' E) := by
          rw [Measure.map_apply hΦ hF, Measure.restrict_apply (hΦ hF)]
    _ = ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) * volume (E ∩ F) := by
      rw [hsets]
      exact GKEK.Internal.Regularity.pullbackPreimageVolume r hr z₀ (E ∩ F)
        (hE.inter hF)
    _ = (ENNReal.ofReal (r⁻¹ ^ (4 * d + 2)) • volume.restrict E) F := by
      rw [smul_apply, Measure.restrict_apply hF, smul_eq_mul]
      rw [Set.inter_comm E F]

end GKEK.Internal.Regularity
