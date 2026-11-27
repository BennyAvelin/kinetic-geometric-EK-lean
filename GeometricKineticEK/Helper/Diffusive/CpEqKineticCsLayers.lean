/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Saddle-side layers
-/

@[expose] public section

namespace GKEK.Internal.Diffusive

/-- Equation (cp:eq:kinetic-cs-layers). -/
theorem kineticCsLayers {d : ℕ} (z : GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ)
    (δ : ℝ) (_hδ : 0 < δ) :
    GKEK.Internal.Diffusive.kineticCsLayerMinus z P g G δ =
        (fun c => z + P c) '' {c : GKEK.Chart (2 * d - 1) |
          (WithLp.ofLp c).1 < 0 ∧ δ < g (WithLp.ofLp c).1 ∧
            g (WithLp.ofLp c).1 < 2 * δ ∧
              G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ} ∧
      GKEK.Internal.Diffusive.kineticCsLayerPlus z P g G δ =
        (fun c => z + P c) '' {c : GKEK.Chart (2 * d - 1) |
          0 < (WithLp.ofLp c).1 ∧ δ < g (WithLp.ofLp c).1 ∧
            g (WithLp.ofLp c).1 < 2 * δ ∧
              G (WithLp.ofLp c).2 < (1 / 32 : ℝ) * δ} := by
  constructor <;> rfl

end GKEK.Internal.Diffusive
