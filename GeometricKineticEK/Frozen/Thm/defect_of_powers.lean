/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.DiffDefect
public import GeometricKineticEK.Frozen.Thm.Provider.defect_of_powers

/-!
# FROZEN: `GKEK.defect_of_powers` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, lem:ek-defect-powers (line 2596).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **lem:ek-defect-powers.** Power bounds on the remainder give `ass:ek-defect` with
`δ_ε = ε^σ`. `R` is the frozen remainder `𝓗∘Φ − (H_* − g + G)`; "a.e. on `I × Y`" is with
respect to Lebesgue measure on `ℝ × ℝ^{2d-1}`; `0^0 = 1` is Mathlib's `Real.rpow` convention,
matching "powers with exponent zero are understood to be one, including at zero". -/
theorem defect_of_powers {d : ℕ} (U : Pos d → ℝ) (z : Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs rs r₀ : ℝ)
    (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ)
    (hprof : DiffProfiles U z P Hs rs I r₀ g G ω)
    (ℓ c h : ℝ) (hℓ : 1 ≤ ℓ) (hc : 0 < c) (hh : 0 < h) (hhI : Icc (-h) h ⊆ I.1)
    (hgpow : ∀ s, |s| ≤ h → c * |s| ^ ℓ ≤ g s)
    (C θ κ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (hκ : 1 < κ)
    (J : ℕ) (r ν : Fin J → ℝ) (hr : ∀ j, 0 ≤ r j) (hν : ∀ j, 0 ≤ ν j)
    (hR : let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
            fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
          ∀ᵐ c' ∂(volume.restrict (I.1 ×ˢ I.2)),
            -θ * G c'.2 - C * g c'.1 ^ κ ≤ R c'.1 c'.2 ∧
            |deriv (fun s => R s c'.2) c'.1| ≤ C * ∑ j, |c'.1| ^ r j * G c'.2 ^ ν j)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hσκ : 1 < σ * κ)
    (hσj : ∀ j, 1 < σ * (r j + 1) / ℓ + ν j) :
    DiffDefect U z P Hs I g G (fun ε => ε ^ σ) := by
  exact GKEK.Internal.defect_of_powers U z P Hs rs r₀ I g G ω hprof ℓ c h hℓ hc hh hhI hgpow C θ κ hθ0 hθ1 hκ J r ν hr hν hR σ hσ0 hσ1 hσκ hσj

end GKEK

end
