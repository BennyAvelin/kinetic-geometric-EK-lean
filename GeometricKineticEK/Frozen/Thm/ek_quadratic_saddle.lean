/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Standing
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Frozen.Defs.hitTime
public import GeometricKineticEK.Frozen.Defs.IsTerminal
public import GeometricKineticEK.Frozen.Defs.IsLevel
public import GeometricKineticEK.Frozen.Defs.capDiff
public import GeometricKineticEK.Frozen.Defs.QuadMin
public import GeometricKineticEK.Frozen.Defs.DiffChart
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.DiffGlobal
public import GeometricKineticEK.Frozen.Defs.DiffDefect
public import GeometricKineticEK.Frozen.Defs.DiffPlacement
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.hamHessForm
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Frozen.Defs.QuadSaddleExpansion
public import GeometricKineticEK.Frozen.Thm.Provider.ek_quadratic_saddle

/-!
# FROZEN: `GKEK.ek_quadratic_saddle` (SEALED)

Author-approved on 2026-11-27. Source: `manuscript/manuscript.tex`, prop:ek-quadratic (line 2690).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open GKEK.Raw
open scoped Matrix

set_option linter.style.longLine false

namespace GKEK

variable {d : ℕ}

/-- **prop:ek-quadratic, remaining claims.** With `z = (q_*,0)`, the chart of eq:ek-chart for
`𝐧 = qsNormal`, `a = qsDiff`, and the profiles `g(s) = μ s²/(2a)`, `G(y) = ½ yᵀB_*y`
(eq:ek-quadratic-profiles), there is a bridge threshold `rs₀ > 0` such that for every bridge
`0 < r_* ≤ rs₀`:
1. ass:ek-profiles holds with `ω(t) = C t^{3/2}`, the remainder is `C³` with vanishing 2-jet at
   `0`, and eq:ek-quadratic-remainder holds; ass:ek-defect holds with `δ_ε = ε^{3/4}`;
2. under the standing assumptions and ass:ek-global for this chart and bridge, and terminals as in
   eq:terminals placed as required in the diffusive case, eq:ek-quadratic-capacity holds
   (for `𝓖^D_ε`);
3. with in addition eq:ek-quadratic-minimum, eq:ek-quadratic-time holds, also uniformly on `V₀`. -/
theorem ek_quadratic_saddle (hd0 : 0 < d) (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ) (qs : Pos d) (Hs : ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : Pos d) (hA : MorseIndexOne A lam1 e)
    (hexp : QuadSaddleExpansion U qs Hs A)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d)
    (hchart : DiffChart γ (qsNormal γ lam1 e) E P (qsDiff γ lam1)) :
    let μ := qsRate γ lam1
    let a := qsDiff γ lam1
    let z : Phase d := Phase.mk qs 0
    let n : Phase d := qsNormal γ lam1 e
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun y => (1 / 2) * hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ rs₀ > 0,
      (∃ r₀ C : ℝ, 0 < r₀ ∧ 4 * rs₀ < r₀ ∧ 0 ≤ C ∧
        ContDiffOn ℝ 3 (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2)
          {c | g (WithLp.ofLp c).1 < r₀ ∧ G (WithLp.ofLp c).2 < r₀} ∧
        R 0 0 = 0 ∧
        fderiv ℝ (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2) 0 = 0 ∧
        fderiv ℝ (fderiv ℝ (fun c : Chart (2 * d - 1) => R (WithLp.ofLp c).1 (WithLp.ofLp c).2)) 0
          = 0 ∧
        (∀ s y, g s < r₀ → G y < r₀ →
          |R s y| ≤ C * (g s + G y) ^ (3 / 2 : ℝ) ∧
          |deriv (fun s' => R s' y) s| ≤ C * (s ^ 2 + G y)) ∧
        ∀ rs ∈ Ioc 0 rs₀,
          DiffProfiles U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
              (fun t => C * t ^ (3 / 2 : ℝ)) ∧
          DiffDefect U z P Hs ({s | g s < 4 * rs}, {y | G y < rs}) g G
              (fun ε => ε ^ (3 / 4 : ℝ))) ∧
      (∀ rs ∈ Ioc 0 rs₀, ∀ qa qb : Pos d, Standing U qa qb →
        DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
        ∀ lam, IsLevel U qa qb lam → ∀ A' B' : Set (Phase d),
          IsTerminal U lam qa A' → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          (fun ε => (capDiff hd U P Hs a A' B' ε).toReal) ~[𝓝[>] (0 : ℝ)]
            fun ε => μ / (2 * Real.pi) * (2 * Real.pi * ε) ^ (d : ℝ) / Real.sqrt |A.det| *
              Real.exp (-Hs / ε)) ∧
      (∀ qa qb : Pos d, Standing U qa qb →
        ∀ Qa : Matrix (Fin d) (Fin d) ℝ, QuadMin U qa Qa →
        ∀ B' : Set (Phase d), ∃ V₀ ∈ 𝓝 (Phase.mk qa 0), ∀ rs ∈ Ioc 0 rs₀,
          DiffGlobal U qa qb z n P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) g →
          ∀ lam, IsLevel U qa qb lam → IsTerminal U lam qb B' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) B' →
          ∀ A' ⊆ V₀, IsTerminal U lam qa A' →
          DiffPlacement U z P Hs rs ({s | g s < 4 * rs}, {y | G y < rs}) A' →
          ∀ w : ℝ → ℝ → ℝ → Phase d → ℝ,
            (∀ ε > 0, ∀ k > 0, IsPenalizedSolution U γ ε B' k (w ε k)) →
            ((fun ε => (Raw.hitTime (w ε) (Phase.mk qa 0)).toReal) ~[𝓝[>] (0 : ℝ)]
              fun ε => 2 * Real.pi / μ * Real.sqrt (|A.det| / Qa.det) *
                Real.exp ((Hs - U qa) / ε)) ∧
            ∀ η > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ V₀, Raw.hitTime (w ε) x < ∞ ∧
              |(Raw.hitTime (w ε) x).toReal / (2 * Real.pi / μ * Real.sqrt (|A.det| / Qa.det) *
                Real.exp ((Hs - U qa) / ε)) - 1| ≤ η) := by
  exact GKEK.Internal.ek_quadratic_saddle hd0 hd U γ hγ qs Hs A lam1 e hA hexp E P hchart

end GKEK

end
