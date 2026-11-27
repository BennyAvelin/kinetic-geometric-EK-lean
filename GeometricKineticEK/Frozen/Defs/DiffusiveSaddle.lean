/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Chart
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.Mgamma

/-!
# FROZEN: `GKEK.DiffusiveSaddle` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:ek-chart; ass:ek-profiles; eq:ek-neck; eq:ek-side-sets; ass:ek-global; ass:ek-defect (line 309).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- The data and hypotheses of the diffusive chart eq:ek-chart and Assumptions
`ass:ek-profiles`, `ass:ek-global`, `ass:ek-defect`, together with the choices of
`r_*` and the bridge eq:ek-neck. `P` is the chart matrix `(w, E)`, `a = γ|n_p|²`. -/
structure DiffusiveSaddle (hd : Module.finrank ℝ (Phase d) = (2 * d - 1) + 1)
    (U : Pos d → ℝ) (γ : ℝ) (qa qb : Pos d)
    (z : Phase d) (n : Phase d) (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (P : Chart (2 * d - 1) ≃L[ℝ] Phase d) (Hs a rs : ℝ) (I : Set ℝ × Set (EuclideanSpace ℝ (Fin (2 * d - 1))))
    : Prop where
  chart : ‖n‖ = 1 ∧ n.p ≠ 0 ∧ (∀ y, inner ℝ n (E y) = 0) ∧
    a = γ * ‖n.p‖ ^ 2 ∧
    ∀ s y, P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • Mγ γ n) + E y
  profiles : ∃ (r₀ : ℝ) (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ) (ω : ℝ → ℝ),
    0 < r₀ ∧ ConvexOn ℝ univ g ∧ ConvexOn ℝ univ G ∧ (∀ s, 0 ≤ g s) ∧ (∀ y, 0 ≤ G y) ∧
    g 0 = 0 ∧ G 0 = 0 ∧ Bornology.IsBounded {s | g s < r₀} ∧ Bornology.IsBounded {y | G y < r₀} ∧
    Hs = ham U z ∧
    MonotoneOn ω (Icc 0 r₀) ∧ (∀ t ∈ Icc 0 r₀, 0 ≤ ω t) ∧ ω 0 = 0 ∧
    Tendsto (fun t => ω t / t) (𝓝[>] 0) (𝓝 0) ∧
    (∀ s y, g s < r₀ → G y < r₀ →
      |ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤ ω (g s) + ω (G y)) ∧
    -- r_*, the bridge 𝓝 = Φ(I × Y), I = {g < 4 r_*}, Y = {G < r_*}, I_c = {g < r_*/8}
    0 < rs ∧ 4 * rs < r₀ ∧ (∀ t ∈ Icc 0 (4 * rs), ω t ≤ t / 8) ∧
    I = ({s | g s < 4 * rs}, {y | G y < rs}) ∧
    -- ass:ek-global
    (let N : Set (Phase d) := (fun c => z + P c) '' (WithLp.toLp 2 '' (I.1 ×ˢ I.2))
     let sOf : Phase d → ℝ := fun x => inner ℝ n (x - z)
     let Ws : Set (Phase d) := {x | ham U x < Hs + rs / 8}
     let Ic : Set ℝ := {s | g s < rs / 8}
     let AN : Set (Phase d) := {Phase.mk qa 0} ∪ {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, sOf x ≤ s}
     let BN : Set (Phase d) := {Phase.mk qb 0} ∪ {x ∈ frontier N ∩ Ws | ∀ s ∈ Ic, s ≤ sOf x}
     Phase.mk qa 0 ∉ closure N ∧ Phase.mk qb 0 ∉ closure N ∧ max (U qa) (U qb) < Hs - rs ∧
     (∃ δ₀ > 0, ∃ sm sp : ℝ, I.1 = Ioo sm sp ∧
       (fun c => z + P c) '' (WithLp.toLp 2 '' ({sm} ×ˢ closure I.2)) ⊆
          connectedComponentIn {x | ham U x < Hs - δ₀} (Phase.mk qa 0) ∧
       (fun c => z + P c) '' (WithLp.toLp 2 '' ({sp} ×ˢ closure I.2)) ⊆
          connectedComponentIn {x | ham U x < Hs - δ₀} (Phase.mk qb 0)) ∧
     ∀ x ∈ Ws \ closure N,
       ¬ ((closure (connectedComponentIn (Ws \ closure N) x) ∩ AN).Nonempty ∧
          (closure (connectedComponentIn (Ws \ closure N) x) ∩ BN).Nonempty)) ∧
    -- ass:ek-defect
    (∃ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) ∧ MonotoneOn δ (Ioi 0) ∧ Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop ∧
      let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
        fun s y => ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
      (fun ε => ∫ c in ({s | g s < 2 * δ ε} ×ˢ I.2),
          Real.exp (-(G c.2 + R c.1 c.2) / ε) * |deriv (fun s => R s c.2) c.1|)
        =o[𝓝[>] 0] fun ε => ε * ∫ y in I.2, Real.exp (-G y / ε))

end GKEK

end
