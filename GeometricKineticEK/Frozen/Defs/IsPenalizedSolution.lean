/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.gibbs
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.dT
public import GeometricKineticEK.Frozen.Defs.adjOp
public import GeometricKineticEK.Frozen.Defs.IsTest

/-!
# FROZEN: `GKEK.IsPenalizedSolution` (FROZEN_LITERAL_DEFINITION)

Author-approved on 2026-11-19. Source: `manuscript/manuscript.tex`, eq:ek-killed-evolution; ca:lem:pde-kinetic-evolution; ca:eq:kinetic-cauchy-weak (line 148).
Do not edit: this file is bound by hash in `formalization/declarations.json`. A defect requires an
author-approved versioned successor.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- `w` is a solution, in the class of `ca:lem:pde-kinetic-evolution`, of the penalized
Cauchy problem `∂_t w - 𝓛_ε w + k 1_B w = 0`, `w(0) = 1_{Bᶜ}`, on `[0,∞)`, in the weak
form `ca:eq:kinetic-cauchy-weak`; and `w` is continuous for positive time (the
representative used for point evaluation). -/
structure IsPenalizedSolution (U : Pos d → ℝ) (γ ε : ℝ) (B : Set (Phase d)) (k : ℝ)
    (w : ℝ → Phase d → ℝ) : Prop where
  meas : Measurable (Function.uncurry w)
  bdd : ∃ C, ∀ t ≥ 0, ∀ x, |w t x| ≤ C
  cont_L2 : ∀ t₀ ≥ (0 : ℝ),
    Tendsto (fun t => ∫ x, (w t x - w t₀ x) ^ 2 ∂gibbs U ε) (𝓝[Ici 0] t₀) (𝓝 0)
  init : w 0 =ᵐ[gibbs U ε] (Bᶜ).indicator 1
  grad : ∃ G : ℝ → Phase d → Pos d, Measurable (Function.uncurry G) ∧
    (∀ T ≥ (0 : ℝ), ∫⁻ t in Icc 0 T, ∫⁻ x, ‖G t x‖ₑ ^ 2 ∂gibbs U ε < ∞) ∧
    ∀ ψ, IsTest ψ → tsupport ψ ⊆ Ioi 0 ×ˢ univ →
      ∫ z, w z.1 z.2 • gradP ψ z = -∫ z, ψ z • G z.1 z.2
  weak : ∀ ψ, IsTest ψ →
    ∫ t in Ioi 0, ∫ x, w t x * (-dT ψ (t, x) - adjOp U γ ε ψ (t, x)
        + k * B.indicator 1 x * ψ (t, x)) ∂gibbs U ε
      = ∫ x, (Bᶜ).indicator 1 x * ψ (0, x) ∂gibbs U ε
  cont : ContinuousOn (Function.uncurry w) (Ioi 0 ×ˢ univ)

end GKEK

end
