/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Foundations.WeakSolutions
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Basic

/-!
# Capacity source data

Literal encodings of the geometric terminal hypothesis and the two source-defined penalty
objects used throughout the Capacity area.
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology
open scoped ENNReal

namespace GKEK.Internal.Capacity

variable {d : ℕ}

/-- A bounded connected Lipschitz domain in phase space, using the pinned Tau Ceti local-graph
predicate with transverse model `EuclideanSpace ℝ (Fin (2*d-1))`. The model has codimension one in
`Phase d`, as in the source phrase “closure of a bounded Lipschitz domain” at equation
(ca:eq:kinetic-parabolic-penalty), and Lemma (ca:lem:kinetic-weak-capacity). -/
def IsBoundedLipschitzDomain (Ω : Set (GKEK.Phase d)) : Prop :=
  Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    Set.IsLipschitzDomain Ω (EuclideanSpace ℝ (Fin (2 * d - 1)))

/-- A terminal that is the closure of a bounded Lipschitz domain. The interior is the domain whose
local graph data are recorded by `IsBoundedLipschitzDomain` (the source hypothesis in equation
(ca:eq:kinetic-parabolic-penalty)). -/
def IsBoundedLipschitzDomainClosure (A : Set (GKEK.Phase d)) : Prop :=
  ∃ Ω, IsBoundedLipschitzDomain Ω ∧ A = closure Ω

/-- A compactly supported smooth boundary lifting: it is one on an open neighborhood of `A` and zero
on a disjoint open neighborhood of `B` (equation (ca:eq:kinetic-mass-bounds); Lemma
(ca:lem:kinetic-weak-capacity)). -/
def IsKineticBoundaryLifting (A B : Set (GKEK.Phase d)) (f : GKEK.Phase d → ℝ) : Prop :=
  GKEK.IsPhaseTest f ∧
    ∃ OA OB, IsOpen OA ∧ IsOpen OB ∧ A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
      (∀ x ∈ OA, f x = 1) ∧ (∀ x ∈ OB, f x = 0)

/-- A compactly supported twice continuously differentiable boundary lifting that is constant on
prescribed disjoint open neighborhoods of the two terminals (the c2 tests step in the proof of Lemma
(ca:lem:kinetic-weak-capacity)). This is the test class used to extend the limiting source pairings.
-/
def IsKineticBoundaryC2Lifting (A B : Set (GKEK.Phase d)) (f : GKEK.Phase d → ℝ) : Prop :=
  GKEK.IsPhaseC2Test f ∧
    ∃ OA OB, IsOpen OA ∧ IsOpen OB ∧ A ⊆ OA ∧ B ⊆ OB ∧ Disjoint OA OB ∧
      (∀ x ∈ OA, f x = 1) ∧ (∀ x ∈ OB, f x = 0)

/-- The full two-terminal parabolic penalty problem from equation (ca:eq:kinetic-parabolic-penalty).
Its finite-time restrictions use the shared Cauchy solution class, with zero initial datum, forcing
`k 1_A`, and absorption `k 1_(A° ∪ B°)`. The source's “same way” adjoint is the `.adjoint`
direction: appendix identify it by momentum reflection with reflected terminals, and give the same
time direction, zero datum, and forcing on `A` after reflecting back. -/
def IsKineticParabolicPenalty (_hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (_hUlip : LocallyLipschitz U) (_hUnonneg : ∀ q, 0 ≤ U q)
    (_hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (_hAB : Disjoint A.1 B.1) (k : {r : ℝ // 0 < r})
    (u uStar : ℝ → GKEK.Phase d → ℝ) : Prop :=
  0 < γ ∧ 0 < ε ∧ ∀ T, 0 < T →
    IsKineticCauchySolution .forward U γ ε T (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => 1) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) u ∧
    IsKineticCauchySolution .adjoint U γ ε T (fun _ => 0)
      (fun z => k.1 * A.1.indicator (fun _ => 1) z.2)
      (fun x => k.1 * (interior A.1 ∪ interior B.1).indicator (fun _ => 1) x) uStar

/-- The four nonnegative finite-penalty measures from equation (ca:eq:kinetic-soft-measures), in
order `μ_A`, `μ_B`, `η_A`, `η_B`. The continuous representatives are restricted pointwise to
`[0,1]`, so the displayed densities are exactly the source densities on their whole carriers. -/
def kineticSoftMeasures (_hd : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (_hUlip : LocallyLipschitz U) (_hUnonneg : ∀ q, 0 ≤ U q)
    (_hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (_γ : ℝ) (_hγ : 0 < _γ) (ε : ℝ) (_hε : 0 < ε)
    (A B : {D : Set (GKEK.Phase d) // IsBoundedLipschitzDomainClosure D})
    (_hAB : Disjoint A.1 B.1)
    (k : {r : ℝ // 0 < r})
    (h : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1})
    (hStar : {f : C(GKEK.Phase d, ℝ) // ∀ x, 0 ≤ f x ∧ f x ≤ 1}) :
    Measure (GKEK.Phase d) × Measure (GKEK.Phase d) ×
      Measure (GKEK.Phase d) × Measure (GKEK.Phase d) :=
  let μ := GKEK.gibbs U ε
  let μA := μ.withDensity (fun x =>
    ENNReal.ofReal (k.1 * A.1.indicator (fun _ => 1) x * (1 - h.1 x)))
  let μB := μ.withDensity (fun x =>
    ENNReal.ofReal (k.1 * B.1.indicator (fun _ => 1) x * h.1 x))
  let ηA := μ.withDensity (fun x =>
    ENNReal.ofReal (k.1 * A.1.indicator (fun _ => 1) x * (1 - hStar.1 x)))
  let ηB := μ.withDensity (fun x =>
    ENNReal.ofReal (k.1 * B.1.indicator (fun _ => 1) x * hStar.1 x))
  (μA, μB, ηA, ηB)

end GKEK.Internal.Capacity

end
