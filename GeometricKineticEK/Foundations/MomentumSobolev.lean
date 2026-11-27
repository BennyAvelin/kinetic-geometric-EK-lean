/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.IsTest
public import GeometricKineticEK.Foundations.KolmogorovGeometry

/-!
# Shared momentum-Sobolev classes

Local `L²` conditions, weak momentum gradients, and the kinetic energy space used by the
stationary, Cauchy, and regularity areas.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace GKEK

variable {d : ℕ}

/-- Local `L²` membership on an open carrier, expressed by `MemLp` on each compact subset. This is
the `L²_loc` convention in equation (eq:poisson-local-class) and the local weak space and its
top-time convention. -/
def LocallyMemLpOn {α β : Type*} [MeasurableSpace α] [TopologicalSpace α]
    [NormedAddCommGroup β]
    [NormedSpace ℝ β] (μ : Measure α) (D : Set α) (f : α → β) : Prop :=
  ∀ K, IsCompact K → K ⊆ D → MemLp f (2 : ℝ≥0∞) (μ.restrict K)

/-- Infinitely differentiable compactly supported tests on phase space, used for stationary
distributional equations (equation (eq:poisson-local-class)). The order `∞` is the smooth order in
Mathlib; order `⊤` denotes analyticity. -/
def IsPhaseTest (φ : Phase d → ℝ) : Prop := ContDiff ℝ ∞ φ ∧ HasCompactSupport φ

/-- Compactly supported `C²` phase tests used in the weighted-test approximation (Lemma
(ca:lem:weighted-tests)). -/
def IsPhaseC2Test (φ : Phase d → ℝ) : Prop := ContDiff ℝ 2 φ ∧ HasCompactSupport φ

/-- Foundations spelling of the frozen smooth compact time--phase test predicate; this is a
definitional alias of `GKEK.IsTest` version 2 (the definition of weak subsolutions, supersolutions
and solutions; equation (ca:eq:kinetic-cauchy-weak)). -/
abbrev IsSmoothCompactTimePhaseTest (φ : ℝ × Phase d → ℝ) : Prop := IsTest φ

/-- Compactly supported `C²` tests on time--phase space used by the parabolic clause of the
weighted-test approximation (Lemma (ca:lem:weighted-tests)). -/
def IsTimePhaseC2Test (φ : ℝ × Phase d → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ HasCompactSupport φ

/-- The `i`th momentum derivative of a phase test, computed in the direction of the `i`th Euclidean
basis vector (equation (eq:poisson-local-class)). -/
def phaseMomentumPartial (φ : Phase d → ℝ) (i : Fin d) (x : Phase d) : ℝ :=
  fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p (EuclideanSpace.single i 1)

/-- The `i`th momentum derivative of a space-time test, using the frozen time--phase coordinates
(the definition of weak subsolutions, supersolutions and solutions). -/
def spacetimeMomentumPartial (φ : ℝ × Phase d → ℝ) (i : Fin d)
    (z : ℝ × Phase d) : ℝ :=
  fderiv ℝ (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p (EuclideanSpace.single i 1)

/-- `G` is a representative of the weak momentum gradient of `u` on `D`: it is locally `L²` and
satisfies the componentwise distributional integration-by-parts identity against every smooth
compactly supported test in `D` (equation (eq:poisson-local-class); the local weak space and its
top-time convention). The representative is the displayed `Pos d`-valued function `G`; replacing it
by an almost-everywhere equal function has the same meaning. -/
def HasWeakMomentumGradientOn (D : Set (Phase d)) (u : Phase d → ℝ)
    (G : Phase d → Pos d) : Prop :=
  IsOpen D ∧ AEStronglyMeasurable G (volume.restrict D) ∧
  LocallyMemLpOn volume D u ∧ LocallyMemLpOn volume D G ∧
  ∀ φ, IsPhaseTest φ → tsupport φ ⊆ D → ∀ i,
    ∫ x in D, u x * phaseMomentumPartial φ i x ∂volume =
      -∫ x in D, G x i * φ x ∂volume

/-- The time--phase version of `HasWeakMomentumGradientOn`, with its weak derivative tested on the
open spacetime domain (the local weak space and its top-time convention). -/
def HasWeakMomentumGradientSpacetimeOn (D : Set (ℝ × Phase d))
    (u : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d) : Prop :=
  IsOpen D ∧ AEStronglyMeasurable G (volume.restrict D) ∧
  LocallyMemLpOn volume D u ∧ LocallyMemLpOn volume D G ∧
  ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D → ∀ i,
    ∫ z in D, u z * spacetimeMomentumPartial φ i z ∂volume =
      -∫ z in D, G z i * φ z ∂volume

/-- The stationary momentum-Sobolev condition `u, ∇ₚu ∈ L²_loc(D)` with an explicit weak gradient
representative (equation (eq:poisson-local-class)). -/
def MomentumSobolevOn (D : Set (Phase d)) (u : Phase d → ℝ) : Prop :=
  ∃ G : Phase d → Pos d, HasWeakMomentumGradientOn D u G

/-- The spacetime momentum-Sobolev condition with a specified weak gradient, used in the regularity
space `H(U)` (the local weak space and its top-time convention). -/
def MomentumSobolevSpacetimeOn (D : Set (ℝ × Phase d)) (u : ℝ × Phase d → ℝ) : Prop :=
  ∃ G : ℝ × Phase d → Pos d, HasWeakMomentumGradientSpacetimeOn D u G

/-- The kinetic Sobolev space `H(U)`: locally square-integrable functions on an open space-time set
whose weak momentum gradients are locally square-integrable (the local weak space and its top-time
convention). -/
def HSpace (U : Set (ℝ × Phase d)) : Set (ℝ × Phase d → ℝ) :=
  {u | MomentumSobolevSpacetimeOn U u}

/-- The cylinder version of `H(U)`. Integrability is on the full source cylinder, including its top
face; the distributional derivative is tested on the open interior (the local weak space and its
top-time convention). -/
def IsKineticCylinderH (r : ℝ) (hr : 0 < r) (z₀ : ℝ × Phase d)
    (u : ℝ × Phase d → ℝ) : Prop :=
  ∃ G : ℝ × Phase d → Pos d,
    MemLp u (2 : ℝ≥0∞) (volume.restrict (kineticCylinder r hr z₀)) ∧
    MemLp G (2 : ℝ≥0∞) (volume.restrict (kineticCylinder r hr z₀)) ∧
    HasWeakMomentumGradientSpacetimeOn (kineticOpenCylinder r hr z₀) u G

end GKEK

end
