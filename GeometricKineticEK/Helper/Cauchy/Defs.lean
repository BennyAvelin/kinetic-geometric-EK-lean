/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Frozen.Defs.Mgamma
public import GeometricKineticEK.Frozen.Defs.projQ

/-!
# Source definitions for the Cauchy area

The potential gate below records only the local Lipschitz, normalization, and quadratic
confinement fields used by the Cauchy sources; it does not add the double-well fields in
`GKEK.Standing`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

/-- The forward whole-space kinetic Cauchy equation with its initial trace (equation
(ca:eq:kinetic-cauchy)). -/
def kineticCauchy (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  GKEK.KineticCauchyWeakForm .forward U γ ε T f g κ u ∧
    u 0 =ᵐ[GKEK.gibbs U ε] f

/-- The weighted distribution convention, including local potential regularity and local essential
boundedness (equation (ca:eq:kinetic-distribution-convention)). -/
def kineticDistributionConvention (direction : GKEK.KineticOperatorDirection)
    (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ) (u : Phase d → ℝ)
    (σ : GKEK.SignedRadonMeasureOn D) : Prop :=
  0 < γ ∧ 0 < ε ∧ LocallyLipschitzOn (GKEK.projQ D) U ∧
    GKEK.LocallyEssentiallyBoundedOn volume D u ∧
    GKEK.GibbsWeightedDistributionEquationOn direction D U γ ε u σ

/-- The generator with an explicit representative `F` of the configuration force. This is used only
to state that the evolution conclusions are unchanged when the a.e. representative of `∇U` is
changed (Lemma (ca:lem:pde-kinetic-evolution)). The shared `GKEK.generator` remains the canonical
operator. -/
def generatorWithForce (F : Pos d → Pos d) (γ ε : ℝ)
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  inner ℝ z.2.p (GKEK.gradQ ψ z)
    - inner ℝ (F z.2.q + γ • z.2.p) (GKEK.gradP ψ z)
    + γ * ε * GKEK.lapP ψ z

/-- The Gibbs formal adjoint with the same explicit force representative used by
`generatorWithForce` (Lemma (ca:lem:pde-kinetic-evolution)). -/
def adjOpWithForce (F : Pos d → Pos d) (γ ε : ℝ)
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  -inner ℝ z.2.p (GKEK.gradQ ψ z)
    + inner ℝ (F z.2.q - γ • z.2.p) (GKEK.gradP ψ z)
    + γ * ε * GKEK.lapP ψ z

/-- The test operator associated with a forward or adjoint equation when the force representative is
supplied explicitly (Lemma (ca:lem:pde-kinetic-evolution)). -/
def gibbsAdjointTestOperatorWithForce (direction : GKEK.KineticOperatorDirection)
    (F : Pos d → Pos d) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) : ℝ :=
  match direction with
  | .forward => adjOpWithForce F γ ε ψ z
  | .adjoint => generatorWithForce F γ ε ψ z

/-- The finite-strip Cauchy weak formulation with an explicit a.e. representative of `∇U` (Lemma
(ca:lem:pde-kinetic-evolution)). -/
def KineticCauchyWeakFormWithForce (direction : GKEK.KineticOperatorDirection)
    (U : Pos d → ℝ) (F : Pos d → Pos d) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  ∀ ψ, GKEK.IsFiniteStripCauchyTest T ψ →
    ∫ t in Ioo 0 T, ∫ x,
      u t x * (-GKEK.dT ψ (t, x)
        - gibbsAdjointTestOperatorWithForce direction F γ ε ψ (t, x)
        + κ x * ψ (t, x)) ∂(GKEK.gibbs U ε) ∂volume =
      ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂GKEK.gibbs U ε ∂volume
        + ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε

/-- A finite-strip solution class with an explicit force representative, retaining the shared
boundedness, trace, graph and strong-continuity conditions (Lemma (ca:lem:pde-kinetic-evolution)).
-/
def IsKineticCauchySolutionWithForce (direction : GKEK.KineticOperatorDirection)
    (U : Pos d → ℝ) (F : Pos d → Pos d) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  GKEK.KineticCauchyComparisonAdmissible U ε T f g κ u ∧
    KineticCauchyWeakFormWithForce direction U F γ ε T f g κ u

/-- The stationary weak equation with an explicit force representative; this makes the
representative invariance in the stationary part of the evolution theorem an explicit hypothesis
(Lemma (ca:lem:pde-kinetic-evolution)). -/
def spatialLebesgueAdjointWithForce (direction : GKEK.KineticOperatorDirection)
    (F : Pos d → Pos d) (γ ε : ℝ) (φ : Phase d → ℝ) (x : Phase d) : ℝ :=
  match direction with
  | .forward =>
      -inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0,x))
        + inner ℝ (F x.q + γ • x.p) (GKEK.gradP (fun z => φ z.2) (0,x))
        + γ * (d : ℝ) * φ x + γ * ε * GKEK.lapP (fun z => φ z.2) (0,x)
  | .adjoint =>
      inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0,x))
        - inner ℝ (F x.q - γ • x.p) (GKEK.gradP (fun z => φ z.2) (0,x))
        + γ * (d : ℝ) * φ x + γ * ε * GKEK.lapP (fun z => φ z.2) (0,x)

/-- The stationary weak equation with an explicit force representative; this makes the
representative invariance in both operator directions explicit (Lemma
(ca:lem:pde-kinetic-evolution)). -/
def WeakNegativeGeneratorEquationWithForceOn (direction : GKEK.KineticOperatorDirection)
    (D : Set (Phase d)) (F : Pos d → Pos d) (γ ε : ℝ) (w r : Phase d → ℝ) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn w D volume ∧ LocallyIntegrableOn r D volume ∧
    ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
      ∫ x in D, w x * (-spatialLebesgueAdjointWithForce direction F γ ε φ x) ∂volume =
      ∫ x in D, r x * φ x ∂volume

/-- Quadratic confinement of the configuration potential, with the source's fixed witnesses `c > 0`
and `C ≥ 0` (equation (eq:confinement); the whole-space weak existence theorem in L²). -/
def QuadraticallyConfined (U : Pos d → ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q

/-- The configuration-space convolution of `U` with the rescaled fixed mollifier
`ϑ_j(q) = j^d ϑ(jq)` (Lemma (ca:lem:weighted-tests)). -/
def smoothedPotential (ϑ : Pos d → ℝ) (U : Pos d → ℝ)
    (j : {n : ℕ // 0 < n}) (q : Pos d) : ℝ :=
  ∫ y, U (q - y) * (j.1 : ℝ) ^ d * ϑ ((j.1 : ℝ) • y) ∂volume

/-- The convex positive-part regularizer whose second derivative is `h(r/a)`, with its normalization
at zero (Lemma (ca:lem:pde-kinetic-evolution)). -/
def positivePartRegularizer (h : ℝ → ℝ) (a : {a : ℝ // 0 < a}) (r : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..r, (r - s) * h (s / a.1)

/-- A fixed phase mollifier profile: smooth, nonnegative, symmetric, unit mass and supported in the
unit phase ball (Lemma (ca:lem:commutator)). -/
def IsPhaseMollifier (φ : Phase d → ℝ) : Prop :=
  GKEK.IsPhaseTest φ ∧ (∀ x, 0 ≤ φ x) ∧ (∀ x, φ (-x) = φ x) ∧
    (tsupport φ ⊆ Metric.closedBall 0 1) ∧ ∫ x, φ x ∂volume = 1

/-- The phase mollifier `φ_δ(x) = δ^{-2d} φ(x/δ)` for positive scale `δ` (Lemma
(ca:lem:commutator)). -/
def phaseMollifier (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) : ℝ :=
  (δ.1⁻¹) ^ (2 * d) * φ ((δ.1⁻¹) • x)

/-- Spatial phase convolution with the fixed phase mollifier (Lemma (ca:lem:commutator)). -/
def phaseMollify (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (x : Phase d) : ℝ :=
  ∫ y, f y * phaseMollifier φ δ (x - y) ∂volume

/-- The time-slice phase convolution `w_δ(t,x) = ∫ w(t,Y) φ_δ(x-Y) dY` (Lemma (ca:lem:commutator)).
-/
def spacetimePhaseMollify (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (w : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) : ℝ :=
  phaseMollify φ δ (fun y => w (t, y)) x

/-- Time convolution of a spacetime function with a compactly supported kernel, used after the phase
convolution in the commutator lemma (Lemma (ca:lem:commutator)). -/
def spacetimeTimeMollify (θ : ℝ → ℝ) (w : ℝ × Phase d → ℝ)
    (t : ℝ) (x : Phase d) : ℝ :=
  ∫ s, w (s, x) * θ (t - s) ∂volume

/-- The linear drift in the spatial commutator decomposition, for the forward or adjoint operator
(Lemma (ca:lem:commutator)). -/
def linearDrift (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (x : Phase d) : Phase d :=
  match direction with
  | .forward => Phase.mk x.p (-γ • x.p)
  | .adjoint => Phase.mk (-x.p) (-γ • x.p)

/-- The constant derivative of the linear drift field, applied to a phase-space vector (equation
(ca:eq:kinetic-commutator)). -/
def linearDriftDerivative (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (x : Phase d) : Phase d :=
  linearDrift direction γ x

/-- The mean-zero kernel `Db Z · ∇φ_δ(Z) + (tr Db)φ_δ(Z)` for the linear transport commutator
(equation (ca:eq:kinetic-commutator)). -/
def commutatorKernel (direction : GKEK.KineticOperatorDirection) (γ : ℝ)
    (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) : ℝ :=
  inner ℝ (linearDriftDerivative direction γ x)
      (gradient (fun y => phaseMollifier φ δ y) x)
    - γ * (d : ℝ) * phaseMollifier φ δ x

/-- The linear-drift commutator written with its mean-zero kernel (equation
(ca:eq:kinetic-commutator)). -/
def commutator (w : ℝ × Phase d → ℝ) (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (t : ℝ) (x : Phase d) : ℝ :=
  ∫ y, (w (t, y) - w (t, x)) * commutatorKernel direction γ φ δ (x - y) ∂volume

/-- The distributional action of the linear transport field on a locally integrable phase function,
paired with a smooth compactly supported test. The divergence of `linearDrift` is `-γ d`, so this
definition does not differentiate the rough input (equation (ca:eq:kinetic-commutator)). -/
def linearDriftDistributionPairing (direction : GKEK.KineticOperatorDirection)
    (γ : ℝ) (w ψ : Phase d → ℝ) : ℝ :=
  -∫ x, w x * (inner ℝ (linearDrift direction γ x) (gradient ψ x)
    - γ * (d : ℝ) * ψ x) ∂volume

/-- The force commutator `(∇U)w_δ - ((∇U)w)*φ_δ`, kept as a configuration vector so it remains
inside the momentum divergence (Lemma (ca:lem:commutator)). -/
def forceCommutator (U : Pos d → ℝ) (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (w : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) : Pos d :=
  (spacetimePhaseMollify φ δ w t x) • gradient U x.q
    - ∫ y, (w (t, y) * phaseMollifier φ δ (x - y)) • gradient U y.q ∂volume

/-- Uniform convergence on the source carrier, written by its epsilon definition so target
statements do not require a choice of a supremum representative. -/
def UniformlyConverges {α : Type*}
    (f : ℕ → α → ℝ) (g : α → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ n in Filter.atTop, ∀ x, |f n x - g x| < η

/-- The spatial interior on which a phase convolution of radius `δ` is defined using only values
from the open domain (Lemma (ca:lem:commutator)). -/
def phaseδInterior (D : Set (Phase d)) (δ : ℝ) : Set (Phase d) :=
  {x | Metric.closedBall x δ ⊆ D}

/-- The phase Hamiltonian transport `p·∇q - ∇U·∇p` used in Gibbs integration by parts (equation
(ca:eq:pde-k1-core-energy)). This is distinct from the Kolmogorov transport
`GKEK.kineticTransport = ∂t + p·∇q`. -/
def hamiltonianTransport (U : Pos d → ℝ) (ψ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) : ℝ :=
  inner ℝ z.2.p (GKEK.gradQ ψ z) -
    inner ℝ (gradient U z.2.q) (GKEK.gradP ψ z)

/-- Momentum divergence of a phase-space vector field, written componentwise for distributional
force pairings (Lemma (ca:lem:commutator)). -/
def momentumDivergence (F : ℝ × Phase d → Pos d) (z : ℝ × Phase d) : ℝ :=
  ∑ i : Fin d, GKEK.phaseMomentumPartial (fun x => F (z.1, x) i) i z.2

/-- The real-valued local `Lᵖ` size used in Euclidean cylinder estimates; the source estimates are
stated with real norms on finite cylinders (equation (ca:eq:kinetic-local-holder) and equation
(ca:eq:kinetic-local-upper)). -/
def localLpNorm (f : ℝ × Phase d → ℝ) (p : ℝ≥0∞) (D : Set (ℝ × Phase d)) : ℝ :=
  (eLpNorm f p (volume.restrict D)).toReal

/-- Weak continuity of a chosen Gibbs `L²` slice representative on a finite time strip, including
actual `L²` membership at every time (the weakly continuous representative with strong initial trace
). -/
def WeaklyContinuousL2OnStrip (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  (∀ t, t ∈ Icc 0 T → MemLp (u t) 2 (GKEK.gibbs U ε)) ∧
    ∀ v : Lp ℝ 2 (GKEK.gibbs U ε),
      ContinuousOn (fun t : ℝ => ∫ x, v x * u t x ∂GKEK.gibbs U ε) (Icc 0 T)


/-- A locally integrable function has the indicated distributional momentum derivative in `L¹_loc`,
without imposing the `L²_loc` function hypothesis carried by `HasWeakMomentumGradientOn` (Lemma
(ca:lem:position-constant)). -/
def HasWeakMomentumDerivativeL1On (D : Set (Phase d))
    (w : Phase d → ℝ) (G : Phase d → Pos d) : Prop :=
  LocallyIntegrableOn w D volume ∧ LocallyIntegrableOn G D volume ∧
  ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
    ∀ i : Fin d,
      ∫ x, w x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x, G x i * φ x ∂volume

/-- A local weak configuration gradient, stated by integration by parts against phase tests (item
(item:weighted-tests-convergence)). -/
def HasWeakPositionGradientOn (D : Set (Phase d))
    (w : Phase d → ℝ) (G : Phase d → Pos d) : Prop :=
  LocallyIntegrableOn w D volume ∧ LocallyIntegrableOn G D volume ∧
  ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ D →
    ∀ i : Fin d,
      ∫ x in D, w x * GKEK.gradQ (fun z => φ z.2) (0, x) i ∂volume =
        -∫ x in D, G x i * φ x ∂volume

/-- The finite-strip output of the replacement Lions route, all on one representative: bounded weak
solution, spacetime graph gradient, weakly continuous actual `L²` slices with initial datum, affine
all-slice bound, and strong convergence to the datum (the whole-space construction of the Cauchy
solution). -/
def LionsFiniteStripOutput (U : Pos d → ℝ) (γ ε T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  GKEK.LionsWeakForm U γ ε T f g κ u ∧
  GKEK.EssentiallyBoundedOn volume (Icc 0 T ×ˢ Set.univ) (Function.uncurry u) ∧
  GKEK.KineticCauchyGraphSpace U ε T u ∧
  WeaklyContinuousL2OnStrip U ε T u ∧
  u 0 =ᵐ[GKEK.gibbs U ε] f ∧
  (∀ t, t ∈ Icc 0 T → ∀ᵐ x ∂GKEK.gibbs U ε,
    |u t x| ≤ (eLpNorm f ⊤ volume).toReal + t *
      (eLpNorm g ⊤ ((volume.restrict (Ioo 0 T)).prod volume)).toReal) ∧
  Filter.Tendsto (fun t : ℝ => eLpNorm (fun x => u t x - f x) 2 (GKEK.gibbs U ε))
    (nhdsWithin 0 (Ioi 0)) (𝓝 0)

end GKEK.Internal.Cauchy

end
