/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.Phase_mk
public import GeometricKineticEK.Frozen.Defs.gibbs
public import GeometricKineticEK.Frozen.Defs.adjOp
public import GeometricKineticEK.Frozen.Defs.dT
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.IsPenalizedSolution
public import GeometricKineticEK.Foundations.KineticOperator
public import GeometricKineticEK.Foundations.MomentumSobolev

/-!
# Shared kinetic weak-solution classes

The local distribution conventions, regularity flux classes, and finite-strip Cauchy class
shared by the Cauchy, Wells, Capacity, and Regularity areas. The Foundations time--phase
test spelling is a definitional alias of frozen `IsTest` version 2.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Laplacian ContDiff

namespace GKEK

variable {d : ℕ}

/-- The real Gibbs density `ρ_ε(x) = exp(-ℋ(x)/ε)` used in the ordinary signed-source pairing
(equation (eq:gibbs); Lemma (ca:lem:weighted-tests)). -/
def gibbsDensity (U : Pos d → ℝ) (ε : ℝ) (x : Phase d) : ℝ :=
  Real.exp (-ham U x / ε)

/-- The total unnormalized Gibbs mass `Z_ε = μ_ε(univ)` (equation (eq:gibbs)). Its real cast is used
only after finiteness has been established. -/
def gibbsTotalMass (U : Pos d → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  gibbs U ε Set.univ

/-- The only exponents used by the weighted-test approximation are `+1` and `-1` (Lemma
(ca:lem:weighted-tests)). -/
inductive GibbsTestSign where
  | positiveExponent
  | negativeExponent
  deriving DecidableEq, Repr

/-- The real exponent corresponding to the two source signs in `GibbsTestSign` (Lemma
(ca:lem:weighted-tests)). -/
def GibbsTestSign.exponent : GibbsTestSign → ℝ
  | .positiveExponent => 1
  | .negativeExponent => -1

/-- A signed Radon source on an open domain, represented by its mutually singular positive and
negative Jordan parts, each regular and finite on compact sets (equation
(ca:eq:kinetic-distribution-convention); Lemma (ca:lem:weighted-tests)). -/
structure SignedRadonMeasureOn {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (D : Set α) where
  /-- The positive locally finite Radon part on the domain subtype (equation
  (ca:eq:kinetic-distribution-convention)). -/
  positive : Measure {x // x ∈ D}
  /-- The negative locally finite Radon part on the domain subtype (equation
  (ca:eq:kinetic-distribution-convention)). -/
  negative : Measure {x // x ∈ D}
  /-- Regularity of the positive Jordan part, including finiteness on compact sets (equation
  (ca:eq:kinetic-distribution-convention)). -/
  positive_regular : Measure.Regular positive
  /-- Regularity of the negative Jordan part, including finiteness on compact sets (equation
  (ca:eq:kinetic-distribution-convention)). -/
  negative_regular : Measure.Regular negative
  /-- The positive and negative parts are mutually singular, as for the Jordan decomposition of a
  signed source (equation (ca:eq:kinetic-distribution-convention)). -/
  mutuallySingular : Measure.MutuallySingular positive negative

/-- A finite compactly supported signed source has both Jordan parts carried by a compact subset of
the domain subtype (Lemma (ca:lem:kinetic-energy)). -/
def IsFiniteCompactlySupportedSignedRadonMeasureOn {α : Type*} [MeasurableSpace α]
    [TopologicalSpace α] {D : Set α} (σ : SignedRadonMeasureOn D) : Prop :=
  ∃ K : Set {x // x ∈ D}, IsCompact K ∧ σ.positive Kᶜ = 0 ∧ σ.negative Kᶜ = 0

/-- A compactly supported signed Radon source has finite positive and negative total masses, by
regularity of its Jordan parts (Lemma (ca:lem:kinetic-energy)). -/
theorem IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top
    {α : Type*} [MeasurableSpace α] [TopologicalSpace α] {D : Set α}
    (σ : SignedRadonMeasureOn D) (hσ : IsFiniteCompactlySupportedSignedRadonMeasureOn σ) :
    σ.positive Set.univ < (∞ : ℝ≥0∞) ∧ σ.negative Set.univ < (∞ : ℝ≥0∞) := by
  obtain ⟨K, hK, hpositive, hnegative⟩ := hσ
  have hpositiveK : σ.positive K < (∞ : ℝ≥0∞) := by
    have hfinite : IsFiniteMeasureOnCompacts σ.positive :=
      σ.positive_regular.toIsFiniteMeasureOnCompacts
    exact hfinite.lt_top_of_isCompact hK
  have hnegativeK : σ.negative K < (∞ : ℝ≥0∞) := by
    have hfinite : IsFiniteMeasureOnCompacts σ.negative :=
      σ.negative_regular.toIsFiniteMeasureOnCompacts
    exact hfinite.lt_top_of_isCompact hK
  constructor
  · calc
      σ.positive Set.univ = σ.positive (K ∪ Kᶜ) := by simp
      _ ≤ σ.positive K + σ.positive Kᶜ := measure_union_le (μ := σ.positive) K Kᶜ
      _ = σ.positive K := by simp [hpositive]
      _ < (∞ : ℝ≥0∞) := hpositiveK
  · calc
      σ.negative Set.univ = σ.negative (K ∪ Kᶜ) := by simp
      _ ≤ σ.negative K + σ.negative Kᶜ := measure_union_le (μ := σ.negative) K Kᶜ
      _ = σ.negative K := by simp [hnegative]
      _ < (∞ : ℝ≥0∞) := hnegativeK

/-- Pair a compactly supported test, integrable against both Jordan parts, with the signed Radon
source represented by `σ` (equation (ca:eq:kinetic-distribution-convention)). For globally bounded
Borel functions, use this pairing with a finite compactly supported; otherwise require integrability
against both parts. -/
def signedRadonPairing {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    {D : Set α} (σ : SignedRadonMeasureOn D) (φ : α → ℝ) : ℝ :=
  (∫ x : {x // x ∈ D}, φ x.1 ∂σ.positive)
    - (∫ x : {x // x ∈ D}, φ x.1 ∂σ.negative)

/-- Essential boundedness on a measurable region, encoded as actual-function `L∞` membership.
`MemLp` includes almost-everywhere strong measurability: the displayed function must be
almost-everywhere strongly measurable for the restricted measure (equation
(ca:eq:kinetic-local-equation); equation (ca:eq:kinetic-cauchy)). -/
def EssentiallyBoundedOn {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (D : Set α) (f : α → ℝ) : Prop :=
  MemLp f (⊤ : ℝ≥0∞) (μ.restrict D)

/-- Essential boundedness of a normed-vector-valued coefficient on a measurable region, with
almost-everywhere strong measurability included through `MemLp` (equation
(ca:eq:kinetic-local-equation)). -/
def EssentiallyBoundedVectorOn {α β : Type*} [MeasurableSpace α]
    [NormedAddCommGroup β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (D : Set α) (f : α → β) : Prop :=
  MemLp f (⊤ : ℝ≥0∞) (μ.restrict D)

/-- Measurability of data restricted to a specified domain, expressed as measurability of its
pullback to the domain subtype (equation (eq:cauchy) in Proposition (prop:pde-input)). -/
def MeasurableOnDomain {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (D : Set α) (f : α → β) : Prop :=
  Measurable (fun x : {x // x ∈ D} => f x.1)

/-- Local essential boundedness, checked as `L∞` membership on every compact subset of a domain
(equation (ca:eq:kinetic-distribution-convention)). -/
def LocallyEssentiallyBoundedOn {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
    (μ : Measure α) (D : Set α) (f : α → ℝ) : Prop :=
  ∀ K, IsCompact K → K ⊆ D → EssentiallyBoundedOn μ K f

/-- The ordinary-distribution test operator associated to the selected kinetic equation. Its forward
and adjoint cases are fixed by `spatialLebesgueAdjointFor` (Lemma (ca:lem:weighted-tests)). -/
def phaseLebesgueAdjointFor (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ) (x : Phase d) : ℝ :=
  spatialLebesgueAdjointFor direction U γ ε φ x

/-- The relation used for a distributional subsolution or supersolution against nonnegative tests
(Lemma (ca:lem:weighted-tests)). -/
inductive DistributionInequalityKind where
  | subsolution
  | supersolution
  deriving DecidableEq, Repr

/-- Interpret a distributional inequality kind as its corresponding real order relation (Lemma
(ca:lem:weighted-tests)). -/
def DistributionInequalityKind.Holds (kind : DistributionInequalityKind)
    (lhs rhs : ℝ) : Prop :=
  match kind with
  | .subsolution => lhs ≤ rhs
  | .supersolution => lhs ≥ rhs

/-- The Gibbs-weighted phase pairing of `u` against the selected formal test operator (equation
(ca:eq:kinetic-distribution-convention)). -/
def GibbsWeightedPhaseTestPairing (direction : KineticOperatorDirection)
    (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ) (u : Phase d → ℝ)
    (φ : Phase d → ℝ) : ℝ :=
  ∫ x in D,
    u x * (-gibbsAdjointTestOperator direction U γ ε (fun z => φ z.2) (0, x))
      ∂gibbs U ε

/-- The ordinary Lebesgue phase pairing of `u` against the selected Lebesgue formal adjoint (Lemma
(ca:lem:weighted-tests)). -/
def OrdinaryPhaseTestPairing (direction : KineticOperatorDirection)
    (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ) (u : Phase d → ℝ)
    (φ : Phase d → ℝ) : ℝ :=
  ∫ x in D, u x * (-phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume

/-- The ordinary source pairing `∫ (φ / ρ_ε) dσ` on phase space (Lemma (ca:lem:weighted-tests)). -/
def OrdinaryPhaseSourcePairing {D : Set (Phase d)}
    (σ : SignedRadonMeasureOn D) (U : Pos d → ℝ) (ε : ℝ)
    (φ : Phase d → ℝ) : ℝ :=
  signedRadonPairing σ (fun x => φ x / gibbsDensity U ε x)

/-- The time--phase Gibbs-weighted pairing of `u` with the parabolic formal test operator (Lemma
(ca:lem:weighted-tests)). -/
def GibbsWeightedParabolicTestPairing (direction : KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (u φ : ℝ × Phase d → ℝ) : ℝ :=
  ∫ z in D,
    u z * (-dT φ z - gibbsAdjointTestOperator direction U γ ε φ z)
      ∂(volume.prod (gibbs U ε))

/-- The time--phase ordinary Lebesgue pairing with the selected formal adjoint (Lemma
(ca:lem:weighted-tests)). -/
def OrdinaryParabolicTestPairing (direction : KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (u φ : ℝ × Phase d → ℝ) : ℝ :=
  ∫ z in D,
    u z * (-dT φ z - spacetimeLebesgueAdjointFor direction U γ ε φ z)
      ∂(volume.prod volume)

/-- The ordinary source pairing `∫ (φ / ρ_ε) dσ` in time--phase space (Lemma
(ca:lem:weighted-tests)). -/
def OrdinaryParabolicSourcePairing {D : Set (ℝ × Phase d)}
    (σ : SignedRadonMeasureOn D) (U : Pos d → ℝ) (ε : ℝ)
    (φ : ℝ × Phase d → ℝ) : ℝ :=
  signedRadonPairing σ (fun z => φ z / gibbsDensity U ε z.2)

/-- Ordinary distributional form of `-A u = h` on an open phase-space domain, where `A` is selected
by `direction`. The source density and solution are locally integrable (equation
(eq:poisson-local-class); Lemma (ca:lem:weighted-tests)). -/
def WeakNegativeGeneratorEquationOn (direction : KineticOperatorDirection)
    (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ) (u h : Phase d → ℝ) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧ LocallyIntegrableOn h D volume ∧
  ∀ φ, IsPhaseTest φ → tsupport φ ⊆ D →
    ∫ x in D, u x * (-phaseLebesgueAdjointFor direction U γ ε φ x) ∂volume =
      ∫ x in D, h x * φ x ∂volume

/-- Ordinary distributional form with a general signed Radon. The right side is the `φ / ρε`
pairing; `direction` selects the matching Lebesgue formal adjoint (Lemma (ca:lem:weighted-tests)).
-/
def OrdinaryDistributionEquationOn (direction : KineticOperatorDirection)
    (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ) (u : Phase d → ℝ)
    (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧
  ∀ φ, IsPhaseTest φ → tsupport φ ⊆ D →
    OrdinaryPhaseTestPairing direction D U γ ε u φ =
      OrdinaryPhaseSourcePairing σ U ε φ

/-- Ordinary signed-source subsolution or supersolution on an open phase-space domain. The
nonnegative-test inequality shares the same test and source pairings as the equality predicate
(Lemma (ca:lem:weighted-tests)). -/
def OrdinaryDistributionInequalityOn (kind : DistributionInequalityKind)
    (direction : KineticOperatorDirection) (D : Set (Phase d)) (U : Pos d → ℝ)
    (γ ε : ℝ) (u : Phase d → ℝ) (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧
  ∀ φ, IsPhaseTest φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
    kind.Holds (OrdinaryPhaseTestPairing direction D U γ ε u φ)
      (OrdinaryPhaseSourcePairing σ U ε φ)

/-- Gibbs-weighted distributional form of `-A u = ρ⁻¹σ` on an open domain. Forward equations test
with the frozen Gibbs adjoint and adjoint equations test with the generator. The source is locally
finite Radon, with no global finite-total-variation restriction (equation
(ca:eq:kinetic-distribution-convention)). -/
def GibbsWeightedDistributionEquationOn (direction : KineticOperatorDirection)
    (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ) (u : Phase d → ℝ)
    (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧
  ∀ φ, IsPhaseTest φ → tsupport φ ⊆ D →
    GibbsWeightedPhaseTestPairing direction D U γ ε u φ = signedRadonPairing σ φ

/-- Gibbs-weighted signed-source subsolution or supersolution on an open phase-space domain. It uses
nonnegative smooth tests, the same operator direction, and the same source pairing as
`GibbsWeightedDistributionEquationOn` (Lemma (ca:lem:weighted-tests)). -/
def GibbsWeightedDistributionInequalityOn (kind : DistributionInequalityKind)
    (direction : KineticOperatorDirection) (D : Set (Phase d)) (U : Pos d → ℝ)
    (γ ε : ℝ) (u : Phase d → ℝ) (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D volume ∧
  ∀ φ, IsPhaseTest φ → tsupport φ ⊆ D → (∀ x, 0 ≤ φ x) →
    kind.Holds (GibbsWeightedPhaseTestPairing direction D U γ ε u φ)
      (signedRadonPairing σ φ)

/-- Time--phase Gibbs-weighted distributional equation with a locally finite Radon source on an open
spacetime domain. The same direction selector and source pairing as in the stationary convention are
used (Lemma (ca:lem:weighted-tests)). -/
def GibbsWeightedParabolicDistributionEquationOn (direction : KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (u : ℝ × Phase d → ℝ) (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D (volume.prod volume) ∧
  ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D →
    GibbsWeightedParabolicTestPairing direction D U γ ε u φ =
      signedRadonPairing σ φ

/-- Gibbs-weighted signed-source subsolution or supersolution on an open spacetime domain, tested
with nonnegative smooth compactly supported functions and the same pairing as the parabolic equality
(Lemma (ca:lem:weighted-tests)). -/
def GibbsWeightedParabolicDistributionInequalityOn
    (kind : DistributionInequalityKind) (direction : KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (u : ℝ × Phase d → ℝ) (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D (volume.prod volume) ∧
  ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D → (∀ z, 0 ≤ φ z) →
    kind.Holds (GibbsWeightedParabolicTestPairing direction D U γ ε u φ)
      (signedRadonPairing σ φ)

/-- Ordinary time--phase distributional companion to `GibbsWeightedParabolicDistributionEquationOn`;
its source pairing is `φ / ρ_ε` and its spatial operator is the Lebesgue formal adjoint selected by
`direction` (Lemma (ca:lem:weighted-tests)). -/
def OrdinaryParabolicDistributionEquationOn (direction : KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (u : ℝ × Phase d → ℝ) (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D (volume.prod volume) ∧
  ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D →
    OrdinaryParabolicTestPairing direction D U γ ε u φ =
      OrdinaryParabolicSourcePairing σ U ε φ

/-- Ordinary signed-source subsolution or supersolution on an open spacetime domain. The inequality
tests and both pairings are the ordinary counterparts of the Gibbs parabolic predicate (Lemma
(ca:lem:weighted-tests)). -/
def OrdinaryParabolicDistributionInequalityOn
    (kind : DistributionInequalityKind) (direction : KineticOperatorDirection)
    (D : Set (ℝ × Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (u : ℝ × Phase d → ℝ) (σ : SignedRadonMeasureOn D) : Prop :=
  IsOpen D ∧ LocallyIntegrableOn u D (volume.prod volume) ∧
  ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D → (∀ z, 0 ≤ φ z) →
    kind.Holds (OrdinaryParabolicTestPairing direction D U γ ε u φ)
      (OrdinaryParabolicSourcePairing σ U ε φ)

/-- The smooth-potential weighted phase test `φ exp(±𝓗ⱼ/ε)` used in the weighted-test approximation
(Lemma (ca:lem:weighted-tests)). The sign is exactly one of `+1` and `-1`. -/
def GibbsWeightedPhaseTest (Uj : Pos d → ℝ) (ε : ℝ) (sign : GibbsTestSign)
    (φ : Phase d → ℝ) (x : Phase d) : ℝ :=
  φ x * Real.exp (sign.exponent * ham Uj x / ε)

/-- The smooth-potential weighted time--phase test `ψ exp(±𝓗ⱼ/ε)` used in the parabolic
weighted-test approximation (Lemma (ca:lem:weighted-tests)). The stationary phase test is the time
slice of this formula; conversely its constant-in-time lift is `GibbsWeightedTest` applied to
`fun z => φ z.2`. -/
def GibbsWeightedTest (Uj : Pos d → ℝ) (ε : ℝ) (sign : GibbsTestSign)
    (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  ψ z * Real.exp (sign.exponent * ham Uj z.2 / ε)

/-- Local weak solution class for the stationary equation `-ℒε T = 1` (equation
(eq:poisson-local-class)). The source requires only the forward operator and the local `L²` momentum
graph condition. -/
def IsLocalPoissonSolution (D : Set (Phase d)) (U : Pos d → ℝ) (γ ε : ℝ)
    (T : Phase d → ℝ) : Prop :=
  MomentumSobolevOn D T ∧
    WeakNegativeGeneratorEquationOn .forward D U γ ε T (fun _ => 1)

/-- The weak flux form of the local kinetic equation with drift and source,
`(∂t+p·∇q)u = γεΔₚu + B·∇ₚu + s` (equation (ca:eq:kinetic-local-equation)). The weak momentum
gradient is the explicit function `G`. -/
def KineticLocalWeakEquation (D : Set (ℝ × Phase d)) (γ ε : ℝ)
    (B : ℝ × Phase d → Pos d) (s u : ℝ × Phase d → ℝ)
    (G : ℝ × Phase d → Pos d) : Prop :=
  HasWeakMomentumGradientSpacetimeOn D u G ∧
  LocallyIntegrableOn (fun z => inner ℝ (B z) (G z)) D volume ∧
  LocallyIntegrableOn s D volume ∧
  ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ D →
    -∫ z in D, u z * kineticTransport φ z ∂volume =
      -γ * ε * ∫ z in D, inner ℝ (G z) (gradP φ z) ∂volume
        + ∫ z in D, (inner ℝ (B z) (G z) + s z) * φ z ∂volume

/-- The kinetic local equation class with a chosen weak momentum-gradient representative (equation
(ca:eq:kinetic-local-equation)). The `L∞` premises are genuine `MemLp` conditions and therefore
carry the required measurability. -/
def IsKineticLocalWeakSolution (D : Set (ℝ × Phase d)) (γ ε : ℝ)
    (B : ℝ × Phase d → Pos d) (s u : ℝ × Phase d → ℝ) : Prop :=
  ∃ G, KineticLocalWeakEquation D γ ε B s u G ∧
    EssentiallyBoundedOn volume D u ∧ MemLp G (2 : ℝ≥0∞) (volume.restrict D) ∧
    EssentiallyBoundedVectorOn volume D B ∧ EssentiallyBoundedOn volume D s

/-- The manuscript cylinder specialization of the local equation. The weak equation and weak
momentum derivative are tested on the open interior, while `u`, its same gradient witness `G`, the
drift `B`, and the source `s` have the source bounds on the half-closed cylinder (equation
(ca:eq:kinetic-local-equation)). -/
def IsKineticCylinderLocalWeakSolution (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × Phase d) (γ ε : ℝ)
    (B : ℝ × Phase d → Pos d) (s u : ℝ × Phase d → ℝ) : Prop :=
  ∃ G, KineticLocalWeakEquation (kineticOpenCylinder r hr z₀) γ ε B s u G ∧
    EssentiallyBoundedOn volume (kineticCylinder r hr z₀) u ∧
    MemLp G (2 : ℝ≥0∞) (volume.restrict (kineticCylinder r hr z₀)) ∧
    EssentiallyBoundedVectorOn volume (kineticCylinder r hr z₀) B ∧
    EssentiallyBoundedOn volume (kineticCylinder r hr z₀) s

/-- The weak regularity flux inequality for a fixed momentum-gradient representative. Tests are
nonnegative smooth compactly supported functions in the open domain (the definition of weak
subsolutions, supersolutions and solutions). -/
def WeakSubsolutionWithGradient (U : Set (ℝ × Phase d))
    (A : (ℝ × Phase d) → Pos d →L[ℝ] Pos d)
    (B : ℝ × Phase d → Pos d) (S : ℝ × Phase d → ℝ)
    (f : ℝ × Phase d → ℝ) (G : ℝ × Phase d → Pos d) : Prop :=
  HasWeakMomentumGradientSpacetimeOn U f G ∧
    ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U → (∀ z, 0 ≤ φ z) →
      -∫ z in U, f z * kineticTransport φ z ∂volume ≤
        -∫ z in U, inner ℝ (A z (G z)) (gradP φ z) ∂volume
          + ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume

/-- A weak subsolution of the regularity equation in flux form. Tests are nonnegative smooth
compactly supported functions in the open domain, and `f ∈ H(U)` is encoded by its weak
momentum-gradient representative (the definition of weak subsolutions, supersolutions and
solutions). The regularity theorem supplies the coefficient measurability, symmetry, and bounds
separately. -/
def IsWeakSubsolution (U : Set (ℝ × Phase d))
    (A : (ℝ × Phase d) → Pos d →L[ℝ] Pos d)
    (B : ℝ × Phase d → Pos d) (S : ℝ × Phase d → ℝ)
    (f : ℝ × Phase d → ℝ) : Prop :=
  ∃ G, WeakSubsolutionWithGradient U A B S f G

/-- The nonnegative zero-source weak subsolution class used by the kinetic local upper bound. Its
flux inequality is on the open cylinder with diffusion `γε • id`; the solution, its gradient, and
drift bounds are on the full source cylinder. The final field records the source admissibility that
every nonnegative level truncation is again a weak subsolution (Lemma
(ca:lem:kinetic-local-estimates)). -/
def IsKineticCylinderUpperBoundSubsolution (r : ℝ) (hr : 0 < r)
    (z₀ : ℝ × Phase d) (γ ε : ℝ)
    (B : ℝ × Phase d → Pos d) (u : ℝ × Phase d → ℝ) : Prop :=
  (∀ᵐ z ∂volume.restrict (kineticCylinder r hr z₀), 0 ≤ u z) ∧
  ∃ G : ℝ × Phase d → Pos d,
    WeakSubsolutionWithGradient (kineticOpenCylinder r hr z₀)
      (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (Pos d)) B (fun _ => 0) u G ∧
    EssentiallyBoundedOn volume (kineticCylinder r hr z₀) u ∧
    MemLp G (2 : ℝ≥0∞) (volume.restrict (kineticCylinder r hr z₀)) ∧
    EssentiallyBoundedVectorOn volume (kineticCylinder r hr z₀) B ∧
    ∀ C : ℝ, 0 ≤ C → ∃ G_C : ℝ × Phase d → Pos d,
      WeakSubsolutionWithGradient (kineticOpenCylinder r hr z₀)
        (fun _ => (γ * ε) • ContinuousLinearMap.id ℝ (Pos d)) B (fun _ => 0)
        (fun z => max (u z - C) 0) G_C ∧
      MemLp G_C (2 : ℝ≥0∞) (volume.restrict (kineticCylinder r hr z₀))

/-- A weak supersolution is the sign-reversed flux inequality for `-f` with source `-S`, as in the
definition of weak subsolutions, supersolutions and solutions. Coefficient assumptions are separate
premises on regularity targets. -/
def IsWeakSupersolution (U : Set (ℝ × Phase d))
    (A : (ℝ × Phase d) → Pos d →L[ℝ] Pos d)
    (B : ℝ × Phase d → Pos d) (S : ℝ × Phase d → ℝ)
    (f : ℝ × Phase d → ℝ) : Prop :=
  ∃ G, HasWeakMomentumGradientSpacetimeOn U f G ∧
    ∀ φ, IsSmoothCompactTimePhaseTest φ → tsupport φ ⊆ U → (∀ z, 0 ≤ φ z) →
      -∫ z in U, f z * kineticTransport φ z ∂volume ≥
        -∫ z in U, inner ℝ (A z (G z)) (gradP φ z) ∂volume
          + ∫ z in U, (inner ℝ (B z) (G z) + S z) * φ z ∂volume

/-- A weak solution is both a weak subsolution and supersolution, following the source definition
the definition of weak subsolutions, supersolutions and solutions. -/
def IsWeakSolution (U : Set (ℝ × Phase d))
    (A : (ℝ × Phase d) → Pos d →L[ℝ] Pos d)
    (B : ℝ × Phase d → Pos d) (S : ℝ × Phase d → ℝ)
    (f : ℝ × Phase d → ℝ) : Prop :=
  IsWeakSubsolution U A B S f ∧ IsWeakSupersolution U A B S f

/-- A test for the finite-strip Cauchy equation: an infinitely smooth compactly supported
time--phase function whose support avoids the terminal time `T` (equation
(ca:eq:kinetic-cauchy-weak)). -/
def IsFiniteStripCauchyTest (T : ℝ) (ψ : ℝ × Phase d → ℝ) : Prop :=
  IsSmoothCompactTimePhaseTest ψ ∧
    Disjoint (tsupport ψ) ({T} ×ˢ (Set.univ : Set (Phase d)))

/-- The weighted weak formulation of the finite-strip kinetic Cauchy problem for the selected
operator direction (equation (ca:eq:kinetic-cauchy-weak)). The forward case pairs with frozen
`adjOp`; the adjoint case pairs with `generator`. -/
def KineticCauchyWeakForm (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  ∀ ψ, IsFiniteStripCauchyTest T ψ →
    ∫ t in Ioo 0 T, ∫ x,
      u t x * (-dT ψ (t, x)
        - gibbsAdjointTestOperator direction U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂gibbs U ε ∂volume =
      ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂gibbs U ε ∂volume
        + ∫ x, f x * ψ (0, x) ∂gibbs U ε

/-- Ordinary Lebesgue finite-strip companion to `KineticCauchyWeakForm`. It uses the same
terminal-avoiding tests, direction selector, absorption, source, and initial trace (Lemma
(ca:lem:weighted-tests); the weak equation with absorbed source ). -/
def OrdinaryKineticCauchyWeakForm (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  ∀ ψ, IsFiniteStripCauchyTest T ψ →
    ∫ t in Ioo 0 T, ∫ x,
      u t x * (-dT ψ (t, x)
        - spacetimeLebesgueAdjointFor direction U γ ε ψ (t, x) + κ x * ψ (t, x))
        ∂volume ∂volume =
      ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂volume ∂volume
        + ∫ x, f x * ψ (0, x) ∂volume

/-- The raw Lions weak identity with the bounded-absorption datum, before imposing boundedness or
constructing a time-continuous representative (the initial-value weak form for L² data). -/
def LionsWeakForm (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  KineticCauchyWeakForm .forward U γ ε T f g κ u

/-- The ordinary Lebesgue version of the raw Lions weak identity (the initial-value weak form for L²
data). -/
def OrdinaryLionsWeakForm (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  OrdinaryKineticCauchyWeakForm .forward U γ ε T f g κ u

/-- The Lions weak identity after absorbing the zero-order term into the source, with `κ=0` and
`g=r` (the weak equation with absorbed source). -/
def LionsWeakFormR (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (u : ℝ → Phase d → ℝ) : Prop :=
  KineticCauchyWeakForm .forward U γ ε T f r (fun _ => 0) u

/-- The ordinary Lebesgue absorbed-source weak identity with `κ=0` and `g=r` (the weak equation with
absorbed source). -/
def OrdinaryLionsWeakFormR (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (u : ℝ → Phase d → ℝ) : Prop :=
  OrdinaryKineticCauchyWeakForm .forward U γ ε T f r (fun _ => 0) u

/-- Lions' weighted momentum graph space `ℍ_T`: the function and its specified distributional
momentum-gradient representative are both `L²` for the exact measure
`(volume.restrict (Ioo 0 T)).prod (gibbs U ε)` (the weighted space step in the proof of the
whole-space weak existence theorem in L²). -/
def KineticCauchyGraphSpace (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  ∃ G : ℝ × Phase d → Pos d,
    MemLp (Function.uncurry u) (2 : ℝ≥0∞)
        ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) ∧
      MemLp G (2 : ℝ≥0∞) ((volume.restrict (Ioo 0 T)).prod (gibbs U ε)) ∧
      HasWeakMomentumGradientSpacetimeOn
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) G

/-- Strong `L²(gibbs U ε)` continuity on the closed time strip, including the actual
square-integrability of every time slice (Lemma (ca:lem:pde-kinetic-evolution)). -/
def KineticL2ContinuousOnStrip (U : Pos d → ℝ) (ε T : ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  (∀ t ∈ Icc 0 T, MemLp (u t) (2 : ℝ≥0∞) (gibbs U ε)) ∧
  ∀ t₀ ∈ Icc 0 T,
    Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂gibbs U ε)
      (𝓝[Icc 0 T] t₀) (𝓝 0)

/-- The bounded finite-strip Cauchy data and nonnegative absorption (equation
(ca:eq:kinetic-cauchy)). `MemLp` supplies almost-everywhere strong measurability; the source does
not require Borel representatives for these data. -/
def IsBoundedKineticCauchyData (T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ) : Prop :=
  EssentiallyBoundedOn volume Set.univ f ∧
    EssentiallyBoundedOn volume (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) g ∧
    EssentiallyBoundedOn volume Set.univ κ ∧
    (∀ᵐ x ∂volume, 0 ≤ κ x)

/-- Boundedness, trace, graph membership, and strong time continuity shared by the comparison
subsolution and supersolution classes (equation (ca:eq:kinetic-cauchy); Lemma
(ca:lem:pde-kinetic-evolution)). -/
def KineticCauchyComparisonAdmissible (U : Pos d → ℝ) (ε T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  0 < T ∧ IsBoundedKineticCauchyData T f g κ ∧
    EssentiallyBoundedOn volume
      (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u) ∧
    KineticCauchyGraphSpace U ε T u ∧ KineticL2ContinuousOnStrip U ε T u ∧
    u 0 =ᵐ[gibbs U ε] f

/-- A weak subsolution on a finite strip, with its initial trace and the distributional inequality
tested by nonnegative smooth functions supported in the open strip. The direction selects the
corresponding weighted formal adjoint (equation (ca:eq:kinetic-cauchy)). -/
def IsKineticCauchySubsolution (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  KineticCauchyComparisonAdmissible U ε T f g κ u ∧
    ∀ ψ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      (∀ z, 0 ≤ ψ z) →
      ∫ t in Ioo 0 T, ∫ x,
        u t x * (-dT ψ (t, x)
          - gibbsAdjointTestOperator direction U γ ε ψ (t, x) + κ x * ψ (t, x))
          ∂gibbs U ε ∂volume ≤
        ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂gibbs U ε ∂volume

/-- A weak supersolution on a finite strip, with its initial trace and the reverse distributional
inequality against nonnegative smooth tests supported in the open strip (equation
(ca:eq:kinetic-cauchy)). -/
def IsKineticCauchySupersolution (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε T : ℝ) (f : Phase d → ℝ)
    (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop :=
  KineticCauchyComparisonAdmissible U ε T f g κ u ∧
    ∀ ψ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) →
      (∀ z, 0 ≤ ψ z) →
      ∫ t in Ioo 0 T, ∫ x,
        u t x * (-dT ψ (t, x)
          - gibbsAdjointTestOperator direction U γ ε ψ (t, x) + κ x * ψ (t, x))
          ∂gibbs U ε ∂volume ≥
        ∫ t in Ioo 0 T, ∫ x, g (t, x) * ψ (t, x) ∂gibbs U ε ∂volume

/-- A finite-strip weak Cauchy solution class, with the corrected smooth compact tests and actual
`L²` membership of every slice, so its squared-difference continuity field is not vacuous (equation
(ca:eq:kinetic-cauchy-weak); Lemma (ca:lem:pde-kinetic-evolution)). -/
structure IsKineticCauchySolution (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε T : ℝ)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (u : ℝ → Phase d → ℝ) : Prop where
  /-- The finite horizon and bounded Cauchy data; the `MemLp` bounds carry a.e. strong measurability
  without requiring Borel representatives (equation (ca:eq:kinetic-cauchy)). -/
  data : 0 < T ∧ IsBoundedKineticCauchyData T f g κ
  /-- The actual solution representative is essentially bounded on the closed time strip; this
  `MemLp` condition supplies almost-everywhere strong measurability without imposing a Borel
  representative (Lemma (ca:lem:pde-kinetic-evolution)). -/
  bounded : EssentiallyBoundedOn volume
    (Icc 0 T ×ˢ (Set.univ : Set (Phase d))) (Function.uncurry u)
  /-- The initial trace agrees with `f` almost everywhere for Gibbs measure (equation
  (ca:eq:kinetic-cauchy-weak)). -/
  initial : u 0 =ᵐ[gibbs U ε] f
  /-- The solution and its distributional momentum gradient belong to the Lions graph space (the
  weighted space step in the proof of the whole-space weak existence theorem in L²). -/
  graph : KineticCauchyGraphSpace U ε T u
  /-- Every closed-strip value belongs to Gibbs `L²`; this prevents the Bochner-integral continuity
  condition from being witnessed by a nonintegrable exceptional slice (Lemma
  (ca:lem:pde-kinetic-evolution)). -/
  slice_L2 : ∀ t ∈ Icc 0 T, MemLp (u t) (2 : ℝ≥0∞) (gibbs U ε)
  /-- The solution has a strongly continuous `L²(μₑ)` time representative on `[0,T]` (Lemma
  (ca:lem:pde-kinetic-evolution)). -/
  cont_L2 : ∀ t₀ ∈ Icc 0 T,
    Tendsto (fun t => ∫ x, (u t x - u t₀ x) ^ 2 ∂gibbs U ε)
      (𝓝[Icc 0 T] t₀) (𝓝 0)
  /-- The finite-strip weighted weak equation, including its initial term (equation
  (ca:eq:kinetic-cauchy-weak)). -/
  weak : KineticCauchyWeakForm direction U γ ε T f g κ u

/-- Killed finite-strip specialization with the source datum `1_{Bᶜ}`, zero source, and absorption
`k 1_B` (equation (eq:ek-killed-evolution); equation (ca:eq:kinetic-cauchy)). -/
def IsFiniteStripKilledSolution (U : Pos d → ℝ) (γ ε T k : ℝ)
    (B : Set (Phase d)) (u : ℝ → Phase d → ℝ) : Prop :=
  IsKineticCauchySolution .forward U γ ε T (Bᶜ.indicator (fun _ => 1)) (fun _ => 0)
    (fun x => k * B.indicator (fun _ => 1) x) u

/-- The kinetic Dirichlet energy for a chosen weak momentum-gradient representative (equation
(ca:eq:kinetic-form)). This real-valued integral is used when `G` is Gibbs `L²`, so `‖G‖²` is
integrable. -/
def kineticEnergy (U : Pos d → ℝ) (γ ε : ℝ) (G : Phase d → Pos d) : ℝ :=
  γ * ε * ∫ x, ‖G x‖ ^ 2 ∂gibbs U ε

/-- The extended nonnegative kinetic energy before finiteness is established (equation
(ca:eq:kinetic-form)). Use this form for estimates that precede the proof that the weak momentum
gradient belongs to Gibbs `L²`. -/
def kineticEnergyENNReal (U : Pos d → ℝ) (γ ε : ℝ)
    (G : Phase d → Pos d) : ℝ≥0∞ :=
  ENNReal.ofReal (γ * ε) * ∫⁻ x, ‖G x‖ₑ ^ 2 ∂gibbs U ε

end GKEK

end
