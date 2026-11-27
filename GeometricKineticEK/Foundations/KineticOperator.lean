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
public import GeometricKineticEK.Frozen.Defs.Phase_q
public import GeometricKineticEK.Frozen.Defs.Phase_p
public import GeometricKineticEK.Frozen.Defs.ham
public import GeometricKineticEK.Frozen.Defs.dT
public import GeometricKineticEK.Frozen.Defs.gradQ
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.lapP
public import GeometricKineticEK.Frozen.Defs.adjOp

/-!
# Shared kinetic differential operators

The generator, transport field, and Lebesgue formal adjoint used by the Cauchy, Wells, and
regularity areas.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Laplacian

namespace GKEK

variable {d : ℕ}

/-- Selects the forward kinetic generator or its formal Gibbs adjoint (equation
(ca:eq:kinetic-adjoint)). -/
inductive KineticOperatorDirection where
  | forward
  | adjoint
  deriving DecidableEq, Repr

/-- The kinetic generator `ℒε = p·∇q − (∇U+γp)·∇p + γεΔp` (equation (eq:generator)). The
representative `gradient U` is the one used by the frozen Gibbs adjoint. -/
def generator (U : Pos d → ℝ) (γ ε : ℝ) (ψ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) : ℝ :=
  inner ℝ z.2.p (gradQ ψ z)
    - inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP ψ z)
    + γ * ε * lapP ψ z

/-- The Kolmogorov transport field `∂t + p·∇q` in time--phase coordinates (the kinetic group law and
the transport and Kolmogorov operators). -/
def kineticTransport (ψ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  dT ψ z + inner ℝ z.2.p (gradQ ψ z)

/-- The Hamiltonian cutoff `χ_R(x) = χ₀(ℋ(x)/R)` with its profile explicit (equation
(ca:eq:kinetic-cutoff-approximation)). Use with the smoothed potential `U_j` to obtain the smooth
compactly supported approximants `χ_{R,j}`. -/
def hamiltonianCutoff (χ₀ : ℝ → ℝ) (U : Pos d → ℝ) (R : ℝ) (x : Phase d) : ℝ :=
  χ₀ (ham U x / R)

/-- The common limiting value of the generator and its Gibbs adjoint on the Hamiltonian cutoff, at
`s = ℋ(x)/R` (equation (ca:eq:kinetic-cauchy-cutoff)). The profile is explicit because the Cauchy,
Capacity, and Cusp arguments share this value. -/
def hamiltonianCutoffLimitOperatorValue (χ₀ : ℝ → ℝ) (U : Pos d → ℝ)
    (γ ε R : ℝ) (x : Phase d) : ℝ :=
  let s := ham U x / R
  γ * deriv χ₀ s * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R
    + γ * ε * deriv (deriv χ₀) s * ‖x.p‖ ^ 2 / R ^ 2

/-- The symmetric friction matrix field `S_γ(q,p) = (0, γp)` from equation (eq:ek-matrices).
Consumers also import the frozen current matrix `Mγ` from `GeometricKineticEK.Frozen.Defs.Mgamma`;
this is the shared spelling of the other matrix field. -/
def Sγ (γ : ℝ) (x : Phase d) : Phase d := Phase.mk 0 (γ • x.p)

/-- The formal adjoint of the spatial generator with respect to Lebesgue measure. Its `γ d ψ` term
is the momentum divergence of `γp`; it is used to state ordinary distributional equations (equation
(eq:poisson-local-class)). -/
def spatialLebesgueAdjoint (U : Pos d → ℝ) (γ ε : ℝ)
    (φ : Phase d → ℝ) (x : Phase d) : ℝ :=
  -inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))
    + inner ℝ (gradient U x.q + γ • x.p)
        (gradP (fun z => φ z.2) (0, x))
    + γ * (d : ℝ) * φ x
    + γ * ε * lapP (fun z => φ z.2) (0, x)

/-- The formal adjoint with respect to Lebesgue measure of the frozen Gibbs-adjoint operator `adjOp`
(equation (ca:eq:kinetic-adjoint)). -/
def spatialLebesgueAdjointOfAdjOp (U : Pos d → ℝ) (γ ε : ℝ)
    (φ : Phase d → ℝ) (x : Phase d) : ℝ :=
  inner ℝ x.p (gradQ (fun z => φ z.2) (0, x))
    - inner ℝ (gradient U x.q - γ • x.p)
        (gradP (fun z => φ z.2) (0, x))
    + γ * (d : ℝ) * φ x
    + γ * ε * lapP (fun z => φ z.2) (0, x)

/-- The operator paired against a test in the Gibbs-weighted distribution convention. The forward
equation uses the frozen Gibbs adjoint, and the adjoint equation uses the generator (equation
(ca:eq:kinetic-distribution-convention)). -/
def gibbsAdjointTestOperator (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) : ℝ :=
  match direction with
  | .forward => adjOp U γ ε φ z
  | .adjoint => generator U γ ε φ z

/-- The Lebesgue formal adjoint corresponding to `gibbsAdjointTestOperator`: the forward equation
selects the formal adjoint of the generator, and the adjoint equation selects the formal adjoint of
`adjOp` (Lemma (ca:lem:weighted-tests)). -/
def spatialLebesgueAdjointFor (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ) (x : Phase d) : ℝ :=
  match direction with
  | .forward => spatialLebesgueAdjoint U γ ε φ x
  | .adjoint => spatialLebesgueAdjointOfAdjOp U γ ε φ x

/-- Time--phase version of `spatialLebesgueAdjointFor`, evaluated at the same time as the test. It
is used by ordinary parabolic distribution pairings (Lemma (ca:lem:weighted-tests)). -/
def spacetimeLebesgueAdjointFor (direction : KineticOperatorDirection)
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : ℝ × Phase d → ℝ)
    (z : ℝ × Phase d) : ℝ :=
  match direction with
  | .forward =>
      -inner ℝ z.2.p (gradQ φ z)
        + inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z)
        + γ * (d : ℝ) * φ z + γ * ε * lapP φ z
  | .adjoint =>
      inner ℝ z.2.p (gradQ φ z)
        - inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z)
        + γ * (d : ℝ) * φ z + γ * ε * lapP φ z

/-- Momentum reflection `(q,p) ↦ (q,-p)` used to transfer the forward equation to its adjoint
(equation (ca:eq:kinetic-adjoint)). -/
def momentumReflection (x : Phase d) : Phase d := Phase.mk x.q (-x.p)

end GKEK

end
