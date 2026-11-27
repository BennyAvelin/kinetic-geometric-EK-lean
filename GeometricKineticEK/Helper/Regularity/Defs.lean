/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Foundations.WeakSolutions

/-!
# Shared definitions for kinetic regularity

The coefficient class and retarded Kolmogorov kernel are used throughout the local regularity theory
for kinetic Fokker–Planck equations. -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace GKEK.Internal.Regularity

variable {d : ℕ}

/-- The measurable kinetic coefficient class with ellipticity constants `λ` and `Λ` (the coefficient
bounds for kinetic Fokker–Planck equations). The matrix field is self-adjoint and uniformly elliptic
almost everywhere; the drift is essentially bounded by `Λ`, and the source belongs to global `L∞`.
-/
def CoefficientClass (lam Λ : ℝ)
    (A : ℝ × Phase d → Pos d →L[ℝ] Pos d)
    (B : ℝ × Phase d → Pos d) (S : ℝ × Phase d → ℝ) : Prop :=
  0 < lam ∧ lam ≤ Λ ∧ Measurable A ∧ Measurable B ∧ Measurable S ∧
    (∀ᵐ z ∂volume,
      (∀ ξ η, inner ℝ (A z ξ) η = inner ℝ ξ (A z η)) ∧
      (∀ ξ, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A z ξ) ξ ∧
        inner ℝ (A z ξ) ξ ≤ Λ * ‖ξ‖ ^ 2) ∧
      ‖B z‖ ≤ Λ) ∧
    GKEK.EssentiallyBoundedOn volume Set.univ S

/-- The retarded fundamental solution of the Kolmogorov operator (the retarded Kolmogorov kernel).
Here the phase coordinates are `(x,v)`, and the kernel is zero for nonpositive time. -/
def retardedKernel (t : ℝ) (x : Phase d) : ℝ :=
  if 0 < t then
    Real.rpow (3 / (4 * Real.pi ^ 2 * t ^ 4)) ((d : ℝ) / 2) *
      Real.exp (-(3 * ‖x.q - (t / 2) • x.p‖ ^ 2 / t ^ 3 +
        ‖x.p‖ ^ 2 / (4 * t)))
  else 0

/-- The group convolution on functions and measures: the function form of the Kolmogorov group
convolution (the group convolution on functions and measures). The integrability evidence is an
explicit argument so the Bochner integral is read only on the source's domain where it is defined.
-/
def groupConvolution (k h : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (_hInt : Integrable
      (fun z' => k (kolmogorovMul (kolmogorovInv z') z) * h z') volume) : ℝ :=
  ∫ z', k (kolmogorovMul (kolmogorovInv z') z) * h z' ∂volume

/-- The measure-pairing form of `groupConvolution`, for a locally finite or finite measure datum
(the group convolution on functions and measures). The displayed integral is used only with its
integrability evidence. -/
def groupConvolutionMeasure (k : ℝ × Phase d → ℝ)
    (m : Measure (ℝ × Phase d)) (z : ℝ × Phase d)
    (_hInt : Integrable (fun z' => k (kolmogorovMul (kolmogorovInv z') z)) m) : ℝ :=
  ∫ z', k (kolmogorovMul (kolmogorovInv z') z) ∂m

/-- The source equation `T f = divᵥ(A ∇ᵥ f) + B · ∇ᵥ f + S`, interpreted distributionally by its
tested flux identity (the kinetic Fokker–Planck equation with rough coefficients and its
distributional subsolution inequality). The coefficient bounds and the later local weak-solution
class are separate definitions, so neither is bundled into this equation. Each displayed pairing is
required to be Bochner integrable before the equality is asserted. -/
def KineticEquation (A : ℝ × Phase d → Pos d →L[ℝ] Pos d)
    (B : ℝ × Phase d → Pos d) (S f : ℝ × Phase d → ℝ) : Prop :=
  ∃ G, HasWeakMomentumGradientSpacetimeOn Set.univ f G ∧
    ∀ φ, IsSmoothCompactTimePhaseTest φ →
      Integrable (fun z => f z * (-kineticTransport φ z)) volume ∧
      Integrable (fun z => inner ℝ (A z (G z)) (gradP φ z)) volume ∧
      Integrable (fun z => (inner ℝ (B z) (G z) + S z) * φ z) volume ∧
      ∫ z, f z * (-kineticTransport φ z) ∂volume =
        -∫ z, inner ℝ (A z (G z)) (gradP φ z) ∂volume +
          ∫ z, (inner ℝ (B z) (G z) + S z) * φ z ∂volume

/-- The whole-space forced Kolmogorov equation: the tested whole-space distributional equation
`K f = divᵥ F₁ + F₂ − m` (the whole-space forced Kolmogorov equation). The source data are
integrable and compactly supported, and the positive source measure is finite and compactly
supported. Representation targets take this predicate as an input; compact support alone does not
imply the equation. -/
def WholeSpaceForcedEquation (f : ℝ × Phase d → ℝ)
    (F₁ : ℝ × Phase d → Pos d) (F₂ : ℝ × Phase d → ℝ)
    (m : Measure (ℝ × Phase d))
    (_hf : Integrable f) (_hF₁ : Integrable F₁) (_hF₂ : Integrable F₂)
    (_hcf : HasCompactSupport f) (_hcF₁ : HasCompactSupport F₁)
    (_hcF₂ : HasCompactSupport F₂) [IsFiniteMeasure m]
    (_hcm : IsCompact m.support) : Prop :=
  ∀ φ, IsSmoothCompactTimePhaseTest φ →
    ∫ z, f z * (-kineticTransport φ z - lapP φ z) ∂volume =
      -∫ z, inner ℝ (F₁ z) (gradP φ z) ∂volume +
        ∫ z, F₂ z * φ z ∂volume - ∫ z, φ z ∂m

/-- The covering cylinder centered at `z` used by the Vitali and De Giorgi arguments (the kinetic
covering lemma). It is the source cylinder of radius `2s` whose center is shifted forward by `2s²`
along the center velocity axis. -/
def coveringCylinder (s : ℝ) (hs : 0 < s) (z : ℝ × Phase d) :
    Set (ℝ × Phase d) :=
  GKEK.kineticCylinder (2 * s) (by positivity)
    (GKEK.kolmogorovMul z (2 * s ^ 2, Phase.mk 0 0))

end GKEK.Internal.Regularity

end
