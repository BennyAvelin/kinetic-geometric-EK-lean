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

/-!
# Kolmogorov group and cylinders

The left group convention, kinetic dilation, and backward cylinders shared by the regularity
and local kinetic-equation statements.
-/

@[expose] public section

open Set

namespace GKEK

variable {d : ℕ}

/-- The Kolmogorov group product on time--phase space, in the source convention
`(t₀,x₀,v₀) ∘ (t,x,v) = (t₀+t,x₀+x+t v₀,v₀+v)` (the kinetic group law and the transport and
Kolmogorov operators). -/
def kolmogorovMul (z₀ z : ℝ × Phase d) : ℝ × Phase d :=
  (z₀.1 + z.1,
    Phase.mk (z₀.2.q + z.2.q + z.1 • z₀.2.p) (z₀.2.p + z.2.p))

/-- The inverse for `kolmogorovMul`, with coordinates `(-t,-x+t v,-v)` (the kinetic group law and
the transport and Kolmogorov operators). -/
def kolmogorovInv (z : ℝ × Phase d) : ℝ × Phase d :=
  (-z.1, Phase.mk (-z.2.q + z.1 • z.2.p) (-z.2.p))

/-- Left translation by a point of time--phase space, using the fixed Kolmogorov group convention
(the kinetic group law and the transport and Kolmogorov operators). -/
def kolmogorovLeftTranslate (z₀ z : ℝ × Phase d) : ℝ × Phase d :=
  kolmogorovMul z₀ z

/-- Kinetic dilation `(t,x,v) ↦ (r²t,r³x,rv)` (the backward kinetic cylinders and their volume). -/
def kineticDilation (r : ℝ) (_hr : 0 < r) (z : ℝ × Phase d) : ℝ × Phase d :=
  (r ^ 2 * z.1, Phase.mk (r ^ 3 • z.2.q) (r • z.2.p))

/-- The backward kinetic cylinder, including its top time face, with the source shear
`x-x₀-(t-t₀)v₀` (the backward kinetic cylinders and their volume; equation
(ca:eq:kinetic-local-equation)). -/
def kineticCylinder (r : ℝ) (_hr : 0 < r) (z₀ : ℝ × Phase d) : Set (ℝ × Phase d) :=
  {z | z₀.1 - r ^ 2 < z.1 ∧ z.1 ≤ z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < r}

/-- The open interior of `kineticCylinder`; the distinction is used when distributional equations
are tested (the local weak space and its top-time convention). -/
def kineticOpenCylinder (r : ℝ) (_hr : 0 < r) (z₀ : ℝ × Phase d) : Set (ℝ × Phase d) :=
  {z | z₀.1 - r ^ 2 < z.1 ∧ z.1 < z₀.1 ∧
    ‖z.2.q - z₀.2.q - (z.1 - z₀.1) • z₀.2.p‖ < r ^ 3 ∧
    ‖z.2.p - z₀.2.p‖ < r}

end GKEK

end
