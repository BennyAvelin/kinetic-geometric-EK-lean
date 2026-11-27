/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.ek_diffusive

/-!
# Comparator solution: the Eyring–Kramers formula at a diffusive saddle

The frozen anchor `GeometricKineticEK.Frozen.Thm.ek_diffusive` proves `GKEK.ek_diffusive` with the
statement of `GeometricKineticEKAudit/Challenge/EkDiffusive.lean`; importing it puts that theorem,
with its proof from the library, into this environment. Comparator checks that the two statements
and their whole dependency closures agree, that the proof uses only the permitted axioms, and that
the kernels accept it.
-/
