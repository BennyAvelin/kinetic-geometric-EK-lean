/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Thm.ek_cusp

/-!
# Comparator solution: the Eyring–Kramers formula at a cusp saddle

The frozen anchor `GeometricKineticEK.Frozen.Thm.ek_cusp` proves `GKEK.ek_cusp` with the statement
of `GeometricKineticEKAudit/Challenge/EkCusp.lean`; importing it puts that theorem, with its proof
from the library, into this environment. Comparator checks that the two statements and their whole
dependency closures agree, that the proof uses only the permitted axioms, and that the kernels
accept it.
-/
