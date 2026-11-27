/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
import GeometricKineticEK.Frozen.Thm.ek_cusp
import GeometricKineticEK.Frozen.Thm.ek_diffusive
import GeometricKineticEK.Frozen.Thm.penalized_exists

/-!
# Axiom dependencies of the main results

Elaborating this file prints the axiom dependencies of the three main theorems. Each must report
exactly the three standard axioms of Mathlib:

```
'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Run it with `lake env lean GeometricKineticEKAudit/AxiomsAudit.lean` after `lake build`.
-/

#print axioms GKEK.ek_cusp
#print axioms GKEK.ek_diffusive
#print axioms GKEK.penalized_exists
