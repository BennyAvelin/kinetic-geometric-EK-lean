/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
import GeometricKineticEK.Frozen.Thm.ek_cusp
import GeometricKineticEK.Frozen.Thm.ek_diffusive
import GeometricKineticEK.Frozen.Thm.penalized_exists
import GeometricKineticEK.Frozen.Thm.ek_separable
import GeometricKineticEK.Frozen.Thm.ek_cusp_quadratic
import GeometricKineticEK.Frozen.Thm.example_cusp_1d
import GeometricKineticEK.Frozen.Thm.defect_of_powers
import GeometricKineticEK.Frozen.Thm.defect_of_powers_exponent_iff
import GeometricKineticEK.Frozen.Thm.value_bound_not_sufficient
import GeometricKineticEK.Frozen.Thm.quadratic_saddle_det
import GeometricKineticEK.Frozen.Thm.ek_quadratic_saddle
import GeometricKineticEK.Frozen.Thm.morse_double_well_global
import GeometricKineticEK.Frozen.Thm.kramers_formula
import GeometricKineticEK.Frozen.Thm.ek_power_saddle
import GeometricKineticEK.Frozen.Thm.ek_quartic_saddle
import GeometricKineticEK.Frozen.Thm.example_global_corner
import GeometricKineticEK.Frozen.Thm.ek_cusp_quadratic_well
import GeometricKineticEK.Frozen.Thm.ek_separable_quadratic_well
import GeometricKineticEK.Frozen.Thm.ek_diffusive_quadratic_well
import GeometricKineticEK.Frozen.Thm.ek_cusp_power_well
import GeometricKineticEK.Frozen.Thm.ek_separable_power_well
import GeometricKineticEK.Frozen.Thm.ek_diffusive_power_well

/-!
# Axiom dependencies of the main results

Elaborating this file prints the axiom dependencies of the 22 frozen theorems. The only permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. The output has the form

```
'<name>' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Run it with `lake env lean GeometricKineticEKAudit/AxiomsAudit.lean` after `lake build`.
-/

#print axioms GKEK.ek_cusp
#print axioms GKEK.ek_diffusive
#print axioms GKEK.penalized_exists
#print axioms GKEK.ek_separable
#print axioms GKEK.ek_cusp_quadratic
#print axioms GKEK.example_cusp_1d
#print axioms GKEK.defect_of_powers
#print axioms GKEK.defect_of_powers_exponent_iff
#print axioms GKEK.value_bound_not_sufficient
#print axioms GKEK.quadratic_saddle_det
#print axioms GKEK.ek_quadratic_saddle
#print axioms GKEK.morse_double_well_global
#print axioms GKEK.kramers_formula
#print axioms GKEK.ek_power_saddle
#print axioms GKEK.ek_quartic_saddle
#print axioms GKEK.example_global_corner
#print axioms GKEK.ek_cusp_quadratic_well
#print axioms GKEK.ek_separable_quadratic_well
#print axioms GKEK.ek_diffusive_quadratic_well
#print axioms GKEK.ek_cusp_power_well
#print axioms GKEK.ek_separable_power_well
#print axioms GKEK.ek_diffusive_power_well
