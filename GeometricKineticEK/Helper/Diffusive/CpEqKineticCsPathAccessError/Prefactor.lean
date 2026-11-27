/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Diffusive.Defs

/-!
# Prefactor identity for the path-access error

Helper a step in the proof of equation (cp:eq:kinetic-cs-path-access-error): the scalar identity
that rewrites the product of the explicit prefactor `ε a e^{-H_*/ε} / L_ε` with the pointwise bounds
of the derivative, the weight and the access energy as `Q_ε e^{-bδ/(4ε)} √(K_ε c_ε)`. -/

@[expose] public section

namespace GKEK.Internal.Diffusive

private lemma kineticCsPathAccessPrefactor_expCombine (ε δ Hstar b : ℝ) :
    Real.exp (-Hstar / ε) * Real.exp (b * δ / (4 * ε)) *
        Real.exp ((Hstar - b * δ) / (2 * ε)) =
      Real.exp (-Hstar / (2 * ε)) * Real.exp (-b * δ / (4 * ε)) := by
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1
  by_cases hε : ε = 0
  · simp [hε]
  · field_simp
    ring

private lemma kineticCsPathAccessPrefactor_sqrtModelCapacity {ε a Hstar Z J : ℝ} (hε : 0 < ε)
    (ha : 0 < a) :
    Real.sqrt (modelCapacity ε a Hstar Z J) =
      Real.sqrt ε * Real.sqrt a * Real.exp (-Hstar / (2 * ε)) * Real.sqrt (Z / J) := by
  have hnn : 0 ≤ ε * a * Real.exp (-Hstar / ε) := by positivity
  have hmul : modelCapacity ε a Hstar Z J = (ε * a * Real.exp (-Hstar / ε)) * (Z / J) := by
    unfold modelCapacity
    ring
  rw [hmul, Real.sqrt_mul hnn, Real.sqrt_mul (by positivity), Real.sqrt_mul hε.le,
    ← Real.exp_half]
  congr 3
  ring

private lemma kineticCsPathAccessPrefactor_epsRoot {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    ε * a * ε ^ (-(1 / 2 : ℝ)) = Real.sqrt ε * Real.sqrt a * Real.sqrt a := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hεsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hasq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]
  field_simp
  nlinarith [hεsq, hasq]

-- `hδ` and `hL` are part of the frozen target signature; the identity holds with Lean's total
-- division, so the proof does not need them.
set_option linter.unusedVariables false in
/-- The scalar prefactor identity of equation (cp:eq:kinetic-cs-path-access-error): the explicit
prefactor `ε a e^{-H_*/ε}/L`, multiplied by the derivative, weight and access-energy bounds, equals
`Q e^{-bδ/(4ε)} √(K c)` with `K` the model capacity. -/
theorem kineticCsPathAccessPrefactor
    (ε δ L J Z a Hstar c V Cderiv Cacc N b : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hL : 0 < L)
    (hJ : 0 < J) (hZ : 0 < Z) (ha : 0 < a) :
    (ε * a * Real.exp (-Hstar / ε) / L) *
        (Cderiv / δ * Real.exp (b * δ / (4 * ε)) * Real.sqrt V *
          (Cacc * δ ^ (-N) * ε ^ (-(1 / 2 : ℝ)) * Real.exp ((Hstar - b * δ) / (2 * ε)) *
            Real.sqrt c)) =
      ((Cderiv * Cacc * Real.sqrt (a * V)) * Real.sqrt (J / Z) * δ ^ (-N) / L / δ) *
        Real.exp (-b * δ / (4 * ε)) * Real.sqrt (modelCapacity ε a Hstar Z J * c) := by
  have hKnn : 0 ≤ modelCapacity ε a Hstar Z J := by
    unfold modelCapacity
    positivity
  have hsq : Real.sqrt (J / Z) * Real.sqrt (Z / J) = 1 := by
    rw [← Real.sqrt_mul (div_pos hJ hZ).le, div_mul_div_comm, mul_comm J Z,
      div_self (mul_pos hZ hJ).ne', Real.sqrt_one]
  have hexp := kineticCsPathAccessPrefactor_expCombine ε δ Hstar b
  have hroot := kineticCsPathAccessPrefactor_epsRoot hε ha
  rw [Real.sqrt_mul hKnn, kineticCsPathAccessPrefactor_sqrtModelCapacity hε ha,
    Real.sqrt_mul ha.le]
  have hmid :
      (ε * a * Real.exp (-Hstar / ε) / L) *
        (Cderiv / δ * Real.exp (b * δ / (4 * ε)) * Real.sqrt V *
          (Cacc * δ ^ (-N) * ε ^ (-(1 / 2 : ℝ)) * Real.exp ((Hstar - b * δ) / (2 * ε)) *
            Real.sqrt c)) =
      (ε * a * ε ^ (-(1 / 2 : ℝ))) *
        (Real.exp (-Hstar / ε) * Real.exp (b * δ / (4 * ε)) *
          Real.exp ((Hstar - b * δ) / (2 * ε))) *
        (Cderiv * Cacc * Real.sqrt V * Real.sqrt c * δ ^ (-N) / L / δ) := by
    ring
  rw [hmid, hroot, hexp]
  linear_combination
    (-(Real.sqrt ε * Real.sqrt a * Real.sqrt a *
      (Real.exp (-Hstar / (2 * ε)) * Real.exp (-b * δ / (4 * ε))) *
      (Cderiv * Cacc * Real.sqrt V * Real.sqrt c * δ ^ (-N) / L / δ))) * hsq

end GKEK.Internal.Diffusive
