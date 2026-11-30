/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.oscRemainder
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundRemainderBounds
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundLocalLipschitz
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundWeightedDivergence
public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundFactorization

/-!
# Provider for the frozen anchor `GKEK.value_bound_not_sufficient`

The provider proves `GKEK.Internal.value_bound_not_sufficient` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/value_bound_not_sufficient.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian

set_option linter.style.longLine false

namespace GKEK.Internal

/-- Section (sec:ek-examples). The oscillatory remainder obeys the value bound and is locally
Lipschitz, while its normalized derivative defect diverges for every admissible transverse Gibbs
profile and scale. -/
theorem value_bound_not_sufficient :
    LocallyLipschitz oscRemainder ∧ (∀ s, |oscRemainder s| ≤ (s ^ 2) ^ 2 / 4) ∧
    ∀ (N : ℕ) (Y : Set (EuclideanSpace ℝ (Fin N))) (G : EuclideanSpace ℝ (Fin N) → ℝ),
      MeasurableSet Y → Measurable G →
      (∀ ε > 0, 0 < ∫ y in Y, Real.exp (-G y / ε) ∧
        IntegrableOn (fun y => Real.exp (-G y / ε)) Y) →
      ∀ δ : ℝ → ℝ, (∀ ε > 0, 0 < δ ε) → Tendsto δ (𝓝[>] 0) (𝓝 0) →
        Tendsto (fun ε => δ ε / (ε * Real.log (1 / ε))) (𝓝[>] 0) atTop →
        Tendsto (fun ε =>
            (∫ c in ({s : ℝ | s ^ 2 < 2 * δ ε} ×ˢ Y),
              Real.exp (-(G c.2 + oscRemainder c.1) / ε) * |deriv oscRemainder c.1|) /
            (ε * ∫ y in Y, Real.exp (-G y / ε)))
          (𝓝[>] 0) atTop := by
  refine ⟨GKEK.Internal.Examples.Defect.local_lipschitz, ?_, ?_⟩
  · intro s
    simpa only [GKEK.Internal.Examples.Defect.valueBoundG] using
      (GKEK.Internal.Examples.Defect.remainder_bounds).1 s
  · intro N Y G hY hG hZ δ hδpos hδzero hδratio
    obtain ⟨_, _, hdiv⟩ := GKEK.Internal.Examples.Defect.weighted_divergence
    have hscalar := hdiv δ hδpos hδzero hδratio
    have hlimit : Tendsto (fun ε : ℝ =>
        (∫ s in {s | GKEK.Internal.Examples.Defect.valueBoundG s < 2 * δ ε},
          Real.exp (-GKEK.oscRemainder s / ε) *
            |deriv GKEK.oscRemainder s|) / ε)
        (𝓝[>] 0) atTop := hscalar.2
    apply hlimit.congr'
    filter_upwards [eventually_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := by simpa using hε
    have hδ : 0 < δ ε := hδpos ε hε
    have hfact := GKEK.Internal.Examples.Defect.factorization N Y G hY hG hZ ε (δ ε) hε hδ
    have hZpos : 0 < ∫ y in Y, Real.exp (-G y / ε) := (hZ ε hε).1
    have hεne : ε ≠ 0 := ne_of_gt hε
    have hZne : (∫ y in Y, Real.exp (-G y / ε)) ≠ 0 := ne_of_gt hZpos
    have hset : {s : ℝ | s ^ 2 < 2 * δ ε} =
        {s | GKEK.Internal.Examples.Defect.valueBoundG s < 2 * δ ε} := by
      ext s
      simp [GKEK.Internal.Examples.Defect.valueBoundG]
    calc
      (∫ s in {s | GKEK.Internal.Examples.Defect.valueBoundG s < 2 * δ ε},
          Real.exp (-GKEK.oscRemainder s / ε) *
            |deriv GKEK.oscRemainder s|) / ε =
        ((∫ y in Y, Real.exp (-G y / ε)) *
          (∫ s in {s | GKEK.Internal.Examples.Defect.valueBoundG s < 2 * δ ε},
            Real.exp (-GKEK.oscRemainder s / ε) *
              |deriv GKEK.oscRemainder s|)) /
          (ε * ∫ y in Y, Real.exp (-G y / ε)) := by
            apply (div_eq_div_iff hεne (mul_ne_zero hεne hZne)).2
            ring
      _ = (∫ c in ({s | GKEK.Internal.Examples.Defect.valueBoundG s < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + GKEK.oscRemainder c.1) / ε) *
              |deriv GKEK.oscRemainder c.1|) /
          (ε * ∫ y in Y, Real.exp (-G y / ε)) := by rw [← hfact]
      _ = (∫ c in ({s : ℝ | s ^ 2 < 2 * δ ε} ×ˢ Y),
            Real.exp (-(G c.2 + GKEK.oscRemainder c.1) / ε) *
              |deriv GKEK.oscRemainder c.1|) /
          (ε * ∫ y in Y, Real.exp (-G y / ε)) := by rw [← hset]

end GKEK.Internal

end
