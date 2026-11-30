/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Defect.SecEkExamplesValueBoundLongitudinalIntegrability
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Factorization of the defect integral
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace GKEK.Internal.Examples.Defect

/-- Section (sec:ek-examples). The transverse Gibbs integral factors from the longitudinal defect
integral. -/
theorem factorization (N : ℕ) (Y : Set (EuclideanSpace ℝ (Fin N)))
    (G : EuclideanSpace ℝ (Fin N) → ℝ) (hY : MeasurableSet Y) (hG : Measurable G)
    (hZ : ∀ ε : ℝ, 0 < ε → 0 < (∫ y in Y, Real.exp (-G y / ε)) ∧
      IntegrableOn (fun y => Real.exp (-G y / ε)) Y)
    (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    (∫ c in ({s | valueBoundG s < 2 * δ} ×ˢ Y),
      Real.exp (-(G c.2 + GKEK.oscRemainder c.1) / ε) *
        |deriv GKEK.oscRemainder c.1|) =
      (∫ y in Y, Real.exp (-G y / ε)) *
        (∫ s in {s | valueBoundG s < 2 * δ},
          Real.exp (-GKEK.oscRemainder s / ε) *
            |deriv GKEK.oscRemainder s|) := by
  let A : Set ℝ := {s | valueBoundG s < 2 * δ}
  let f : ℝ → ℝ := fun s =>
    Real.exp (-GKEK.oscRemainder s / ε) * |deriv GKEK.oscRemainder s|
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun y => Real.exp (-G y / ε)
  have hgm : Measurable g := by
    dsimp [g]
    exact Real.continuous_exp.measurable.comp (hG.neg.div_const ε)
  have htrans : Integrable g (volume.restrict Y) := by
    refine ⟨hgm.aestronglyMeasurable, ?_⟩
    exact (hZ ε hε).2.2
  have hlong : Integrable f (volume.restrict A) := by
    simpa [f, A, IntegrableOn] using
      (longitudinal_integrability.2.2 ε δ hε hδ).2
  have hA : MeasurableSet A := by
    change MeasurableSet {s : ℝ | s ^ 2 < 2 * δ}
    exact (isOpen_lt (continuous_id.pow 2) continuous_const).measurableSet
  have hAY : MeasurableSet (A ×ˢ Y) := hA.prod hY
  have hprod : Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin N) => f c.1 * g c.2)
      ((volume.restrict A).prod (volume.restrict Y)) := hlong.mul_prod htrans
  have hpoint (c : ℝ × EuclideanSpace ℝ (Fin N)) :
      Real.exp (-(G c.2 + GKEK.oscRemainder c.1) / ε) *
          |deriv GKEK.oscRemainder c.1| = f c.1 * g c.2 := by
    dsimp [f, g]
    rw [show -(G c.2 + GKEK.oscRemainder c.1) / ε =
      (-G c.2 / ε) + (-GKEK.oscRemainder c.1 / ε) by ring, Real.exp_add]
    ring
  calc
    (∫ c in (A ×ˢ Y),
        Real.exp (-(G c.2 + GKEK.oscRemainder c.1) / ε) *
          |deriv GKEK.oscRemainder c.1|) =
        ∫ c, f c.1 * g c.2 ∂((volume.restrict A).prod (volume.restrict Y)) := by
      calc
        (∫ c in (A ×ˢ Y),
            Real.exp (-(G c.2 + GKEK.oscRemainder c.1) / ε) *
              |deriv GKEK.oscRemainder c.1|) =
            ∫ c in (A ×ˢ Y), f c.1 * g c.2 := by
              apply setIntegral_congr_fun hAY
              intro c hc
              exact hpoint c
        _ = ∫ c, f c.1 * g c.2 ∂((volume.restrict A).prod (volume.restrict Y)) := by
          rw [Measure.volume_eq_prod ℝ (EuclideanSpace ℝ (Fin N)), ← Measure.prod_restrict]
    _ = (∫ s, f s ∂(volume.restrict A)) *
          (∫ y, g y ∂(volume.restrict Y)) := by
      rw [integral_prod _ hprod]
      simp only [integral_const_mul, integral_mul_const]
    _ = (∫ y in Y, Real.exp (-G y / ε)) *
          (∫ s in A, Real.exp (-GKEK.oscRemainder s / ε) *
            |deriv GKEK.oscRemainder s|) := by
      simp only [f, g]
      ring

end GKEK.Internal.Examples.Defect

end
