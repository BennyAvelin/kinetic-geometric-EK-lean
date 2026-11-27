/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import GeometricKineticEK.Helper.Diffusive.CgEqProfileIntegrals

/-! # Product mass for the kinetic Cauchy--Schwarz profile -/

@[expose] public section

namespace GKEK.Internal.Diffusive

open MeasureTheory

/-- A step in the proof of equation (cp:eq:kinetic-cs-norm). The product profile mass factors into
its longitudinal and transverse masses. -/
theorem kineticCsNormProductMass {N : ℕ} (I : Set ℝ)
    (Y : Set (EuclideanSpace ℝ (Fin N))) (g : ℝ → ℝ)
    (G : EuclideanSpace ℝ (Fin N) → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hI : 0 < profileIntegral g I ε)
    (hY : 0 < transverseProfileIntegral G Y ε) :
    (∫ c in I ×ˢ Y, Real.exp (-(g c.1 + G c.2) / ε)) =
      profileIntegral g I ε * transverseProfileIntegral G Y ε := by
  let f : ℝ → ℝ := fun s => Real.exp (-g s / ε)
  let h : EuclideanSpace ℝ (Fin N) → ℝ := fun y => Real.exp (-G y / ε)
  have hf : Integrable f (volume.restrict I) := by
    apply Integrable.of_integral_ne_zero
    change profileIntegral g I ε ≠ 0
    exact ne_of_gt hI
  have hG : Integrable h (volume.restrict Y) := by
    apply Integrable.of_integral_ne_zero
    change transverseProfileIntegral G Y ε ≠ 0
    exact ne_of_gt hY
  have hprod : Integrable (fun c : ℝ × EuclideanSpace ℝ (Fin N) => f c.1 * h c.2)
      ((volume.restrict I).prod (volume.restrict Y)) := hf.mul_prod hG
  have hfactor (c : ℝ × EuclideanSpace ℝ (Fin N)) :
      Real.exp (-(g c.1 + G c.2) / ε) = f c.1 * h c.2 := by
    dsimp [f, h]
    rw [show -(g c.1 + G c.2) / ε = -g c.1 / ε + -G c.2 / ε by
      field_simp [ne_of_gt hε]
      ring,
      Real.exp_add]
  calc
    (∫ c in I ×ˢ Y, Real.exp (-(g c.1 + G c.2) / ε)) =
        ∫ c in I ×ˢ Y, f c.1 * h c.2 := by
      apply integral_congr_ae
      exact ae_of_all _ hfactor
    _ = ∫ c in I ×ˢ Y, f c.1 * h c.2 ∂(volume.prod volume) := by
      rw [Measure.volume_eq_prod]
    _ = ∫ c, f c.1 * h c.2 ∂((volume.restrict I).prod (volume.restrict Y)) := by
      rw [← Measure.prod_restrict (μ := volume) (ν := volume)]
    _ = (∫ s, f s ∂(volume.restrict I)) * ∫ y, h y ∂(volume.restrict Y) := by
      rw [integral_prod _ hprod]
      simp only [integral_const_mul, integral_mul_const]
    _ = profileIntegral g I ε * transverseProfileIntegral G Y ε := by
      rfl

end GKEK.Internal.Diffusive
