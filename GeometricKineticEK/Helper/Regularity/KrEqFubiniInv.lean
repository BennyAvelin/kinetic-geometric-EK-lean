/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.KrLemGroupJacobians

import Mathlib.MeasureTheory.Function.Jacobian

/-! # Invariance of the kernel integrals under the Kolmogorov group law -/

@[expose] public section

open MeasureTheory
open scoped ENNReal ContDiff

namespace GKEK.Internal.Regularity

private instance fubiniInvMeasureIsAddHaarMeasure {d : ℕ} :
    Measure.IsAddHaarMeasure (volume : Measure (ℝ × GKEK.Phase d)) := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private theorem fubiniInv_lintegral_comp_of_jacobian {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d)
    (hfbij : Function.Bijective f)
    (hfsmooth : ContDiff ℝ ∞ f)
    (hfdet : ∀ x, |LinearMap.det (fderiv ℝ f x).toLinearMap| = 1)
    (g : ℝ × GKEK.Phase d → ℝ≥0∞) (_hg : Measurable g) :
    ∫⁻ x, g (f x) ∂volume = ∫⁻ x, g x ∂volume := by
  have hfderiv (x : ℝ × GKEK.Phase d) :
      HasFDerivWithinAt f (fderiv ℝ f x) Set.univ x := by
    exact ((hfsmooth.differentiable (by simp)).differentiableAt.hasFDerivAt).hasFDerivWithinAt
  have hfdet' (x : ℝ × GKEK.Phase d) :
      ENNReal.ofReal |(fderiv ℝ f x).det| = 1 := by
    simpa using congrArg ENNReal.ofReal (hfdet x)
  have himage : f '' (Set.univ : Set (ℝ × GKEK.Phase d)) = Set.univ :=
    Set.image_univ_of_surjective hfbij.2
  have hcv := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (μ := volume) (s := Set.univ) (f := f)
    (f' := fun x => fderiv ℝ f x)
    MeasurableSet.univ (fun x _ => hfderiv x)
    (fun x _ y _ hxy => hfbij.1 hxy) g
  rw [himage] at hcv
  simpa only [setLIntegral_univ, hfdet', one_mul] using hcv.symm

/-- The two kernel integral identities: the two nonnegative kernel integrals are invariant under the
indicated Kolmogorov group changes of variables. -/
theorem fubiniInv {d : ℕ} (k : ℝ × GKEK.Phase d → ℝ≥0∞) (hk : Measurable k) :
    (∀ z', ∫⁻ z : ℝ × GKEK.Phase d,
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume =
        ∫⁻ z : ℝ × GKEK.Phase d, k z ∂volume) ∧
    (∀ z, ∫⁻ z' : ℝ × GKEK.Phase d,
      k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume =
        ∫⁻ z' : ℝ × GKEK.Phase d, k z' ∂volume) := by
  constructor
  · intro z'
    let f : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
      fun z => GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z
    have hJ := groupJacobians (GKEK.kolmogorovInv z')
    exact fubiniInv_lintegral_comp_of_jacobian f hJ.1 hJ.2.2.2.1
      (fun z => (hJ.2.2.2.2.2.2 z).1) k hk
  · intro z
    let fInv : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := GKEK.kolmogorovInv
    let fRight : ℝ × GKEK.Phase d → ℝ × GKEK.Phase d :=
      fun y => GKEK.kolmogorovMul y z
    have hJinv := groupJacobians (d := d) (0, GKEK.Phase.mk 0 0)
    have hJright := groupJacobians (d := d) z
    have hRightMeas : Measurable (fun y => k (GKEK.kolmogorovMul y z)) :=
      hk.comp (hJright.2.2.2.2.1.continuous.measurable)
    have hInv := fubiniInv_lintegral_comp_of_jacobian fInv hJinv.2.2.1
      hJinv.2.2.2.2.2.1 (fun y => (hJinv.2.2.2.2.2.2 y).2.2)
      (fun y => k (GKEK.kolmogorovMul y z)) hRightMeas
    have hRight := fubiniInv_lintegral_comp_of_jacobian fRight hJright.2.1
      hJright.2.2.2.2.1 (fun y => (hJright.2.2.2.2.2.2 y).2.1) k hk
    calc
      ∫⁻ z', k (GKEK.kolmogorovMul (GKEK.kolmogorovInv z') z) ∂volume =
          ∫⁻ y, k (GKEK.kolmogorovMul y z) ∂volume := by
            simpa [fInv, fRight] using hInv
      _ = ∫⁻ y, k y ∂volume := by
            simpa [fRight] using hRight

end GKEK.Internal.Regularity

end
