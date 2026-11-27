/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Wells.Defs
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Second-order profile scaling for the Wells moment coefficient

This file proves the Hessian-size estimate for a rescaled compactly supported profile.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

private def bcProfileSecondHessianSize {d : ℕ} (f : GKEK.Pos d → ℝ) :
    GKEK.Pos d → ℝ := fun p => Real.sqrt
      (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (gradient f) p (EuclideanSpace.single j 1) i) ^ 2)

private theorem bcProfileSecond_fderiv_comp_affine {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (α : ℝ) (c x : E) :
    fderiv ℝ (fun y => f (α • (y - c))) x =
      α • fderiv ℝ f (α • (x - c)) := by
  calc
    fderiv ℝ (fun y => f (α • (y - c))) x =
        fderiv ℝ (fun y => f (α • y)) (x - c) := by
      simpa only [Function.comp_apply] using
        (fderiv_comp_sub (𝕜 := ℝ) (E := E) (F := F)
          (f := fun y => f (α • y)) (x := x) c)
    _ = α • fderiv ℝ f (α • (x - c)) := by
      rw [fderiv_comp_smul (f := f) (x := x - c) α]

private theorem bcProfileSecond_gradient_comp_affine {d : ℕ}
    (f : GKEK.Pos d → ℝ) (α : ℝ) (c x : GKEK.Pos d) :
    gradient (fun y => f (α • (y - c))) x =
      α • gradient f (α • (x - c)) := by
  have hderiv := bcProfileSecond_fderiv_comp_affine f α c x
  apply (InnerProductSpace.toDual ℝ (GKEK.Pos d)).injective
  rw [toDual_gradient, map_smul, toDual_gradient]
  exact hderiv

private theorem bcProfileSecond_hessian_comp_affine {d : ℕ}
    (f : GKEK.Pos d → ℝ) (α : ℝ) (c x : GKEK.Pos d) :
    fderiv ℝ (gradient (fun y => f (α • (y - c)))) x =
      α ^ 2 • fderiv ℝ (gradient f) (α • (x - c)) := by
  have hgrad : gradient (fun y => f (α • (y - c))) =
      α • fun y => gradient f (α • (y - c)) := by
    funext y
    exact bcProfileSecond_gradient_comp_affine f α c y
  rw [hgrad, fderiv_const_smul_field]
  change α • fderiv ℝ (fun y => gradient f (α • (y - c))) x = _
  rw [bcProfileSecond_fderiv_comp_affine (f := gradient f)
    (α := α) (c := c) (x := x)]
  rw [← mul_smul]
  congr 1
  ring

private theorem bcProfileSecond_sqrt_scale {d : ℕ}
    (C : ℝ) (hC : 0 ≤ C) (A : Fin d → Fin d → ℝ) :
    Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (C * A i j) ^ 2) =
      C * Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) := by
  have hsum :
      (∑ i : Fin d, ∑ j : Fin d, (C * A i j) ^ 2) =
        C ^ 2 * (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) := by
    calc
      (∑ i : Fin d, ∑ j : Fin d, (C * A i j) ^ 2) =
          ∑ i : Fin d, C ^ 2 * (∑ j : Fin d, (A i j) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _ = C ^ 2 * (∑ i : Fin d, ∑ j : Fin d, (A i j) ^ 2) := by
        rw [Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq_eq_abs,
    abs_of_nonneg hC]

private theorem bcProfileSecond_hessianSize_comp_affine {d : ℕ}
    (f : GKEK.Pos d → ℝ) (α A : ℝ) (hA : 0 ≤ A)
    (c x : GKEK.Pos d) :
    bcProfileSecondHessianSize (fun y => A * f (α • (y - c))) x =
      (A * α ^ 2) * bcProfileSecondHessianSize f (α • (x - c)) := by
  have hfd :
      fderiv ℝ (gradient (A • fun y => f (α • (y - c)))) x =
        (A * α ^ 2) • fderiv ℝ (gradient f) (α • (x - c)) := by
    have hgrad : gradient (A • fun y => f (α • (y - c))) =
        A • gradient (fun y => f (α • (y - c))) := by
      funext y
      simpa using (TauCeti.gradient_const_smul (c := A)
        (f := fun y => f (α • (y - c))) (x := y))
    rw [hgrad, fderiv_const_smul_field]
    change A • (fderiv ℝ
      (gradient (fun y => f (α • (y - c)))) x) = _
    rw [bcProfileSecond_hessian_comp_affine]
    rw [← mul_smul]
  have hcomp :
      (fun y => A * f (α • (y - c))) = A • fun y => f (α • (y - c)) := by
    funext y
    simp
  rw [hcomp]
  unfold bcProfileSecondHessianSize
  have hcoord (i j : Fin d) :
      fderiv ℝ (gradient (A • fun y => f (α • (y - c)))) x
          (EuclideanSpace.single j 1) i =
        (A * α ^ 2) *
          fderiv ℝ (gradient f) (α • (x - c))
            (EuclideanSpace.single j 1) i := by
    rw [hfd]
    simp
  rw [show
      (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (gradient (A • fun y => f (α • (y - c)))) x
          (EuclideanSpace.single j 1) i) ^ 2) =
        ∑ i : Fin d, ∑ j : Fin d,
          ((A * α ^ 2) * fderiv ℝ (gradient f) (α • (x - c))
            (EuclideanSpace.single j 1) i) ^ 2 by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcoord]]
  exact bcProfileSecond_sqrt_scale (A * α ^ 2)
    (mul_nonneg hA (sq_nonneg α)) _

private theorem bcProfileSecond_hessianSize_memLp {d : ℕ}
    (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) :
    MemLp (bcProfileSecondHessianSize f) 2 volume := by
  have hgradC1 : ContDiff ℝ 1 (gradient f) :=
    hf.gradient_right (m := 1) (by norm_num)
  have hfdCont : Continuous (fderiv ℝ (gradient f)) :=
    hgradC1.continuous_fderiv one_ne_zero
  have hgradCompact : HasCompactSupport (gradient f) := by
    exact hfc.gradient
  have hfdCompact : HasCompactSupport (fderiv ℝ (gradient f)) :=
    HasCompactSupport.fderiv (𝕜 := ℝ) hgradCompact
  have hsizeContinuous : Continuous (bcProfileSecondHessianSize f) := by
    unfold bcProfileSecondHessianSize
    fun_prop
  have hsizeCompact : HasCompactSupport (bcProfileSecondHessianSize f) := by
    let size : (GKEK.Pos d →L[ℝ] GKEK.Pos d) → ℝ := fun L => Real.sqrt
      (∑ i : Fin d, ∑ j : Fin d, (L (EuclideanSpace.single j 1) i) ^ 2)
    have hsize : HasCompactSupport
        (size ∘ fun p => fderiv ℝ (gradient f) p) :=
      hfdCompact.comp_left (by simp [size])
    change HasCompactSupport (size ∘ fun p => fderiv ℝ (gradient f) p)
    simpa [size, bcProfileSecondHessianSize] using hsize
  exact hsizeContinuous.memLp_of_hasCompactSupport hsizeCompact

private theorem bcProfileSecond_eLpNorm_comp_affine {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [ContinuousENorm E]
    (f : GKEK.Pos d → E) (hf : Continuous f)
    (c : GKEK.Pos d) (ℓ : ℝ) (hℓ : 0 < ℓ) (p : ℝ≥0∞) :
    eLpNorm (fun x => f ((1 / ℓ) • (x - c))) p volume =
      ENNReal.ofReal (ℓ ^ ((d : ℝ) / p.toReal)) * eLpNorm f p volume := by
  let g : GKEK.Pos d → E := fun x => f (ℓ⁻¹ • x)
  let t : GKEK.Pos d → GKEK.Pos d := fun x => x - c
  have htrans : MeasurePreserving t (volume : Measure (GKEK.Pos d)) volume := by
    simpa [t, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure (GKEK.Pos d)) (-c))
  have hg : AEStronglyMeasurable g volume := by
    exact (hf.comp (continuous_const_smul ℓ⁻¹)).aestronglyMeasurable
  have hcomp :
      (fun x : GKEK.Pos d => f ((1 / ℓ) • (x - c))) = g ∘ t := by
    funext x
    simp [g, t, one_div]
  rw [hcomp, eLpNorm_comp_measurePreserving hg htrans]
  rw [Measure.eLpNorm_comp_inv_smul (μ := (volume : Measure (GKEK.Pos d)))
    f (ne_of_gt hℓ) p]
  simp [finrank_euclideanSpace, abs_of_pos hℓ]

private theorem bcProfileSecond_scaleSecond {d : ℕ} {ℓ : ℝ}
    (hℓ : 0 < ℓ) :
    (1 / ℓ) ^ d * (1 / ℓ) ^ 2 * ℓ ^ ((d : ℝ) / 2) =
      ℓ ^ (-(d : ℝ) / 2 - 2) := by
  have hnat (n : ℕ) : (1 / ℓ) ^ n = ℓ ^ (-(n : ℝ)) := by
    calc
      (1 / ℓ) ^ n = (ℓ ^ (-1 : ℝ)) ^ (n : ℝ) := by
        rw [one_div, Real.rpow_natCast, Real.rpow_neg_one]
      _ = ℓ ^ ((-1 : ℝ) * (n : ℝ)) :=
        (Real.rpow_mul (le_of_lt hℓ) (-1) (n : ℝ)).symm
      _ = ℓ ^ (-(n : ℝ)) := by congr 1; ring
  rw [hnat d, hnat 2, ← Real.rpow_add hℓ, ← Real.rpow_add hℓ]
  congr 1
  ring

/-! A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate (the second derivative scaling). -/
/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate. -/
theorem bc_moment_profile_second_order {d : ℕ} (c : GKEK.Pos d) (ℓ : ℝ)
    (hℓ : 0 < ℓ) (f : GKEK.Pos d → ℝ) (hf : ContDiff ℝ 2 f)
    (hfc : HasCompactSupport f) (ν : Measure (GKEK.Pos d)) (hν : ν ≤ volume) :
    let ζ : GKEK.Pos d → ℝ := fun p => (1 / ℓ) ^ d * f ((1 / ℓ) • (p - c))
    let H : (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ := fun g p => Real.sqrt
      (∑ i : Fin d, ∑ j : Fin d,
        (fderiv ℝ (gradient g) p (EuclideanSpace.single j 1) i) ^ 2)
    eLpNorm (H ζ) 2 ν ≤ ENNReal.ofReal
      ((eLpNorm (H f) 2 volume).toReal * ℓ ^ (-(d : ℝ) / 2 - 2)) := by
  classical
  let Hs : (GKEK.Pos d → ℝ) → GKEK.Pos d → ℝ :=
    bcProfileSecondHessianSize
  have hHmem : MemLp (Hs f) 2 volume := by
    exact bcProfileSecond_hessianSize_memLp f hf hfc
  have hHcont : Continuous (Hs f) := by
    have hgradC1 : ContDiff ℝ 1 (gradient f) :=
      hf.gradient_right (m := 1) (by norm_num)
    have hfdCont : Continuous (fderiv ℝ (gradient f)) :=
      hgradC1.continuous_fderiv one_ne_zero
    unfold Hs bcProfileSecondHessianSize
    fun_prop
  let A : ℝ := (1 / ℓ) ^ d
  let α : ℝ := 1 / ℓ
  let C : ℝ := A * α ^ 2
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg hA (sq_nonneg α)
  have hscale :
      eLpNorm (Hs (fun p => A * f (α • (p - c)))) 2 volume =
        ENNReal.ofReal C *
          (ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) * eLpNorm (Hs f) 2 volume) := by
    calc
      eLpNorm (Hs (fun p => A * f (α • (p - c)))) 2 volume =
          eLpNorm (fun p => C * Hs f (α • (p - c))) 2 volume := by
        congr 1
        funext p
        exact bcProfileSecond_hessianSize_comp_affine f α A hA c p
      _ = ENNReal.ofReal C *
          eLpNorm (fun p => Hs f (α • (p - c))) 2 volume := by
        change eLpNorm (C • (fun p => Hs f (α • (p - c))) :
          GKEK.Pos d → ℝ) 2 volume = _
        rw [eLpNorm_const_smul]
        rw [Real.eNorm_of_nonneg hC]
      _ = ENNReal.ofReal C *
          (ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) * eLpNorm (Hs f) 2 volume) := by
        rw [bcProfileSecond_eLpNorm_comp_affine (Hs f) hHcont c ℓ hℓ 2]
        rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
  have hfull :
      eLpNorm (Hs (fun p => A * f (α • (p - c)))) 2 volume ≤
        ENNReal.ofReal ((eLpNorm (Hs f) 2 volume).toReal *
          ℓ ^ (-(d : ℝ) / 2 - 2)) := by
    have hfin : eLpNorm (Hs f) 2 volume ≠ (⊤ : ℝ≥0∞) :=
      hHmem.eLpNorm_ne_top
    have hrad : ENNReal.ofReal C *
        (ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) * eLpNorm (Hs f) 2 volume) =
          ENNReal.ofReal ((eLpNorm (Hs f) 2 volume).toReal *
            ℓ ^ (-(d : ℝ) / 2 - 2)) := by
      calc
      ENNReal.ofReal C *
          (ENNReal.ofReal (ℓ ^ ((d : ℝ) / 2)) * eLpNorm (Hs f) 2 volume) =
          ENNReal.ofReal (C * ℓ ^ ((d : ℝ) / 2)) * eLpNorm (Hs f) 2 volume := by
        rw [← mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ C)]
      _ = ENNReal.ofReal (ℓ ^ (-(d : ℝ) / 2 - 2)) *
          eLpNorm (Hs f) 2 volume := by
        congr 1
        have hpow : C * ℓ ^ ((d : ℝ) / 2) =
            ℓ ^ (-(d : ℝ) / 2 - 2) := by
          dsimp [C, A, α]
          exact bcProfileSecond_scaleSecond (d := d) hℓ
        exact congrArg ENNReal.ofReal hpow
      _ = ENNReal.ofReal (ℓ ^ (-(d : ℝ) / 2 - 2)) *
          ENNReal.ofReal ((eLpNorm (Hs f) 2 volume).toReal) := by
        congr 1
        exact (ENNReal.ofReal_toReal hfin).symm
      _ = ENNReal.ofReal
          (ℓ ^ (-(d : ℝ) / 2 - 2) * (eLpNorm (Hs f) 2 volume).toReal) := by
        exact (ENNReal.ofReal_mul (by positivity :
          0 ≤ ℓ ^ (-(d : ℝ) / 2 - 2))).symm
      _ = ENNReal.ofReal ((eLpNorm (Hs f) 2 volume).toReal *
          ℓ ^ (-(d : ℝ) / 2 - 2)) := by rw [mul_comm]
    rw [hscale]
    exact le_of_eq hrad
  have hmain :
      eLpNorm (Hs (fun p => A * f (α • (p - c)))) 2 ν ≤
        ENNReal.ofReal ((eLpNorm (Hs f) 2 volume).toReal *
          ℓ ^ (-(d : ℝ) / 2 - 2)) := by
    calc
      eLpNorm (Hs (fun p => A * f (α • (p - c)))) 2 ν ≤
          eLpNorm (Hs (fun p => A * f (α • (p - c)))) 2 volume :=
        eLpNorm_mono_measure _ hν
      _ ≤ ENNReal.ofReal ((eLpNorm (Hs f) 2 volume).toReal *
          ℓ ^ (-(d : ℝ) / 2 - 2)) := hfull
  change eLpNorm (Hs (fun p => A * f (α • (p - c)))) 2 ν ≤
    ENNReal.ofReal ((eLpNorm (Hs f) 2 volume).toReal *
      ℓ ^ (-(d : ℝ) / 2 - 2))
  exact hmain

end GKEK.Internal.Wells
