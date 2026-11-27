/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Helper.Wells.BcEqMomentNCoefficientBounds.WeightedEuclideanMoment
public import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Matrix moment estimate

The matrix-valued moment is bounded by the momentum radius and the profile gradient (a step in the
proof of the explicit momentum coefficient bounds for the Bogovskii moment estimate). -/

@[expose] public noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal

namespace GKEK.Internal.Wells

local instance instWellsBcMomentMatrixHolderTwoTwoOne :
    ENNReal.HolderTriple (2 : ℝ≥0∞) 2 1 :=
  ⟨by simpa using ENNReal.inv_two_add_inv_two⟩

private theorem bcMoment_gradientCoordinate {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem bcMoment_flatTensorRankOneNorm {d : ℕ} (s : ℝ)
    (v w : GKEK.Pos d) :
    ‖(WithLp.toLp 2 (fun ij : Fin d × Fin d =>
      (s * v.ofLp ij.1) * w.ofLp ij.2) : EuclideanSpace ℝ (Fin d × Fin d))‖ =
      (|s| * ‖v‖) * ‖w‖ := by
  rw [EuclideanSpace.norm_eq]
  have hsum :
      (∑ ij : Fin d × Fin d, ((s * v.ofLp ij.1) * w.ofLp ij.2) ^ 2) =
        s ^ 2 * ((∑ i : Fin d, (v.ofLp i) ^ 2) *
          ∑ j : Fin d, (w.ofLp j) ^ 2) := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ i : Fin d, ∑ j : Fin d, ((s * v.ofLp i) * w.ofLp j) ^ 2 =
          ∑ i : Fin d, (s * v.ofLp i) ^ 2 * ∑ j : Fin d, (w.ofLp j) ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        calc
          ∑ j : Fin d, ((s * v.ofLp i) * w.ofLp j) ^ 2 =
              ∑ j : Fin d, (s * v.ofLp i) ^ 2 * (w.ofLp j) ^ 2 := by
            apply Finset.sum_congr rfl
            intro j hj
            ring
          _ = (s * v.ofLp i) ^ 2 * ∑ j : Fin d, (w.ofLp j) ^ 2 := by
            rw [Finset.mul_sum]
      _ = (∑ i : Fin d, (s * v.ofLp i) ^ 2) *
          ∑ j : Fin d, (w.ofLp j) ^ 2 := by rw [← Finset.sum_mul]
      _ = s ^ 2 * ((∑ i : Fin d, (v.ofLp i) ^ 2) *
          ∑ j : Fin d, (w.ofLp j) ^ 2) := by
        have hfactor : ∑ i : Fin d, (s * v.ofLp i) ^ 2 =
            s ^ 2 * ∑ i : Fin d, (v.ofLp i) ^ 2 := by
          calc
            ∑ i : Fin d, (s * v.ofLp i) ^ 2 =
                ∑ i : Fin d, s ^ 2 * (v.ofLp i) ^ 2 := by
              apply Finset.sum_congr rfl
              intro i hi
              ring
            _ = s ^ 2 * ∑ i : Fin d, (v.ofLp i) ^ 2 := by
              rw [← Finset.mul_sum]
        rw [hfactor]
        ring
  simp only [Real.norm_eq_abs, sq_abs]
  rw [hsum, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq_eq_abs,
    Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg (v.ofLp i))]
  have hnormv : ‖v‖ = Real.sqrt (∑ i : Fin d, (v.ofLp i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  have hnormw : ‖w‖ = Real.sqrt (∑ i : Fin d, (w.ofLp i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs]
  rw [← hnormv, ← hnormw]
  ring

/-- A step in the proof of the explicit momentum coefficient bounds for the Bogovskii moment
estimate: the Euclidean matrix moment belongs to `L²` and its norm is bounded by the momentum radius
times the profile-gradient norm. -/
theorem bc_moment_matrix_bound {d : ℕ} {μ ν : Measure (GKEK.Pos d)} [SFinite ν]
    (z : GKEK.Pos d × GKEK.Pos d → ℝ) (hz : MemLp z 2 (μ.prod ν))
    (ζ : GKEK.Pos d → ℝ) (hζ : ContDiff ℝ 1 ζ) (P K : ℝ) (hP : 0 ≤ P)
    (hp : ∀ᵐ p ∂ν, ‖p‖ ≤ P)
    (hK : eLpNorm (fun p => ‖gradient ζ p‖) 2 ν ≤ ENNReal.ofReal K) :
    let M : Fin d → Fin d → GKEK.Pos d → ℝ := fun i j q =>
      ∫ p, p i * (-fderiv ℝ ζ p (EuclideanSpace.single j 1)) * z (q, p) ∂ν
    MemLp (fun q =>
      (WithLp.toLp 2 (fun ij : Fin d × Fin d => M ij.1 ij.2 q) :
        EuclideanSpace ℝ (Fin d × Fin d))) 2 μ ∧
      eLpNorm (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (M i j q) ^ 2)) 2 μ ≤
        ENNReal.ofReal (P * K) * eLpNorm z 2 (μ.prod ν) := by
  dsimp only
  let C : GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) := fun p =>
    WithLp.toLp 2 (fun ij : Fin d × Fin d =>
      p ij.1 * (-fderiv ℝ ζ p (EuclideanSpace.single ij.2 1)))
  let F : GKEK.Pos d × GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) :=
    fun y => z y • C y.2
  let ψ : GKEK.Pos d → ℝ := fun p => P * ‖gradient ζ p‖
  have hζfderiv : Continuous (fun p => fderiv ℝ ζ p) :=
    hζ.continuous_fderiv (by norm_num)
  have hcoords : Continuous (fun p : GKEK.Pos d => fun ij : Fin d × Fin d =>
      p ij.1 * (-fderiv ℝ ζ p (EuclideanSpace.single ij.2 1))) := by
    apply continuous_pi
    intro ij
    have hpcoord : Continuous (fun p : GKEK.Pos d => p ij.1) := by
      exact (continuous_apply ij.1).comp
        (PiLp.continuous_ofLp (p := (2 : ℝ≥0∞)) (β := fun _ : Fin d => ℝ))
    have hcoord : Continuous (fun p => fderiv ℝ ζ p (EuclideanSpace.single ij.2 1)) :=
      hζfderiv.clm_apply continuous_const
    exact hpcoord.mul hcoord.neg
  have hC : Continuous C := by
    change Continuous (fun p =>
      WithLp.toLp 2 (fun ij : Fin d × Fin d =>
        p ij.1 * (-fderiv ℝ ζ p (EuclideanSpace.single ij.2 1))))
    exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
      (β := fun _ : Fin d × Fin d => ℝ)).comp hcoords
  have hF : AEStronglyMeasurable F (μ.prod ν) := by
    have hz' : AEStronglyMeasurable (fun y : GKEK.Pos d × GKEK.Pos d => z y)
        (μ.prod ν) := hz.aestronglyMeasurable
    have hC' : AEStronglyMeasurable (fun y : GKEK.Pos d × GKEK.Pos d => C y.2)
        (μ.prod ν) := (hC.comp continuous_snd).aestronglyMeasurable
    exact hz'.smul hC'
  have hgrad : MemLp (fun p => ‖gradient ζ p‖) 2 ν := by
    rw [memLp_iff]
    exact lt_of_le_of_lt hK ENNReal.ofReal_lt_top
  have hψ : MemLp ψ 2 ν := by
    change MemLp (P • fun p => ‖gradient ζ p‖) 2 ν
    rw [memLp_iff, eLpNorm_const_smul]
    exact ENNReal.mul_lt_top (by simp) hgrad.eLpNorm_lt_top
  have hψbound : eLpNorm ψ 2 ν ≤ ENNReal.ofReal (P * K) := by
    change eLpNorm (P • fun p => ‖gradient ζ p‖) 2 ν ≤ _
    rw [eLpNorm_const_smul]
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hP]
    calc
      ENNReal.ofReal P * eLpNorm (fun p => ‖gradient ζ p‖) 2 ν ≤
          ENNReal.ofReal P * ENNReal.ofReal K := by gcongr
      _ = ENNReal.ofReal (P * K) := by rw [ENNReal.ofReal_mul hP]
  have hbound : ∀ᵐ q ∂μ, ∀ᵐ p ∂ν, ‖F (q, p)‖ ≤ ‖z (q, p)‖ * ‖ψ p‖ := by
    filter_upwards [ae_of_all μ fun _ => hp] with q hq
    filter_upwards [hq] with p hp
    have hrepr : F (q, p) =
        WithLp.toLp 2 (fun ij : Fin d × Fin d =>
          ((-z (q, p) * p.ofLp ij.1) * (gradient ζ p).ofLp ij.2)) := by
      ext ij
      simp only [F, smul_eq_mul, PiLp.smul_apply, C]
      rw [bcMoment_gradientCoordinate]
      ring_nf
    have hψnorm : ‖ψ p‖ = P * ‖gradient ζ p‖ := by
      simp [ψ, Real.norm_eq_abs, abs_of_nonneg hP]
    calc
      ‖F (q, p)‖ = (‖z (q, p)‖ * ‖p‖) * ‖gradient ζ p‖ := by
        rw [hrepr, bcMoment_flatTensorRankOneNorm]
        simp [Real.norm_eq_abs, abs_neg]
      _ ≤
          ‖z (q, p)‖ * (P * ‖gradient ζ p‖) := by
        calc
          (‖z (q, p)‖ * ‖p‖) * ‖gradient ζ p‖ =
              ‖z (q, p)‖ * (‖p‖ * ‖gradient ζ p‖) := by ring
          _ ≤ ‖z (q, p)‖ * (P * ‖gradient ζ p‖) := by
            have hpg : ‖p‖ * ‖gradient ζ p‖ ≤ P * ‖gradient ζ p‖ :=
              mul_le_mul_of_nonneg_right hp (norm_nonneg _)
            exact mul_le_mul_of_nonneg_left hpg (norm_nonneg _)
      _ = ‖z (q, p)‖ * ‖ψ p‖ := by rw [hψnorm]
  have hweighted := bc_moment_weighted_euclidean
    (F := F) (f := z) (ψ := ψ) hF hz hψ hbound
  let m : GKEK.Pos d → EuclideanSpace ℝ (Fin d × Fin d) := fun q =>
    WithLp.toLp 2 (fun ij : Fin d × Fin d =>
      ∫ p, (F (q, p)).ofLp ij ∂ν)
  change MemLp m 2 μ ∧
    eLpNorm (fun q => ‖m q‖) 2 μ ≤ eLpNorm ψ 2 ν * eLpNorm z 2 (μ.prod ν) at hweighted
  have hm :
      m =
      (fun q => WithLp.toLp 2 (fun ij : Fin d × Fin d =>
        ∫ p, p ij.1 * (-fderiv ℝ ζ p (EuclideanSpace.single ij.2 1)) * z (q, p) ∂ν)) := by
    funext q
    ext ij
    apply integral_congr_ae
    filter_upwards [] with p
    simp only [F, smul_eq_mul, PiLp.smul_apply, C]
    ring
  refine ⟨?_, ?_⟩
  · rw [← hm]
    exact hweighted.1
  · have hnorm :
        (fun q => Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
          (∫ p, p i * (-fderiv ℝ ζ p (EuclideanSpace.single j 1)) * z (q, p) ∂ν) ^ 2)) =
        (fun q => ‖m q‖) := by
      funext q
      have hmq := congrFun hm q
      let A : Fin d × Fin d → ℝ := fun ij =>
        ∫ p, p ij.1 * (-fderiv ℝ ζ p (EuclideanSpace.single ij.2 1)) * z (q, p) ∂ν
      have hA :
          ‖(WithLp.toLp 2 A : EuclideanSpace ℝ (Fin d × Fin d))‖ =
            Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (A (i, j)) ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs]
        rw [Fintype.sum_prod_type]
      calc
        Real.sqrt (∑ i : Fin d, ∑ j : Fin d,
            (∫ p, p i * (-fderiv ℝ ζ p (EuclideanSpace.single j 1)) * z (q, p) ∂ν) ^ 2) =
            ‖(WithLp.toLp 2 A : EuclideanSpace ℝ (Fin d × Fin d))‖ := by
          simpa only [A] using hA.symm
        _ = ‖m q‖ := congrArg norm hmq.symm
    rw [hnorm]
    calc
      eLpNorm (fun q => ‖m q‖) 2 μ ≤
          eLpNorm ψ 2 ν * eLpNorm z 2 (μ.prod ν) := hweighted.2
      _ ≤ ENNReal.ofReal (P * K) * eLpNorm z 2 (μ.prod ν) := by gcongr
      _ = _ := rfl

end GKEK.Internal.Wells
