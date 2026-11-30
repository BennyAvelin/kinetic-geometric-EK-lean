/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.quadForm
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

/-!
# Gaussian integrals for positive definite quadratic forms
-/

@[expose] public section

open MeasureTheory
open scoped MatrixOrder

namespace GKEK.Internal.Examples.Std

private theorem isotropicGaussianIntegrable {N : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin N) => Real.exp (-b * ‖z‖ ^ 2)) volume := by
  have hcomplex :
      Integrable
        (fun z : EuclideanSpace ℝ (Fin N) =>
          Complex.exp (-(b : ℂ) * (‖z‖ ^ 2 : ℝ))) volume := by
    convert GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin N)) (b := (b : ℂ)) (c := 0) (w := 0)
        (by exact_mod_cast hb) using 1; simp
  have hre := hcomplex.re
  apply Integrable.congr hre
  exact Filter.Eventually.of_forall fun z => by
    change (Complex.exp (-(b : ℂ) * (‖z‖ ^ 2 : ℝ))).re = Real.exp (-b * ‖z‖ ^ 2)
    have harg : -(b : ℂ) * (‖z‖ ^ 2 : ℝ) = (↑(-b * ‖z‖ ^ 2) : ℂ) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_exp]
    simp only [Complex.ofReal_re]

private theorem quadForm_eq_sqrt_norm {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.PosDef) (z : EuclideanSpace ℝ (Fin N)) :
    GKEK.quadForm Q z = (1 / 2 : ℝ) *
      ‖(Matrix.toEuclideanLin (CFC.sqrt Q) :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) z‖ ^ 2 := by
  let S : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt Q
  have hSsymm : S.transpose = S := by
    have hSpsd : S.PosSemidef := by
      apply Matrix.nonneg_iff_posSemidef.mp
      exact CFC.sqrt_nonneg Q
    exact hSpsd.isHermitian.isSymm.eq
  have hSsq : S * S = Q := by
    dsimp [S]
    have hQnonneg : 0 ≤ Q := Matrix.nonneg_iff_posSemidef.mpr hQ.posSemidef
    simpa only [pow_two] using CFC.sq_sqrt Q hQnonneg
  have hnorm :
      ‖(Matrix.toEuclideanLin S :
        EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) z‖ ^ 2 =
        dotProduct z.ofLp (Q.mulVec z.ofLp) := by
    calc
      ‖(Matrix.toEuclideanLin S :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) z‖ ^ 2 =
          ∑ i, (S.mulVec z.ofLp i) ^ 2 := by
            change ‖WithLp.toLp 2 (S.mulVec z.ofLp)‖ ^ 2 = _
            rw [EuclideanSpace.real_norm_sq_eq]
      _ = S.mulVec z.ofLp ⬝ᵥ S.mulVec z.ofLp := by
        simp only [dotProduct, sq]
      _ = z.ofLp ⬝ᵥ S.transpose.mulVec (S.mulVec z.ofLp) := by
        rw [Matrix.dotProduct_transpose_mulVec]
      _ = dotProduct z.ofLp (Q.mulVec z.ofLp) := by
        rw [hSsymm, Matrix.mulVec_mulVec, hSsq]
  rw [GKEK.quadForm]
  rw [hnorm]

private theorem sqrtMatrix_det_pos {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ)
    (hQ : Q.PosDef) : 0 < (CFC.sqrt Q).det := by
  have hdet : (CFC.sqrt Q).det = Real.sqrt Q.det := by
    simpa only [RCLike.sqrt_real] using hQ.posSemidef.det_sqrt
  rw [hdet]
  exact Real.sqrt_pos.2 hQ.det_pos

private theorem sqrtLinearMap_det {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) :
    LinearMap.det
        (Matrix.toEuclideanLin (CFC.sqrt Q) :
          EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N)) =
      (CFC.sqrt Q).det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact LinearMap.det_toLin (EuclideanSpace.basisFun (Fin N) ℝ).toBasis (CFC.sqrt Q)

/-- The Gaussian integral of a positive definite quadratic form in Euclidean space. -/
theorem gaussianIntegralPosDef {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Q.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    let f := fun z : EuclideanSpace ℝ (Fin N) => Real.exp (-GKEK.quadForm Q z / ε)
    (∀ z, 0 < f z) ∧ Integrable f volume ∧
      ((∫ z, f z) = Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) / Real.sqrt Q.det) ∧
        (N = 0 → Q.det = 1 ∧ (∫ z, f z) = 1) := by
  let b : ℝ := 1 / (2 * ε)
  let L : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] EuclideanSpace ℝ (Fin N) :=
    Matrix.toEuclideanLin (CFC.sqrt Q)
  let f := fun z : EuclideanSpace ℝ (Fin N) => Real.exp (-GKEK.quadForm Q z / ε)
  let g := fun z : EuclideanSpace ℝ (Fin N) => Real.exp (-b * ‖z‖ ^ 2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hdetL : LinearMap.det L = (CFC.sqrt Q).det := by
    exact sqrtLinearMap_det Q
  have hdetLpos : 0 < LinearMap.det L := by
    rw [hdetL]
    exact sqrtMatrix_det_pos Q hQ
  have hdetLne : LinearMap.det L ≠ 0 := ne_of_gt hdetLpos
  have hmap :
      Measure.map (fun z : EuclideanSpace ℝ (Fin N) => L z) volume =
        ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdetLne
  have hfactor_pos : 0 < ENNReal.ofReal |(LinearMap.det L)⁻¹| := by
    apply ENNReal.ofReal_pos.mpr
    exact abs_pos.mpr (inv_ne_zero hdetLne)
  have hfactor_top : ENNReal.ofReal |(LinearMap.det L)⁻¹| < ⊤ := ENNReal.ofReal_lt_top
  have hbaseInt : Integrable g volume := isotropicGaussianIntegrable hb
  have hscaledInt :
      Integrable g (ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume) := by
    rw [integrable_smul_measure (ne_of_gt hfactor_pos) hfactor_top.ne]
    exact hbaseInt
  have hmapInt : Integrable g (Measure.map (fun z : EuclideanSpace ℝ (Fin N) => L z) volume) := by
    rw [hmap]
    exact hscaledInt
  have hLmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin N) => L z) volume :=
    L.continuous_of_finiteDimensional.measurable.aemeasurable
  have hcompInt : Integrable (fun z => g (L z)) volume := by
    exact (integrable_map_measure hmapInt.aestronglyMeasurable hLmeas).mp hmapInt
  have hkernel : ∀ z, f z = g (L z) := by
    intro z
    dsimp [f, g, b]
    rw [quadForm_eq_sqrt_norm Q hQ z]
    congr 1
    field_simp [ne_of_gt hε]
    ring
  have hIntegralChange :
      (∫ z, g (L z) ∂volume) =
        (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal * ∫ z, g z ∂volume := by
    calc
      (∫ z, g (L z) ∂volume) = ∫ y, g y ∂Measure.map (fun z => L z) volume :=
        (integral_map hLmeas hmapInt.aestronglyMeasurable).symm
      _ = ∫ y, g y ∂(ENNReal.ofReal |(LinearMap.det L)⁻¹| • volume) := by rw [hmap]
      _ = (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal * ∫ z, g z ∂volume := by
        rw [integral_smul_measure, smul_eq_mul]
  have hbaseIntegral :
      (∫ z : EuclideanSpace ℝ (Fin N), g z ∂volume) =
        Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) := by
    have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin N)) hb
    simp only [finrank_euclideanSpace_fin] at h
    have hbval : Real.pi / b = 2 * Real.pi * ε := by
      dsimp [b]
      field_simp [ne_of_gt hε]
    change (∫ z : EuclideanSpace ℝ (Fin N), Real.exp (-b * ‖z‖ ^ 2) ∂volume) = _
    rw [h, hbval]
    exact (Real.rpow_eq_pow (2 * Real.pi * ε) ((N : ℝ) / 2)).symm
  have hfactor :
      (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal = (Real.sqrt Q.det)⁻¹ := by
    have hSdet : (CFC.sqrt Q).det = Real.sqrt Q.det := by
      simpa only [RCLike.sqrt_real] using hQ.posSemidef.det_sqrt
    rw [ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr hdetLpos), hdetL, hSdet]
  have hmain :
      (∫ z, f z ∂volume) =
        Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) / Real.sqrt Q.det := by
    calc
      (∫ z, f z ∂volume) = ∫ z, g (L z) ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hkernel
      _ = (ENNReal.ofReal |(LinearMap.det L)⁻¹|).toReal * ∫ z, g z ∂volume := hIntegralChange
      _ = Real.rpow (2 * Real.pi * ε) ((N : ℝ) / 2) / Real.sqrt Q.det := by
        rw [hfactor, hbaseIntegral]
        ring
  refine ⟨?_, ?_, hmain, ?_⟩
  · intro z
    exact Real.exp_pos _
  · apply Integrable.congr hcompInt
    filter_upwards [] with z
    exact (hkernel z).symm
  · intro hN
    subst N
    constructor
    · exact Matrix.det_isEmpty
    · simpa [Matrix.det_isEmpty] using hmain

end GKEK.Internal.Examples.Std

end
