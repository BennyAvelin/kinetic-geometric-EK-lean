/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Thm.quadratic_saddle_det
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticTaylorSplit

/-!
# Quadratic saddle remainder bounds
-/

@[expose] public section

open Topology
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private noncomputable def remainderBlockOperator {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : GKEK.Phase d →ₗ[ℝ] GKEK.Phase d := by
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let D : GKEK.Pos d × GKEK.Pos d →ₗ[ℝ] GKEK.Pos d × GKEK.Pos d :=
    (Matrix.toEuclideanLin A).prodMap (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d)
  exact e.symm.toLinearMap.comp (D.comp e.toLinearMap)

private theorem remainderBlockOperator_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Phase d) :
    remainderBlockOperator A x =
      GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext
  · apply (WithLp.ext_iff (p := 2)).2
    simp [remainderBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · apply (WithLp.ext_iff (p := 2)).2
    simp [remainderBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem inner_remainderBlockOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : GKEK.Phase d) :
    inner ℝ x (remainderBlockOperator A y) =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.q (remainderBlockOperator A y).q +
      inner ℝ x.p (remainderBlockOperator A y).p = _
  rw [remainderBlockOperator_apply]
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm]

private noncomputable def remainderBilinForm {d : ℕ} :
    LinearMap.BilinForm ℝ (GKEK.Phase d) where
  toFun x := (innerSL ℝ x).toLinearMap
  map_add' x y := by
    ext z
    simp
  map_smul' c x := by
    ext z
    simp

private noncomputable def remainderHessianForm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : LinearMap.BilinForm ℝ (GKEK.Phase d) :=
  remainderBilinForm.comp LinearMap.id (remainderBlockOperator A)

private theorem remainderHessianForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : GKEK.Phase d) :
    remainderHessianForm A x y =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p :=
  inner_remainderBlockOperator A x y

private theorem remainderHessianForm_eq_ham {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Phase d) :
    remainderHessianForm A x x = GKEK.hamHessForm A x := by
  rw [remainderHessianForm_apply]
  simp [GKEK.hamHessForm]

private theorem remainderHessianMatrix_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    GKEK.qsTransverseMatrix A E =
      LinearMap.BilinForm.toMatrix
        (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis
        ((remainderHessianForm A).comp E.toLinearMap E.toLinearMap) := by
  ext i j
  simp [GKEK.qsTransverseMatrix, remainderHessianForm_apply,
    EuclideanSpace.basisFun_apply]

private theorem remainderBasisCoordinates {d : ℕ}
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.symm
      (WithLp.ofLp y) = y := by
  apply ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.injective
  ext i
  simp [EuclideanSpace.basisFun_repr]

private theorem remainderTransverseQuadratic {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    WithLp.ofLp y ⬝ᵥ GKEK.qsTransverseMatrix A E *ᵥ WithLp.ofLp y =
      GKEK.hamHessForm A (E y) := by
  rw [remainderHessianMatrix_eq]
  rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  rw [remainderBasisCoordinates]
  exact remainderHessianForm_eq_ham A (E y)

set_option linter.style.haveILetI false in
private theorem remainderRawSphereMinimum {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, ‖x‖ = 1 → c ≤ x ⬝ᵥ Q *ᵥ x := by
  classical
  let qform : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ Q *ᵥ x
  let sphere : Set (Fin n → ℝ) := {x | ‖x‖ = 1}
  have hqcont : Continuous qform := by
    fun_prop
  have hsphereCompact : IsCompact sphere := by
    simpa [sphere, Metric.sphere, dist_eq_norm] using
      (isCompact_sphere (0 : Fin n → ℝ) 1)
  have hsphereNonempty : sphere.Nonempty := by
    letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun _ => (1 : ℝ), ?_⟩
    change ‖(fun _ : Fin n => (1 : ℝ))‖ = 1
    rw [pi_norm_const]
    norm_num
  obtain ⟨x₀, hx₀, hmin⟩ :=
    hsphereCompact.exists_isMinOn hsphereNonempty hqcont.continuousOn
  have hx₀ne : x₀ ≠ 0 := by
    intro hx
    rw [hx] at hx₀
    simp [sphere] at hx₀
  have hpos : 0 < qform x₀ := by
    exact hQ.dotProduct_mulVec_pos (by simpa [qform] using hx₀ne)
  refine ⟨qform x₀, hpos, ?_⟩
  intro x hx
  have hx' : x ∈ sphere := by simpa [sphere] using hx
  simpa [qform] using hmin hx'

private theorem remainderRawQuadraticLowerBound {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ,
      c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  classical
  obtain ⟨m, hm, hmSphere⟩ := remainderRawSphereMinimum hn Q hQ
  refine ⟨m, hm, ?_⟩
  let qform : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ Q *ᵥ x
  intro x
  by_cases hx0 : x = 0
  · simp [hx0]
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
  let x' : Fin n → ℝ := ‖x‖⁻¹ • x
  have hunit : ‖x'‖ = 1 := by
    dsimp [x']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0))]
    exact inv_mul_cancel₀ hnorm
  have hmin := hmSphere x' hunit
  have hscale : qform x' = ‖x‖⁻¹ ^ 2 * qform x := by
    dsimp [qform, x']
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  calc
    m * ‖x‖ ^ 2 ≤ qform x' * ‖x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hmin (sq_nonneg ‖x‖)
    _ = qform x := by rw [hscale]; field_simp [hnorm]

private theorem remainderProfileLowerBound {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : EuclideanSpace ℝ (Fin n),
      c * ‖y‖ ^ 2 ≤ WithLp.ofLp y ⬝ᵥ Q *ᵥ WithLp.ofLp y := by
  obtain ⟨c0, hc0, hraw⟩ := remainderRawQuadraticLowerBound hn Q hQ
  let c : ℝ := c0 / n
  refine ⟨c, by dsimp [c]; positivity, ?_⟩
  intro y
  have hxnorm : ‖y‖ ^ 2 ≤ n * ‖WithLp.ofLp y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      ∑ i, ‖WithLp.ofLp y i‖ ^ 2 ≤ ∑ i : Fin n, ‖WithLp.ofLp y‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (WithLp.ofLp y) i) 2
      _ = n * ‖WithLp.ofLp y‖ ^ 2 := by simp
  have hraw' := hraw (WithLp.ofLp y)
  have hdivide : ‖y‖ ^ 2 / n ≤ ‖WithLp.ofLp y‖ ^ 2 :=
    (div_le_iff₀ (by exact_mod_cast hn)).2 (by nlinarith only [hxnorm])
  calc
    c * ‖y‖ ^ 2 = c0 * (‖y‖ ^ 2 / n) := by dsimp [c]; ring
    _ ≤ c0 * ‖WithLp.ofLp y‖ ^ 2 := mul_le_mul_of_nonneg_left hdivide (le_of_lt hc0)
    _ ≤ WithLp.ofLp y ⬝ᵥ Q *ᵥ WithLp.ofLp y := hraw'

/-- The remainder bounds step in the proof of Proposition (prop:ek-quadratic): the Taylor remainder
satisfies both frozen profile estimates on one fixed rectangle. -/
theorem propEkQuadraticRemainderBounds
    {d : ℕ} (hd : 0 < d) (U : GKEK.Pos d → ℝ) (γ : ℝ) (hγ : 0 < γ)
    (qs : GKEK.Pos d) (Hs : ℝ) (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ)
    (e : GKEK.Pos d) (hA : GKEK.MorseIndexOne A lam1 e)
    (hExp : GKEK.QuadSaddleExpansion U qs Hs A)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hChart : GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
      (GKEK.qsDiff γ lam1)) :
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let z : GKEK.Phase d := GKEK.Phase.mk qs 0
    let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
    let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
      fun y => (1 / 2) * GKEK.hamHessForm A (E y)
    let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ s y, g s < r₀ → G y < r₀ →
      |R s y| ≤ C * (g s + G y) ^ (3 / 2 : ℝ) ∧
        |deriv (fun s' => R s' y) s| ≤ C * (s ^ 2 + G y) := by
  classical
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  change ∃ r₀ C : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ ∀ s y, g s < r₀ → G y < r₀ →
    |R s y| ≤ C * (g s + G y) ^ (3 / 2 : ℝ) ∧
      |deriv (fun s' => R s' y) s| ≤ C * (s ^ 2 + G y)
  obtain ⟨ρ, Cₜ, hρ, hCₜ, hTaylor⟩ :=
    propEkQuadraticTaylorSplit hd U γ hγ qs Hs A lam1 e hA hExp E P hChart
  have hμ : 0 < μ := by
    have hlam : 0 < lam1 := hA.2.1
    unfold μ GKEK.qsRate
    have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      have hfour : 0 < 4 * lam1 := mul_pos (by norm_num) hlam
      nlinarith only [hfour, hγ]
    linarith
  have hn : (GKEK.qsNormal γ lam1 e).p ≠ 0 := hChart.2.1
  have haEq : a = γ * ‖(GKEK.qsNormal γ lam1 e).p‖ ^ 2 := hChart.2.2.2.1
  have ha : 0 < a := by
    rw [haEq]
    exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hn))
  have hκ : 0 < μ / (2 * a) := div_pos hμ (mul_pos (by norm_num) ha)
  have hE : ∀ y, inner ℝ (GKEK.qsNormal γ lam1 e) (E y) = 0 := hChart.2.2.1
  have hB := (GKEK.quadratic_saddle_det hd γ hγ A lam1 e hA E hE).1
  obtain ⟨c0, hc0, hBbound⟩ :=
    remainderProfileLowerBound (by omega) (GKEK.qsTransverseMatrix A E) hB
  let c : ℝ := c0 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hGlow : ∀ y, c * ‖y‖ ^ 2 ≤ G y := by
    intro y
    have hquad := remainderTransverseQuadratic A E y
    calc
      c * ‖y‖ ^ 2 = (1 / 2) * (c0 * ‖y‖ ^ 2) := by dsimp [c]; ring
      _ ≤ (1 / 2) *
          (WithLp.ofLp y ⬝ᵥ GKEK.qsTransverseMatrix A E *ᵥ WithLp.ofLp y) :=
        mul_le_mul_of_nonneg_left (hBbound y) (by norm_num)
      _ = G y := by dsimp [G]; rw [← hquad]
  let κ : ℝ := μ / (2 * a)
  let r₀ : ℝ := min (κ * (ρ / 3) ^ 2) (c * (ρ / 3) ^ 2)
  have hr₀ : 0 < r₀ := by
    dsimp [r₀, κ]
    exact lt_min (mul_pos hκ (sq_pos_of_pos (by linarith [hρ])))
      (mul_pos hc (sq_pos_of_pos (by linarith [hρ])))
  have hκdef : κ = μ / (2 * a) := rfl
  have hκpos : 0 < κ := by rw [hκdef]; exact hκ
  have hrκ : r₀ ≤ κ * (ρ / 3) ^ 2 := min_le_left _ _
  have hrc : r₀ ≤ c * (ρ / 3) ^ 2 := min_le_right _ _
  have hK : 0 < 2 * max (κ⁻¹) (c⁻¹) :=
    mul_pos (by norm_num) (lt_of_lt_of_le (inv_pos.mpr hκpos) (le_max_left _ _))
  let K : ℝ := 2 * max (κ⁻¹) (c⁻¹)
  let Kd : ℝ := 2 * max 1 (c⁻¹)
  have hKd : 0 < Kd := by
    dsimp [Kd]
    positivity
  let Cvalue : ℝ := Cₜ * K ^ (3 / 2 : ℝ)
  let Cderiv : ℝ := Cₜ * Kd
  let C : ℝ := max Cvalue Cderiv
  have hC : 0 ≤ C := by
    dsimp [C, Cvalue, Cderiv]
    exact le_max_of_le_left (mul_nonneg hCₜ (Real.rpow_nonneg (le_of_lt hK) _))
  refine ⟨r₀, C, hr₀, hC, ?_⟩
  intro s y hgs hGy
  have hgs' : κ * s ^ 2 < r₀ := by simpa [g, κ, μ, a] using hgs
  have hssq : s ^ 2 < (ρ / 3) ^ 2 :=
    (mul_lt_mul_iff_of_pos_left hκpos).mp (lt_of_lt_of_le hgs' hrκ)
  have hsabs : |s| < ρ / 3 :=
    (sq_lt_sq₀ (abs_nonneg s) (by positivity)).mp (by simpa [sq_abs] using hssq)
  have hGlt : c * ‖y‖ ^ 2 < c * (ρ / 3) ^ 2 :=
    lt_of_le_of_lt (hGlow y) (lt_of_lt_of_le hGy hrc)
  have hysq : ‖y‖ ^ 2 < (ρ / 3) ^ 2 :=
    (mul_lt_mul_iff_of_pos_left hc).mp hGlt
  have hynorm : ‖y‖ < ρ / 3 :=
    (sq_lt_sq₀ (norm_nonneg y) (by positivity)).mp hysq
  have hsmall : |s| + ‖y‖ < ρ := by linarith
  have hsumNonneg : 0 ≤ |s| + ‖y‖ := add_nonneg (abs_nonneg s) (norm_nonneg y)
  have hgsNonneg : 0 ≤ g s := by dsimp [g, μ, a]; positivity
  have hGnonneg : 0 ≤ G y := (le_trans (by positivity) (hGlow y))
  have hXnonneg : 0 ≤ g s + G y := add_nonneg hgsNonneg hGnonneg
  have hsSq : s ^ 2 ≤ κ⁻¹ * g s := by
    dsimp [g, κ]
    have : μ / (2 * a) ≠ 0 := ne_of_gt hκ
    field_simp
    exact le_rfl
  have hySq : ‖y‖ ^ 2 ≤ c⁻¹ * G y := (le_inv_mul_iff₀ hc).2 (hGlow y)
  have hsumSq : (|s| + ‖y‖) ^ 2 ≤ 2 * (s ^ 2 + ‖y‖ ^ 2) := by
    nlinarith only [sq_nonneg (|s| - ‖y‖), sq_abs s]
  have hSprofile : (|s| + ‖y‖) ^ 2 ≤ K * (g s + G y) := by
    calc
      (|s| + ‖y‖) ^ 2 ≤ 2 * (s ^ 2 + ‖y‖ ^ 2) := hsumSq
      _ ≤ 2 * (κ⁻¹ * g s + c⁻¹ * G y) := by gcongr
      _ ≤ 2 * (max (κ⁻¹) (c⁻¹) * g s + max (κ⁻¹) (c⁻¹) * G y) := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
      _ = K * (g s + G y) := by dsimp [K]; ring
  have hSderiv : (|s| + ‖y‖) ^ 2 ≤ Kd * (s ^ 2 + G y) := by
    have hfirst : s ^ 2 ≤ max 1 (c⁻¹) * s ^ 2 :=
      calc
        s ^ 2 = 1 * s ^ 2 := by ring
        _ ≤ max 1 (c⁻¹) * s ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg s)
    have hsecond : ‖y‖ ^ 2 ≤ max 1 (c⁻¹) * G y :=
      le_trans hySq (mul_le_mul_of_nonneg_right (le_max_right _ _) hGnonneg)
    calc
      (|s| + ‖y‖) ^ 2 ≤ 2 * (s ^ 2 + ‖y‖ ^ 2) := hsumSq
      _ ≤ 2 * (max 1 (c⁻¹) * s ^ 2 + max 1 (c⁻¹) * G y) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) (by norm_num)
      _ = Kd * (s ^ 2 + G y) := by dsimp [Kd]; ring
  have hpow : (|s| + ‖y‖) ^ 3 ≤ K ^ (3 / 2 : ℝ) * (g s + G y) ^ (3 / 2 : ℝ) := by
    have hpowBase := Real.rpow_le_rpow (sq_nonneg (|s| + ‖y‖)) hSprofile
      (by positivity : 0 ≤ (3 / 2 : ℝ))
    have hleft : ((|s| + ‖y‖) ^ 2) ^ (3 / 2 : ℝ) = (|s| + ‖y‖) ^ 3 := by
      rw [Real.rpow_div_two_eq_sqrt (3 : ℝ) (sq_nonneg (|s| + ‖y‖))]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hsumNonneg]
      exact Real.rpow_natCast _ _
    have hright : (K * (g s + G y)) ^ (3 / 2 : ℝ) =
        K ^ (3 / 2 : ℝ) * (g s + G y) ^ (3 / 2 : ℝ) :=
      Real.mul_rpow (le_of_lt hK) hXnonneg
    rw [hleft, hright] at hpowBase
    exact hpowBase
  have hvalue := (hTaylor s y hsmall).1
  have hderivative := (hTaylor s y hsmall).2
  constructor
  · calc
      |R s y| ≤ Cₜ * (|s| + ‖y‖) ^ 3 := hvalue
      _ ≤ Cₜ * (K ^ (3 / 2 : ℝ) * (g s + G y) ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow hCₜ
      _ ≤ C * (g s + G y) ^ (3 / 2 : ℝ) := by
        calc
          Cₜ * (K ^ (3 / 2 : ℝ) * (g s + G y) ^ (3 / 2 : ℝ)) =
              Cvalue * (g s + G y) ^ (3 / 2 : ℝ) := by dsimp [Cvalue]; ring
          _ ≤ C * (g s + G y) ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hXnonneg _)
  · calc
      |deriv (fun s' => R s' y) s| ≤ Cₜ * (|s| + ‖y‖) ^ 2 := hderivative
      _ ≤ Cₜ * (Kd * (s ^ 2 + G y)) := mul_le_mul_of_nonneg_left hSderiv hCₜ
      _ ≤ C * (s ^ 2 + G y) := by
        calc
          Cₜ * (Kd * (s ^ 2 + G y)) = Cderiv * (s ^ 2 + G y) := by
            dsimp [Cderiv]
            ring
          _ ≤ C * (s ^ 2 + G y) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (add_nonneg (sq_nonneg s) hGnonneg)

end GKEK.Internal.Examples.Quadratic

end
