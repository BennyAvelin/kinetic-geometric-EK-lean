/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.DiffProfiles
public import GeometricKineticEK.Frozen.Defs.quadForm
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticRemainderBounds
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticRemainderJet

/-!
# Quadratic saddle profile assumptions
-/

@[expose] public section

open Filter Topology Set
open scoped Matrix NNReal

namespace GKEK.Internal.Examples.Quadratic

private noncomputable def profilesBlockOperator {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : GKEK.Phase d →ₗ[ℝ] GKEK.Phase d := by
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let D : GKEK.Pos d × GKEK.Pos d →ₗ[ℝ] GKEK.Pos d × GKEK.Pos d :=
    (Matrix.toEuclideanLin A).prodMap (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d)
  exact e.symm.toLinearMap.comp (D.comp e.toLinearMap)

private theorem profilesBlockOperator_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Phase d) :
    profilesBlockOperator A x =
      GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext
  · apply (WithLp.ext_iff (p := 2)).2
    simp [profilesBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · apply (WithLp.ext_iff (p := 2)).2
    simp [profilesBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem profilesInnerBlockOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : GKEK.Phase d) :
    inner ℝ x (profilesBlockOperator A y) =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.q (profilesBlockOperator A y).q +
      inner ℝ x.p (profilesBlockOperator A y).p = _
  rw [profilesBlockOperator_apply]
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm]

private noncomputable def profilesBilinForm {d : ℕ} :
    LinearMap.BilinForm ℝ (GKEK.Phase d) where
  toFun x := (innerSL ℝ x).toLinearMap
  map_add' x y := by
    ext z
    simp
  map_smul' c x := by
    ext z
    simp

private noncomputable def profilesHessianForm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : LinearMap.BilinForm ℝ (GKEK.Phase d) :=
  profilesBilinForm.comp LinearMap.id (profilesBlockOperator A)

private theorem profilesHessianForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : GKEK.Phase d) :
    profilesHessianForm A x y =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p :=
  profilesInnerBlockOperator A x y

private theorem profilesHessianForm_eq_ham {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Phase d) :
    profilesHessianForm A x x = GKEK.hamHessForm A x := by
  rw [profilesHessianForm_apply]
  simp [GKEK.hamHessForm]

private theorem profilesHessianMatrix_eq {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    GKEK.qsTransverseMatrix A E =
      LinearMap.BilinForm.toMatrix
        (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis
        ((profilesHessianForm A).comp E.toLinearMap E.toLinearMap) := by
  ext i j
  simp [GKEK.qsTransverseMatrix, profilesHessianForm_apply,
    EuclideanSpace.basisFun_apply]

private theorem profilesBasisCoordinates {d : ℕ}
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.symm
      (WithLp.ofLp y) = y := by
  apply ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.injective
  ext i
  simp [EuclideanSpace.basisFun_repr]

private theorem profilesTransverseQuadratic {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    WithLp.ofLp y ⬝ᵥ GKEK.qsTransverseMatrix A E *ᵥ WithLp.ofLp y =
      GKEK.hamHessForm A (E y) := by
  rw [profilesHessianMatrix_eq]
  rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  rw [profilesBasisCoordinates]
  exact profilesHessianForm_eq_ham A (E y)

private theorem profilesG_eq_quadForm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    (1 / 2 : ℝ) * GKEK.hamHessForm A (E y) =
      GKEK.quadForm (GKEK.qsTransverseMatrix A E) y := by
  rw [GKEK.quadForm]
  rw [profilesTransverseQuadratic]

private theorem profilesQuadForm_nonneg {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ GKEK.quadForm Q x := by
  unfold GKEK.quadForm
  have hx : 0 ≤ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := by
    simpa using hQ.posSemidef.dotProduct_mulVec_nonneg x.ofLp
  positivity

private theorem profilesQuadForm_convex {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.PosDef) : ConvexOn ℝ univ (GKEK.quadForm Q) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hsymm : Q.IsSymm := by
    change Q.transpose = Q
    exact hQ.isHermitian.eq
  have hmix : GKEK.quadForm Q (a • x + b • y) =
      a * GKEK.quadForm Q x + b * GKEK.quadForm Q y -
        a * b * GKEK.quadForm Q (x - y) := by
    rw [GKEK.quadForm, GKEK.quadForm, GKEK.quadForm, GKEK.quadForm]
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      add_dotProduct, sub_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_sub, dotProduct_smul]
    rw [hsymm.dotProduct_mulVec_comm (x := x.ofLp) (y := y.ofLp)]
    rw [show b = 1 - a by linarith only [hab]]
    ring
  rw [hmix]
  have hqxy := profilesQuadForm_nonneg Q hQ (x - y)
  have habq : 0 ≤ a * b * GKEK.quadForm Q (x - y) :=
    mul_nonneg (mul_nonneg ha hb) hqxy
  simpa only [smul_eq_mul] using
    (sub_le_self (a * GKEK.quadForm Q x + b * GKEK.quadForm Q y) habq)

set_option linter.style.haveILetI false in
private theorem profilesRawSphereMinimum {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ, ‖x‖ = 1 →
      c ≤ x ⬝ᵥ Q *ᵥ x := by
  classical
  let qform : (Fin n → ℝ) → ℝ := fun x => x ⬝ᵥ Q *ᵥ x
  let sphere : Set (Fin n → ℝ) := {x | ‖x‖ = 1}
  have hqcont : Continuous qform := by fun_prop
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

private theorem profilesRawQuadraticLowerBound {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : Fin n → ℝ,
      c * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  classical
  obtain ⟨m, hm, hmSphere⟩ := profilesRawSphereMinimum hn Q hQ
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

private theorem profilesQuadFormLowerBound {n : ℕ} (hn : 0 < n)
    (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ y : EuclideanSpace ℝ (Fin n),
      c * ‖y‖ ^ 2 ≤ GKEK.quadForm Q y := by
  obtain ⟨c0, hc0, hraw⟩ := profilesRawQuadraticLowerBound hn Q hQ
  let c : ℝ := c0 / (2 * n)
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
    c * ‖y‖ ^ 2 = (1 / 2 : ℝ) * (c0 * (‖y‖ ^ 2 / n)) := by dsimp [c]; ring
    _ ≤ (1 / 2 : ℝ) * (c0 * ‖WithLp.ofLp y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdivide (le_of_lt hc0)) (by norm_num)
    _ ≤ (1 / 2 : ℝ) *
        (WithLp.ofLp y ⬝ᵥ Q *ᵥ WithLp.ofLp y) := by
      exact mul_le_mul_of_nonneg_left hraw' (by norm_num)
    _ = GKEK.quadForm Q y := by rw [GKEK.quadForm]

private theorem profilesPowerMeanThreeHalves (u v : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ (3 / 2 : ℝ) ≤ 2 * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) := by
  let u' : ℝ≥0 := ⟨u, hu⟩
  let v' : ℝ≥0 := ⟨v, hv⟩
  have h := NNReal.rpow_add_le_mul_rpow_add_rpow u' v'
    (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have hcast : (u + v) ^ (3 / 2 : ℝ) ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) := by
    have h' := NNReal.coe_le_coe.mpr h
    have h'' : (u + v) ^ (3 / 2 : ℝ) ≤
        (2 : ℝ) ^ ((3 / 2 : ℝ) - 1) * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) := by
      change (u + v) ^ (3 / 2 : ℝ) ≤
        (2 : ℝ) ^ ((3 / 2 : ℝ) - 1) * (u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ)) at h'
      exact h'
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] at h''
    exact h''
  have hsqrt : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
    have hs : Real.sqrt 2 ≤ 2 := by
      apply Real.sqrt_le_iff.mpr
      constructor <;> norm_num
    simpa [Real.sqrt_eq_rpow] using hs
  have hsum : 0 ≤ u ^ (3 / 2 : ℝ) + v ^ (3 / 2 : ℝ) := by positivity
  exact hcast.trans (mul_le_mul_of_nonneg_right hsqrt hsum)

/-- The profiles step in the proof of Proposition (prop:ek-quadratic): the quadratic profiles and
the Taylor remainder satisfy the frozen profile assumptions on one fixed family of bridges. -/
theorem propEkQuadraticProfiles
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
    let _R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
      GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
    ∃ r₀ C rₛ₀ : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ 0 < rₛ₀ ∧ 4 * rₛ₀ < r₀ ∧
      ∀ rs ∈ Ioc 0 rₛ₀,
        GKEK.DiffProfiles U z P Hs rs
          ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
          (fun t => C * t ^ (3 / 2 : ℝ)) := by
  classical
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm A (E y)
  let R : ℝ → EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ := fun s y =>
    GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)
  change ∃ r₀ C rₛ₀ : ℝ, 0 < r₀ ∧ 0 ≤ C ∧ 0 < rₛ₀ ∧ 4 * rₛ₀ < r₀ ∧
    ∀ rs ∈ Ioc 0 rₛ₀,
      GKEK.DiffProfiles U z P Hs rs
        ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
        (fun t => C * t ^ (3 / 2 : ℝ))
  obtain ⟨r₀, C₀, hr₀, hC₀, hRemainder⟩ :=
    propEkQuadraticRemainderBounds hd U γ hγ qs Hs A lam1 e hA hExp E P hChart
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
  obtain ⟨c₀, hc₀, hQuadLower⟩ :=
    profilesQuadFormLowerBound (by omega) (GKEK.qsTransverseMatrix A E) hB
  have hGlow : ∀ y, c₀ * ‖y‖ ^ 2 ≤ G y := by
    intro y
    calc
      c₀ * ‖y‖ ^ 2 ≤ GKEK.quadForm (GKEK.qsTransverseMatrix A E) y := hQuadLower y
      _ = G y := (profilesG_eq_quadForm A E y).symm
  have hgNonneg : ∀ s, 0 ≤ g s := by
    intro s
    dsimp [g]
    positivity
  have hGNonneg : ∀ y, 0 ≤ G y := by
    intro y
    have h := hGlow y
    nlinarith [sq_nonneg (‖y‖ : ℝ)]
  have hgZero : g 0 = 0 := by simp [g]
  have hGZero : G 0 = 0 := by
    change (1 / 2 : ℝ) * GKEK.hamHessForm A (E 0) = 0
    rw [profilesG_eq_quadForm A E 0]
    simp [GKEK.quadForm]
  have hGConvex : ConvexOn ℝ univ G := by
    have hq := profilesQuadForm_convex (GKEK.qsTransverseMatrix A E) hB
    apply hq.congr
    intro y hy
    exact (profilesG_eq_quadForm A E y).symm
  have hgConvex : ConvexOn ℝ univ g := by
    have hsq : ConvexOn ℝ univ (fun s : ℝ => s ^ 2) :=
      (even_two : Even 2).convexOn_pow
    simpa [g, smul_eq_mul] using hsq.smul (le_of_lt hκ)
  have hBoundG : Bornology.IsBounded {y | G y < r₀} := by
    have hsubset : {y | G y < r₀} ⊆ Metric.ball 0 (Real.sqrt (r₀ / c₀)) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      have hmul : c₀ * ‖y‖ ^ 2 < r₀ := lt_of_le_of_lt (hGlow y) hy
      have hsq : ‖y‖ ^ 2 < r₀ / c₀ := by
        rw [lt_div_iff₀ hc₀]
        nlinarith only [hmul]
      exact Real.lt_sqrt_of_sq_lt hsq
    exact Metric.isBounded_ball.subset hsubset
  have hBoundg : Bornology.IsBounded {s | g s < r₀} := by
    let κ : ℝ := μ / (2 * a)
    have hκpos : 0 < κ := by dsimp [κ]; exact hκ
    have hsubset : {s | g s < r₀} ⊆ Metric.ball 0 (Real.sqrt (r₀ / κ)) := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right]
      have hmul : κ * s ^ 2 < r₀ := by simpa [g, κ] using hs
      have hsq : |s| ^ 2 < r₀ / κ := by
        rw [lt_div_iff₀ hκpos]
        simpa [sq_abs, mul_comm] using hmul
      exact Real.lt_sqrt_of_sq_lt hsq
    exact Metric.isBounded_ball.subset hsubset
  let C : ℝ := max 1 (2 * C₀)
  have hC : 0 ≤ C := le_trans (by norm_num) (le_max_left _ _)
  have hCscale : 2 * C₀ ≤ C := le_max_right _ _
  let rs₀ : ℝ := min (r₀ / 8) (1 / (256 * C ^ 2))
  have hrs₀ : 0 < rs₀ := by
    dsimp [rs₀]
    have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine lt_min (div_pos hr₀ (by norm_num)) ?_
    exact div_pos one_pos (mul_pos (by norm_num) (sq_pos_of_pos hCpos))
  have h4rs₀ : 4 * rs₀ < r₀ := by
    have hsmall : rs₀ ≤ r₀ / 8 := min_le_left _ _
    nlinarith only [hr₀, hsmall]
  have h4rsC : C * Real.sqrt (4 * rs₀) ≤ 1 / 8 := by
    have hrbound : rs₀ ≤ 1 / (256 * C ^ 2) := min_le_right _ _
    have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hsquare : (4 * rs₀) ≤ (1 / (8 * C)) ^ 2 := by
      calc
        4 * rs₀ ≤ 4 * (1 / (256 * C ^ 2)) :=
          mul_le_mul_of_nonneg_left hrbound (by norm_num)
        _ = (1 / (8 * C)) ^ 2 := by field_simp [ne_of_gt hCpos]; ring
    have hsqrt : Real.sqrt (4 * rs₀) ≤ 1 / (8 * C) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith only [hsquare]
    calc
      C * Real.sqrt (4 * rs₀) ≤ C * (1 / (8 * C)) :=
        mul_le_mul_of_nonneg_left hsqrt (le_of_lt hCpos)
      _ = 1 / 8 := by field_simp
  have hωMono : MonotoneOn (fun t : ℝ => C * t ^ (3 / 2 : ℝ)) (Icc 0 r₀) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx.1 hxy (by norm_num)) hC
  have hωNonneg : ∀ t ∈ Icc (0 : ℝ) r₀, 0 ≤ C * t ^ (3 / 2 : ℝ) := by
    intro t ht
    exact mul_nonneg hC (Real.rpow_nonneg ht.1 _)
  have hωZero : C * (0 : ℝ) ^ (3 / 2 : ℝ) = 0 := by
    simp
  have hωLittle : Tendsto (fun t : ℝ => (C * t ^ (3 / 2 : ℝ)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hpow : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : ContinuousAt (fun t : ℝ => t ^ (1 / 2 : ℝ)) 0 :=
        continuousAt_id.rpow_const (Or.inr (by norm_num))
      simpa using hc.continuousWithinAt.tendsto
    have hmul := hpow.const_mul C
    have hEq : (fun t : ℝ => (C * t ^ (3 / 2 : ℝ)) / t) =ᶠ[𝓝[>] (0 : ℝ)]
        fun t => C * t ^ (1 / 2 : ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ne_of_gt ht
      have hpower : t ^ (1 / 2 : ℝ) = t ^ (3 / 2 : ℝ) / t := by
        calc
          t ^ (1 / 2 : ℝ) = t ^ ((3 / 2 : ℝ) - 1) := by congr 1; norm_num
          _ = t ^ (3 / 2 : ℝ) / t := by
            rw [Real.rpow_sub ht (3 / 2 : ℝ) 1]
            simp
      calc
        (C * t ^ (3 / 2 : ℝ)) / t = C * (t ^ (3 / 2 : ℝ) / t) := by ring
        _ = C * t ^ (1 / 2 : ℝ) := by rw [← hpower]
    exact (Filter.tendsto_congr' hEq).mpr (by simpa using hmul)
  refine ⟨r₀, C, rs₀, hr₀, hC, hrs₀, h4rs₀, ?_⟩
  intro rs hrs
  have hrspos : 0 < rs := hrs.1
  have hrsle : rs ≤ rs₀ := hrs.2
  have h4rslt : 4 * rs < r₀ := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left hrsle (by norm_num)) h4rs₀
  have hωSmall : ∀ t ∈ Icc (0 : ℝ) (4 * rs),
      C * t ^ (3 / 2 : ℝ) ≤ t / 8 := by
    intro t ht
    by_cases htt : t = 0
    · simp [htt]
    have httpos : 0 < t := by
      rcases lt_or_eq_of_le ht.1 with h | h
      · exact h
      · exact (htt h.symm).elim
    have hpowFactor : t ^ (3 / 2 : ℝ) = t * t ^ (1 / 2 : ℝ) := by
      calc
        t ^ (3 / 2 : ℝ) = t ^ ((1 : ℝ) + 1 / 2) := by congr 1; norm_num
        _ = t ^ (1 : ℝ) * t ^ (1 / 2 : ℝ) := Real.rpow_add httpos _ _
        _ = t * t ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
    have hroot : t ^ (1 / 2 : ℝ) ≤ Real.sqrt (4 * rs₀) := by
      have hmono := Real.rpow_le_rpow ht.1 (le_trans ht.2
        (mul_le_mul_of_nonneg_left hrsle (by norm_num))) (by norm_num : 0 ≤ (1 / 2 : ℝ))
      rw [Real.sqrt_eq_rpow]
      exact hmono
    rw [hpowFactor]
    calc
      C * (t * t ^ (1 / 2 : ℝ)) = t * (C * t ^ (1 / 2 : ℝ)) := by ring
      _ ≤ t * (C * Real.sqrt (4 * rs₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hC) (le_of_lt httpos)
      _ ≤ t * (1 / 8) := mul_le_mul_of_nonneg_left h4rsC (le_of_lt httpos)
      _ = t / 8 := by ring
  have hRzero : R 0 0 = 0 := by
    obtain ⟨_, _, _, hR00, _, _⟩ :=
      propEkQuadraticRemainderJet hd U γ hγ qs Hs A lam1 e hA hExp E P hChart
    simpa [R, g, G, GKEK.hamHessForm] using hR00
  have hHs : Hs = GKEK.ham U z := by
    have hP0 : P (WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin (2 * d - 1))))) = 0 := by
      simp
    have hR00 := hRzero
    change GKEK.ham U (z + P (WithLp.toLp 2 (0, (0 : EuclideanSpace ℝ (Fin (2 * d - 1)))))) -
      (Hs - g 0 + G 0) = 0 at hR00
    rw [hP0, hgZero, hGZero, add_zero, sub_zero] at hR00
    simpa only [add_zero] using (sub_eq_zero.mp hR00).symm
  have hProfileBound : ∀ s y, g s < r₀ → G y < r₀ →
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
        C * g s ^ (3 / 2 : ℝ) + C * G y ^ (3 / 2 : ℝ) := by
    intro s y hgs hGy
    have hR := (hRemainder s y hgs hGy).1
    have hpow := profilesPowerMeanThreeHalves (g s) (G y) (hgNonneg s) (hGNonneg y)
    have hsum : 0 ≤ g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ) :=
      add_nonneg (Real.rpow_nonneg (hgNonneg s) _) (Real.rpow_nonneg (hGNonneg y) _)
    calc
      |GKEK.ham U (z + P (WithLp.toLp 2 (s, y))) - (Hs - g s + G y)| ≤
          C₀ * (g s + G y) ^ (3 / 2 : ℝ) := hR
      _ ≤ C₀ * (2 * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow hC₀
      _ = (2 * C₀) * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ)) := by ring
      _ ≤ C * (g s ^ (3 / 2 : ℝ) + G y ^ (3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hCscale hsum
      _ = C * g s ^ (3 / 2 : ℝ) + C * G y ^ (3 / 2 : ℝ) := by ring
  have hIccSmall : ∀ t ∈ Icc (0 : ℝ) (4 * rs),
      C * t ^ (3 / 2 : ℝ) ≤ t / 8 := hωSmall
  change GKEK.DiffProfiles U z P Hs rs
    ({s | g s < 4 * rs}, {y | G y < rs}) r₀ g G
    (fun t => C * t ^ (3 / 2 : ℝ))
  unfold GKEK.DiffProfiles
  refine ⟨hr₀, hgConvex, hGConvex, hgNonneg, hGNonneg, hgZero, hGZero,
    hBoundg, hBoundG, hHs, hωMono, hωNonneg, hωZero, hωLittle, hProfileBound,
    hrspos, h4rslt, hIccSmall, rfl⟩

end GKEK.Internal.Examples.Quadratic

end

