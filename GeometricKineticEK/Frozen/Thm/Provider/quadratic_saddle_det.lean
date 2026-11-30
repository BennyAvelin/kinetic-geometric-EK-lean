/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import Mathlib
public import GeometricKineticEK.Frozen.Defs.Pos
public import GeometricKineticEK.Frozen.Defs.Phase
public import GeometricKineticEK.Frozen.Defs.qsRate
public import GeometricKineticEK.Frozen.Defs.qsNormal
public import GeometricKineticEK.Frozen.Defs.qsDiff
public import GeometricKineticEK.Frozen.Defs.qsTransverseMatrix
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticBlockForm
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticInitialInertia
public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticChartIdentities

/-!
# Provider for the frozen anchor `GKEK.quadratic_saddle_det`

The provider proves `GKEK.Internal.quadratic_saddle_det` with the type of the frozen anchor
`GeometricKineticEK/Frozen/Thm/quadratic_saddle_det.lean`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Set Asymptotics GKEK
open scoped ENNReal NNReal Laplacian
open scoped Matrix

namespace GKEK.Internal

variable {d : ℕ}

private theorem quadraticSaddleDet_hess_pos_on_normal (hd : 0 < d) (γ : ℝ)
    (hγ : 0 < γ) (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : Pos d)
    (hA : MorseIndexOne A lam1 e) (v : Phase d) (hv : v ≠ 0)
    (hvn : inner ℝ (qsNormal γ lam1 e) v = 0) :
    hamHessForm A v > 0 := by
  have hID :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticChartIdentities hd γ hγ A lam1 e hA
  have hμ : 0 < qsRate γ lam1 := hID.1
  have hμr : qsRate γ lam1 * qsTilt γ lam1 = lam1 := hID.2.2.2.2.1
  have he : ‖e‖ = 1 := hA.2.2.1
  have hee : inner ℝ e e = 1 := by
    rw [real_inner_self_eq_norm_sq, he]
    norm_num
  let α : ℝ := inner ℝ v.q e
  let β : ℝ := inner ℝ v.p e
  let r : ℝ := qsTilt γ lam1
  let c : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹
  let q0 : Pos d := v.q - α • e
  have hq0inner : inner ℝ q0 e = 0 := by
    simp only [q0, inner_sub_left, inner_smul_left]
    rw [hee]
    simp [α]
  have hq0dot : WithLp.ofLp q0 ⬝ᵥ WithLp.ofLp e = 0 := by
    have hh := EuclideanSpace.inner_eq_star_dotProduct q0 e
    simp only [star_trivial] at hh
    rw [dotProduct_comm] at hh
    rw [hq0inner] at hh
    exact hh.symm
  have hed : WithLp.ofLp e ⬝ᵥ WithLp.ofLp e = 1 := by
    have hh := EuclideanSpace.inner_eq_star_dotProduct e e
    simp only [star_trivial] at hh
    exact hh.symm.trans hee
  have hqrepr : WithLp.ofLp v.q = WithLp.ofLp q0 + α • WithLp.ofLp e := by
    simp only [q0, WithLp.ofLp_sub, WithLp.ofLp_smul]
    exact (sub_add_cancel _ _).symm
  have hAeig : A *ᵥ WithLp.ofLp e = -lam1 • WithLp.ofLp e := hA.2.2.2.1
  have hcrossLeft :
      WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp e = 0 := by
    rw [hAeig, dotProduct_smul, hq0dot]
    simp
  have hcrossRight :
      WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp q0 = 0 := by
    calc
      WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp q0 =
          (A.transpose *ᵥ WithLp.ofLp e) ⬝ᵥ WithLp.ofLp q0 := by
            rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (A *ᵥ WithLp.ofLp e) ⬝ᵥ WithLp.ofLp q0 := by rw [hA.1.eq]
      _ = (-lam1 • WithLp.ofLp e) ⬝ᵥ WithLp.ofLp q0 := by rw [hAeig]
      _ = 0 := by
        rw [dotProduct_comm, dotProduct_smul, hq0dot]
        simp
  have haddLeft (x y z : Fin d → ℝ) :
      (x + y) ⬝ᵥ z = x ⬝ᵥ z + y ⬝ᵥ z := by
    calc
      (x + y) ⬝ᵥ z = z ⬝ᵥ (x + y) := dotProduct_comm _ _
      _ = z ⬝ᵥ x + z ⬝ᵥ y := dotProduct_add _ _ _
      _ = x ⬝ᵥ z + y ⬝ᵥ z := by rw [dotProduct_comm z x, dotProduct_comm z y]
  have hsmulLeft (a : ℝ) (x y : Fin d → ℝ) :
      (a • x) ⬝ᵥ y = a * (x ⬝ᵥ y) := by
    calc
      (a • x) ⬝ᵥ y = y ⬝ᵥ (a • x) := dotProduct_comm _ _
      _ = a • (y ⬝ᵥ x) := dotProduct_smul _ _ _
      _ = a * (x ⬝ᵥ y) := by rw [dotProduct_comm y x, smul_eq_mul]
  have hExpand (x y u w : Fin d → ℝ) (s t : ℝ) :
      (x + s • y) ⬝ᵥ (u + t • w) =
        x ⬝ᵥ u + t * (x ⬝ᵥ w) + s * (y ⬝ᵥ u) + s * t * (y ⬝ᵥ w) := by
    calc
      (x + s • y) ⬝ᵥ (u + t • w) =
          x ⬝ᵥ (u + t • w) + s * (y ⬝ᵥ (u + t • w)) := by
            rw [haddLeft, hsmulLeft]
      _ = x ⬝ᵥ u + t * (x ⬝ᵥ w) +
          s * (y ⬝ᵥ u + t * (y ⬝ᵥ w)) := by
            rw [dotProduct_add, dotProduct_smul, dotProduct_add, dotProduct_smul]
            simp only [smul_eq_mul]
      _ = x ⬝ᵥ u + t * (x ⬝ᵥ w) + s * (y ⬝ᵥ u) + s * t * (y ⬝ᵥ w) := by ring
  have hqsplit :
      WithLp.ofLp v.q ⬝ᵥ A *ᵥ WithLp.ofLp v.q =
        WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp q0 - lam1 * α ^ 2 := by
    calc
      _ = (WithLp.ofLp q0 + α • WithLp.ofLp e) ⬝ᵥ
          (A *ᵥ WithLp.ofLp q0 + α • (A *ᵥ WithLp.ofLp e)) := by
            rw [hqrepr, Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp q0 +
          α * (WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp e) +
          α * (WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp q0) +
          α ^ 2 * (WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp e) := by
            calc
              _ = WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp q0 +
                  α * (WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp e) +
                  α * (WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp q0) +
                  α * α * (WithLp.ofLp e ⬝ᵥ A *ᵥ WithLp.ofLp e) :=
                hExpand (WithLp.ofLp q0) (WithLp.ofLp e)
                  (A *ᵥ WithLp.ofLp q0) (A *ᵥ WithLp.ofLp e) α α
              _ = _ := by ring
      _ = WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp q0 - lam1 * α ^ 2 := by
            rw [hcrossLeft, hcrossRight, hAeig, dotProduct_smul, hed]
            ring
  have hnormal : inner ℝ (qsNormal γ lam1 e) v = c * (r * α + β) := by
    simp [qsNormal, r, c, α, β, Phase.mk, Phase.q, Phase.p,
      WithLp.prod_inner_apply, inner_smul_left, real_inner_comm]
  have hc : c ≠ 0 := by
    apply inv_ne_zero
    exact ne_of_gt (Real.sqrt_pos.2 (by positivity))
  have hβ : β = -r * α := by
    have hz : c * (r * α + β) = 0 := by rw [← hnormal]; exact hvn
    rcases mul_eq_zero.mp hz with hc0 | hz
    · exact (hc hc0).elim
    · linarith
  have hrμ : qsRate γ lam1 < r := by
    dsimp [r, qsTilt]
    linarith [hγ]
  have hrpos : 0 < r := lt_trans hμ hrμ
  have hcoef : 0 < r ^ 2 - lam1 := by
    rw [← hμr]
    nlinarith only [hrμ, hrpos, hμ]
  have hβbound : |β| ≤ ‖v.p‖ := by
    have hh := abs_real_inner_le_norm v.p e
    simpa [β, he] using hh
  have hβsq : β ^ 2 ≤ ‖v.p‖ ^ 2 := by
    have hh := (sq_le_sq₀ (abs_nonneg β) (norm_nonneg v.p)).2 hβbound
    simpa only [sq_abs] using hh
  have hrem : 0 ≤ ‖v.p‖ ^ 2 - β ^ 2 := sub_nonneg.mpr hβsq
  have htotal : hamHessForm A v =
      WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp q0 +
        (r ^ 2 - lam1) * α ^ 2 + (‖v.p‖ ^ 2 - β ^ 2) := by
    rw [hamHessForm, hqsplit, hβ]
    ring
  by_cases hq0 : q0 ≠ 0
  · have hpos := hA.2.2.2.2 q0 hq0inner hq0
    rw [htotal]
    nlinarith only [hpos, hcoef, sq_nonneg α, hrem]
  · have hq0zero : q0 = 0 := by simpa using hq0
    by_cases hα : α ≠ 0
    · rw [htotal]
      have hsq : 0 < α ^ 2 := sq_pos_of_ne_zero hα
      have hqform : WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp q0 = 0 := by
        rw [hq0zero]
        simp
      rw [hqform]
      nlinarith only [hcoef, hsq, hrem]
    · have hαzero : α = 0 := by simpa using hα
      have hqzero : v.q = 0 := by
        have h := sub_eq_zero.mp (show v.q - α • e = 0 by simpa [q0] using hq0zero)
        rw [hαzero, zero_smul] at h
        exact h
      have hβzero : β = 0 := by rw [hβ, hαzero]; ring
      have hpne : v.p ≠ 0 := by
        intro hp
        apply hv
        apply (WithLp.ext_iff (p := 2)).2
        exact Prod.ext hqzero hp
      have hnorm : 0 < ‖v.p‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hpne)
      calc
        hamHessForm A v =
            WithLp.ofLp q0 ⬝ᵥ A *ᵥ WithLp.ofLp q0 +
              (r ^ 2 - lam1) * α ^ 2 + (‖v.p‖ ^ 2 - β ^ 2) := htotal
        _ = ‖v.p‖ ^ 2 := by simp [hq0zero, hαzero, hβzero]
        _ > 0 := hnorm

/-- The determinant step in the proof of Proposition (prop:ek-quadratic). The transverse Hessian is
positive definite and has determinant `(a / μ) |det A|`. -/
theorem quadratic_saddle_det {d : ℕ} (hd0 : 0 < d) (γ : ℝ) (hγ : 0 < γ)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : Pos d)
    (hA : MorseIndexOne A lam1 e)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] Phase d)
    (hE : ∀ y, inner ℝ (qsNormal γ lam1 e) (E y) = 0) :
    (qsTransverseMatrix A E).PosDef ∧
      (qsTransverseMatrix A E).det = qsDiff γ lam1 / qsRate γ lam1 * |A.det| := by
  let μ : ℝ := qsRate γ lam1
  let a : ℝ := qsDiff γ lam1
  let B : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ :=
    qsTransverseMatrix A E
  have hID :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticChartIdentities hd0 γ hγ A lam1 e hA
  have hμ : 0 < μ := hID.1
  have ha : 0 < a := hID.2.1
  have hBlock :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticBlockForm hd0 γ hγ A lam1 e hA E hE
  have hBsymm : Matrix.IsSymm B := hBlock.2.1
  have hBquad : ∀ y,
      WithLp.ofLp y ⬝ᵥ B *ᵥ WithLp.ofLp y = hamHessForm A (E y) := hBlock.2.2.1
  have hBpos : B.PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos hBsymm
    intro y hy
    have hq : y ⬝ᵥ B *ᵥ y = hamHessForm A (E (WithLp.toLp 2 y)) := by
      simpa only [WithLp.ofLp_toLp, star_trivial] using hBquad (WithLp.toLp 2 y)
    have hpos : 0 < y ⬝ᵥ B *ᵥ y := by
      rw [hq]
      exact quadraticSaddleDet_hess_pos_on_normal hd0 γ hγ A lam1 e hA
        (E (WithLp.toLp 2 y))
        (by
          intro h
          apply hy
          apply WithLp.toLp_injective 2
          apply E.injective
          simpa using h)
        (hE (WithLp.toLp 2 y))
    change 0 < y ⬝ᵥ B *ᵥ y
    exact hpos
  have hInit :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticInitialInertia hd0 A lam1 e hA
  rcases hInit with ⟨_, _, _, _, _, _, _, _, hAabs, _⟩
  rcases hBlock.2.2.2 with ⟨P, _, _, hdetSq, _, hdetProduct⟩
  have hdetBlock : (-μ / a) * B.det = -|A.det| := by
    calc
      (-μ / a) * B.det = A.det *
          (GKEK.Internal.Assembly.ekChartDeterminant hd0 P) ^ 2 := hdetProduct
      _ = A.det := by rw [hdetSq]; ring
      _ = -|A.det| := hAabs
  have hdet : B.det = (a / μ) * |A.det| := by
    have ha0 : a ≠ 0 := ne_of_gt ha
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    apply (mul_left_cancel₀ (show -μ / a ≠ 0 by exact div_ne_zero (neg_ne_zero.mpr hμ0) ha0))
    calc
      (-μ / a) * B.det = -|A.det| := hdetBlock
      _ = (-μ / a) * ((a / μ) * |A.det|) := by
        field_simp [ha0, hμ0]
  change B.PosDef ∧ B.det = qsDiff γ lam1 / qsRate γ lam1 * |A.det|
  exact ⟨hBpos, hdet⟩

end GKEK.Internal

end
