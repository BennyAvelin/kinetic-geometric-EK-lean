/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.PropEkQuadraticChartIdentities
public import GeometricKineticEK.Frozen.Defs.qsTransverseMatrix
public import GeometricKineticEK.Frozen.Defs.DiffChart

/-!
# Block form of the Hamiltonian Hessian in the quadratic saddle chart
-/

@[expose] public section

namespace GKEK.Internal.Examples.Quadratic

open scoped Matrix

private theorem ekBlockBasisMapReindex
    {ι ι' : Type*}
    {R : Type*} [Semiring R] {V W : Type*} [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (b : Module.Basis ι R V) (e : ι ≃ ι')
    (L : V ≃ₗ[R] W) : (b.map L).reindex e = (b.reindex e).map L := by
  ext i
  simp [Module.Basis.reindex_apply, Module.Basis.map_apply]

private noncomputable def ekBlockPhaseBasis (d : ℕ) :
    OrthonormalBasis (Fin (2 * d)) ℝ (GKEK.Phase d) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).prod
    (EuclideanSpace.basisFun (Fin d) ℝ)).reindex
      (GKEK.Internal.Assembly.ekPhaseCoordinateIndexEquiv d)

private noncomputable def ekBlockChartBasis (d : ℕ) (hd : 0 < d) :
    OrthonormalBasis (Fin (2 * d)) ℝ (GKEK.Chart (2 * d - 1)) :=
  ((OrthonormalBasis.singleton Unit ℝ).prod
    (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ)).reindex
      (GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd)

private theorem ekBlockPhaseBasis_eq (d : ℕ) :
    (ekBlockPhaseBasis d).toBasis = GKEK.Internal.Assembly.ekPhaseCoordinateBasis d := by
  simp only [ekBlockPhaseBasis, OrthonormalBasis.reindex_toBasis,
    OrthonormalBasis.prod, Module.Basis.toBasis_toOrthonormalBasis]
  rw [ekBlockBasisMapReindex]
  rfl

private theorem ekBlockChartBasis_eq (d : ℕ) (hd : 0 < d) :
    (ekBlockChartBasis d hd).toBasis = GKEK.Internal.Assembly.ekChartCoordinateBasis d hd := by
  simp only [ekBlockChartBasis, OrthonormalBasis.reindex_toBasis,
    OrthonormalBasis.prod, Module.Basis.toBasis_toOrthonormalBasis]
  rw [ekBlockBasisMapReindex]
  rw [OrthonormalBasis.toBasis_singleton]
  rfl

private noncomputable def ekBlockPhaseProductBasis (d : ℕ) :
    Module.Basis (Fin d ⊕ Fin d) ℝ (GKEK.Phase d) :=
  ((EuclideanSpace.basisFun (Fin d) ℝ).prod
    (EuclideanSpace.basisFun (Fin d) ℝ)).toBasis

private noncomputable def ekBlockChartProductBasis (d : ℕ) :
    Module.Basis (Unit ⊕ Fin (2 * d - 1)) ℝ (GKEK.Chart (2 * d - 1)) :=
  ((OrthonormalBasis.singleton Unit ℝ).prod
    (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ)).toBasis

private theorem ekBlockBilinMatrixReindex {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis ι ℝ V) (e : ι ≃ κ) (B : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm.toMatrix (b.reindex e) B =
      (LinearMap.BilinForm.toMatrix b B).reindex e e := by
  ext i j
  simp [LinearMap.BilinForm.toMatrix_apply, Module.Basis.reindex_apply,
    Matrix.reindex_apply]

private noncomputable def ekBlockOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    GKEK.Phase d →ₗ[ℝ] GKEK.Phase d := by
  let e := WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)
  let D : GKEK.Pos d × GKEK.Pos d →ₗ[ℝ] GKEK.Pos d × GKEK.Pos d :=
    (Matrix.toEuclideanLin A).prodMap
      (LinearMap.id : GKEK.Pos d →ₗ[ℝ] GKEK.Pos d)
  exact e.symm.toLinearMap.comp (D.comp e.toLinearMap)

private theorem ekBlockOperator_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Phase d) :
    ekBlockOperator A x =
      GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext
  · apply (WithLp.ext_iff (p := 2)).2
    simp [ekBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  · apply (WithLp.ext_iff (p := 2)).2
    simp [ekBlockOperator, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply]

private theorem inner_ekBlockOperator {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : GKEK.Phase d) :
    inner ℝ x (ekBlockOperator A y) =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ x.q (ekBlockOperator A y).q +
      inner ℝ x.p (ekBlockOperator A y).p = _
  rw [ekBlockOperator_apply]
  simp only [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, WithLp.ofLp_toLp]
  congr 1
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [dotProduct_comm]

private noncomputable def ekBlockInnerForm {d : ℕ} :
    LinearMap.BilinForm ℝ (GKEK.Phase d) where
  toFun x := (innerSL ℝ x).toLinearMap
  map_add' x y := by
    ext z
    simp
  map_smul' c x := by
    ext z
    simp

private noncomputable def ekBlockHessianForm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) : LinearMap.BilinForm ℝ (GKEK.Phase d) :=
  ekBlockInnerForm.comp LinearMap.id (ekBlockOperator A)

private theorem ekBlockHessianForm_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x y : GKEK.Phase d) :
    ekBlockHessianForm A x y =
      WithLp.ofLp x.q ⬝ᵥ A *ᵥ WithLp.ofLp y.q + inner ℝ x.p y.p := by
  exact inner_ekBlockOperator A x y

private theorem ekBlockHessianForm_innerOperator {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x y : GKEK.Phase d) :
    ekBlockHessianForm A x y = inner ℝ x (ekBlockOperator A y) := by
  simp [ekBlockHessianForm, ekBlockInnerForm, LinearMap.BilinForm.comp]

private theorem ekBlockHessianForm_eq_ham {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Phase d) : ekBlockHessianForm A x x = GKEK.hamHessForm A x := by
  rw [ekBlockHessianForm_apply]
  simp [GKEK.hamHessForm]

private theorem ekBlockPhaseMatrix_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    LinearMap.BilinForm.toMatrix (ekBlockPhaseProductBasis d) (ekBlockHessianForm A) =
      Matrix.fromBlocks A 0 0 1 := by
  ext i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
        simp [ekBlockPhaseProductBasis, OrthonormalBasis.prod_apply,
          LinearMap.BilinForm.toMatrix_apply, ekBlockHessianForm_apply,
          EuclideanSpace.basisFun_apply, GKEK.Phase.q, GKEK.Phase.p]
    | inr j =>
        simp [ekBlockPhaseProductBasis, OrthonormalBasis.prod_apply,
          LinearMap.BilinForm.toMatrix_apply, ekBlockHessianForm_apply,
          EuclideanSpace.basisFun_apply, GKEK.Phase.q, GKEK.Phase.p]
  | inr i =>
    cases j with
    | inl j =>
        simp [ekBlockPhaseProductBasis, OrthonormalBasis.prod_apply,
          LinearMap.BilinForm.toMatrix_apply, ekBlockHessianForm_apply,
          EuclideanSpace.basisFun_apply, GKEK.Phase.q, GKEK.Phase.p]
    | inr j =>
        simp [ekBlockPhaseProductBasis, OrthonormalBasis.prod_apply,
          LinearMap.BilinForm.toMatrix_apply, ekBlockHessianForm_apply,
          EuclideanSpace.basisFun_apply, GKEK.Phase.q, GKEK.Phase.p,
          EuclideanSpace.inner_eq_star_dotProduct, Pi.single_apply,
          Matrix.one_apply]

private theorem ekBlockHessianForm_symm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsSymm) (x y : GKEK.Phase d) :
    ekBlockHessianForm A x y = ekBlockHessianForm A y x := by
  rw [ekBlockHessianForm_apply, ekBlockHessianForm_apply]
  have hq (u v : GKEK.Pos d) :
      WithLp.ofLp u ⬝ᵥ A *ᵥ WithLp.ofLp v =
        WithLp.ofLp v ⬝ᵥ A *ᵥ WithLp.ofLp u := by
    calc
      WithLp.ofLp u ⬝ᵥ A *ᵥ WithLp.ofLp v =
          Matrix.vecMul (WithLp.ofLp u) A ⬝ᵥ WithLp.ofLp v :=
        Matrix.dotProduct_mulVec _ _ _
      _ = A.transpose *ᵥ WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
        rw [← Matrix.mulVec_transpose]
      _ = A *ᵥ WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by rw [hA.eq]
      _ = WithLp.ofLp v ⬝ᵥ A *ᵥ WithLp.ofLp u := by
        simp only [dotProduct]
        exact Finset.sum_congr rfl fun i _ => by ring
  rw [hq]
  rw [real_inner_comm (x.p) (y.p)]

private theorem ekBlockFrameMap_inner {d : ℕ} (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hn : ‖n‖ = 1) (hE : ∀ y, inner ℝ n (E y) = 0) :
    ∀ c c' : GKEK.Chart (2 * d - 1),
      inner ℝ (GKEK.Internal.Assembly.ekFrameMap n E c)
        (GKEK.Internal.Assembly.ekFrameMap n E c') = inner ℝ c c' := by
  intro c c'
  let s := (WithLp.ofLp c).1
  let y := (WithLp.ofLp c).2
  let t := (WithLp.ofLp c').1
  let y' := (WithLp.ofLp c').2
  have hc : inner ℝ c c' = s * t + inner ℝ y y' := by
    simp [WithLp.prod_inner_apply, s, y, t, y']
    ring
  have hnn : inner ℝ n n = 1 := by simp [hn]
  have hEn (u : EuclideanSpace ℝ (Fin (2 * d - 1))) : inner ℝ (E u) n = 0 := by
    rw [real_inner_comm, hE]
  have hF (c : GKEK.Chart (2 * d - 1)) :
      GKEK.Internal.Assembly.ekFrameMap n E c =
        (WithLp.ofLp c).1 • n + E (WithLp.ofLp c).2 := by
    simp [GKEK.Internal.Assembly.ekFrameMap]
  rw [hF c, hF c']
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
  rw [hE y', hEn y, E.inner_map_map, hnn, hc]
  simp [s, y, t, y']
  ring

private theorem ekBlockChartShear {d : ℕ} (n w : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hn : ‖n‖ = 1) (hnw : inner ℝ n w = 1)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y) :
    ∃ S : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Chart (2 * d - 1),
      P.toLinearMap = (GKEK.Internal.Assembly.ekFrameMap n E).comp S.toLinearMap ∧
        S.det = 1 := by
  have hcoord : ∀ c, (WithLp.ofLp c).1 = inner ℝ n (P c) := by
    intro c
    rw [← (WithLp.toLp_ofLp (p := 2) c), hP]
    simp [inner_add_right, inner_smul_right, hnw, hE]
  have hfirst0 : (WithLp.ofLp (P.symm (w - n))).1 = 0 := by
    rw [hcoord, P.apply_symm_apply]
    simp [inner_sub_right, hnw, hn]
  let y₀ : EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    (WithLp.ofLp (P.symm (w - n))).2
  have hc₀ : WithLp.toLp 2 (0, y₀) = P.symm (w - n) := by
    have hpair : (0, y₀) = WithLp.ofLp (P.symm (w - n)) := Prod.ext hfirst0.symm rfl
    rw [hpair, WithLp.toLp_ofLp]
  have hEy₀ : E y₀ = w - n := by
    have hP₀ := hP 0 y₀
    have hvalue : P (WithLp.toLp 2 (0, y₀)) = E y₀ := by simpa using hP₀
    rw [← hvalue, hc₀, P.apply_symm_apply]
  let F : GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d :=
    GKEK.Internal.Assembly.ekFrameMap n E
  let ell : GKEK.Chart (2 * d - 1) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).toLinearMap
  let v : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (0, y₀)
  have hv : ell v = 0 := by simp [ell, v]
  let S : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Chart (2 * d - 1) :=
    LinearEquiv.transvection hv
  have hFv : F v = w - n := by simp [F, v, GKEK.Internal.Assembly.ekFrameMap, hEy₀]
  have hFc (c : GKEK.Chart (2 * d - 1)) :
      F c = (WithLp.ofLp c).1 • n + E (WithLp.ofLp c).2 := by
    simp [F, GKEK.Internal.Assembly.ekFrameMap]
  have hPcomp : P.toLinearMap = F.comp S.toLinearMap := by
    ext c
    change P c = F (S c)
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    have hPc : P c = s • w + E y := by rw [hc]; exact hP s y
    rw [hPc, LinearEquiv.transvection.apply, F.map_add, F.map_smul, hFc, hFv]
    change s • w + E y = (s • n + E y) + ell c • (w - n)
    have hell : ell c = s := by simp [ell, s]
    rw [hell]
    module
  exact ⟨S, hPcomp, by simp [S, LinearEquiv.transvection.det_eq_one hv]⟩

private theorem ekBlockHessianMatrix_eq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    GKEK.qsTransverseMatrix A E =
      LinearMap.BilinForm.toMatrix
        (EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis
        ((ekBlockHessianForm A).comp E.toLinearMap E.toLinearMap) := by
  ext i j
  simp [GKEK.qsTransverseMatrix, ekBlockHessianForm_apply,
    EuclideanSpace.basisFun_apply]

private theorem ekBlockBasisCoordinates {d : ℕ}
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.symm
      (WithLp.ofLp y) = y := by
  apply ((EuclideanSpace.basisFun (Fin (2 * d - 1)) ℝ).toBasis).equivFun.injective
  ext i
  simp [EuclideanSpace.basisFun_repr]

private theorem ekBlockBilinearSymm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsSymm) (x y : GKEK.Phase d) :
    ekBlockHessianForm A x y = ekBlockHessianForm A y x :=
  ekBlockHessianForm_symm A hA x y

private theorem ekBlockTransverseMatrixIsSymm {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d) :
    (GKEK.qsTransverseMatrix A E).IsSymm := by
  rw [Matrix.IsSymm]
  ext i j
  rw [ekBlockHessianMatrix_eq]
  simp only [Matrix.transpose_apply, LinearMap.BilinForm.toMatrix_apply]
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change ekBlockHessianForm A (E (EuclideanSpace.single j 1))
      (E (EuclideanSpace.single i 1)) =
    ekBlockHessianForm A (E (EuclideanSpace.single i 1))
      (E (EuclideanSpace.single j 1))
  exact ekBlockBilinearSymm A hA (E (EuclideanSpace.single j 1))
    (E (EuclideanSpace.single i 1))

private theorem ekBlockTransverseQuadratic {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
    WithLp.ofLp y ⬝ᵥ GKEK.qsTransverseMatrix A E *ᵥ WithLp.ofLp y =
      GKEK.hamHessForm A (E y) := by
  rw [ekBlockHessianMatrix_eq]
  rw [LinearMap.BilinForm.dotProduct_toMatrix_mulVec]
  rw [ekBlockBasisCoordinates]
  exact ekBlockHessianForm_eq_ham A (E y)

private theorem ekBlockFrameDeterminant_sq {d : ℕ} (hd : 0 < d)
    (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hn : ‖n‖ = 1) (hE : ∀ y, inner ℝ n (E y) = 0) :
    (GKEK.Internal.Assembly.ekFrameDeterminant hd n E) ^ 2 = 1 := by
  let F := GKEK.Internal.Assembly.ekFrameMap n E
  let FI : GKEK.Chart (2 * d - 1) →ₗᵢ[ℝ] GKEK.Phase d :=
    F.isometryOfInner (ekBlockFrameMap_inner n E hn hE)
  have hnorm : F.normDet = 1 := by simpa [FI, F] using FI.normDet_eq_one
  have hmat := F.normDet_eq_norm_det_toMatrix
    (ekBlockChartBasis d hd) (ekBlockPhaseBasis d)
  rw [ekBlockChartBasis_eq, ekBlockPhaseBasis_eq] at hmat
  have habs : |GKEK.Internal.Assembly.ekFrameDeterminant hd n E| = 1 := by
    calc
      |GKEK.Internal.Assembly.ekFrameDeterminant hd n E| =
          ‖(LinearMap.toMatrix (GKEK.Internal.Assembly.ekChartCoordinateBasis d hd)
            (GKEK.Internal.Assembly.ekPhaseCoordinateBasis d) F).det‖ := by
              simp [GKEK.Internal.Assembly.ekFrameDeterminant, F, Real.norm_eq_abs]
      _ = F.normDet := hmat.symm
      _ = 1 := hnorm
  calc
    (GKEK.Internal.Assembly.ekFrameDeterminant hd n E) ^ 2 =
        |GKEK.Internal.Assembly.ekFrameDeterminant hd n E| ^ 2 := (sq_abs _).symm
    _ = 1 := by rw [habs]; norm_num

set_option linter.style.haveILetI false in
/-- Block form of the quadratic saddle Hessian (the block form step in the proof of Proposition
(prop:ek-quadratic)). -/
theorem propEkQuadraticBlockForm {d : ℕ} (hd : 0 < d) (γ : ℝ) (hγ : 0 < γ)
    (A : Matrix (Fin d) (Fin d) ℝ) (lam1 : ℝ) (e : GKEK.Pos d)
    (hA : GKEK.MorseIndexOne A lam1 e)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (hE : ∀ y, inner ℝ (GKEK.qsNormal γ lam1 e) (E y) = 0) :
    let μ := GKEK.qsRate γ lam1
    let a := GKEK.qsDiff γ lam1
    let n := GKEK.qsNormal γ lam1 e
    let Bstar := GKEK.qsTransverseMatrix A E
    Set.range E = {v | inner ℝ n v = 0} ∧ Matrix.IsSymm Bstar ∧
      (∀ y, WithLp.ofLp y ⬝ᵥ Bstar *ᵥ WithLp.ofLp y = GKEK.hamHessForm A (E y)) ∧
      ∃ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
        GKEK.DiffChart γ n E P a ∧
        GKEK.Internal.Assembly.ekChartDeterminant hd P =
          GKEK.Internal.Assembly.ekFrameDeterminant hd n E ∧
        (GKEK.Internal.Assembly.ekChartDeterminant hd P) ^ 2 = 1 ∧
        (∀ s y, (1 / 2) * GKEK.hamHessForm A
            (P (WithLp.toLp 2 (s, y))) =
          -(μ / (2 * a)) * s ^ 2 + (1 / 2) * GKEK.hamHessForm A (E y)) ∧
        (-μ / a) * Bstar.det =
          A.det * (GKEK.Internal.Assembly.ekChartDeterminant hd P) ^ 2 := by
  let μ : ℝ := GKEK.qsRate γ lam1
  let a : ℝ := GKEK.qsDiff γ lam1
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  let Bstar : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ :=
    GKEK.qsTransverseMatrix A E
  let Dstar : GKEK.Phase d → GKEK.Phase d := fun x =>
    GKEK.Phase.mk (WithLp.toLp 2 (A *ᵥ WithLp.ofLp x.q)) x.p
  have hID :=
    GKEK.Internal.Examples.Quadratic.propEkQuadraticChartIdentities hd γ hγ A lam1 e hA
  have hn := hID.2.2.1
  have hnp := hID.2.2.2.1
  have hDw := hID.2.2.2.2.2.2.1
  have hnw := hID.2.2.2.2.2.2.2.1
  have hww := hID.2.2.2.2.2.2.2.2.1
  have horth := hID.2.2.2.2.2.2.2.2.2
  let w : GKEK.Phase d := a⁻¹ • GKEK.Mγ γ n
  let F : GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d :=
    GKEK.Internal.Assembly.ekFrameMap w E
  have hcoord' (s : ℝ) (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      inner ℝ n (s • w + E y) = s := by
    rw [inner_add_right, inner_smul_right, hnw, hE y]
    ring
  have hFinj : Function.Injective F := by
    intro c c' hcc
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    let s' := (WithLp.ofLp c').1
    let y' := (WithLp.ofLp c').2
    change s • w + E y = s' • w + E y' at hcc
    have hs : s = s' := by
      have hh := congrArg (fun x : GKEK.Phase d => inner ℝ n x) hcc
      rw [hcoord' s y, hcoord' s' y'] at hh
      exact hh
    have hyE : E y = E y' := by rw [hs] at hcc; exact add_left_cancel hcc
    have hy : y = y' := E.injective hyE
    apply (WithLp.ext_iff (p := 2)).2
    exact Prod.ext hs hy
  have hchartRank :
      Module.finrank ℝ (GKEK.Chart (2 * d - 1)) = (2 * d - 1) + 1 := by
    calc
      _ = Module.finrank ℝ
          (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1))) :=
        (WithLp.linearEquiv 2 ℝ
          (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).finrank_eq
      _ = 1 + (2 * d - 1) := by simp [Module.finrank_prod]
      _ = (2 * d - 1) + 1 := by omega
  have hphaseRank :
      Module.finrank ℝ (GKEK.Phase d) = (2 * d - 1) + 1 := by
    calc
      _ = Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = d + d := by simp [GKEK.Pos, Module.finrank_prod]
      _ = (2 * d - 1) + 1 := by omega
  have hdim : Module.finrank ℝ (GKEK.Chart (2 * d - 1)) =
      Module.finrank ℝ (GKEK.Phase d) := by rw [hchartRank, hphaseRank]
  have hFsurj : Function.Surjective F :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hFinj
  letI instQuadraticBlockContinuousSMulPhase :
      ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul
  letI instQuadraticBlockContinuousSMulChart :
      ContinuousSMul ℝ (GKEK.Chart (2 * d - 1)) := IsBoundedSMul.continuousSMul
  let P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d :=
    (LinearEquiv.ofBijective F ⟨hFinj, hFsurj⟩).toContinuousLinearEquiv
  have hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y := by
    intro s y
    change GKEK.Internal.Assembly.ekFrameMap w E (WithLp.toLp 2 (s, y)) = _
    simp [GKEK.Internal.Assembly.ekFrameMap]
  have hcoord (c : GKEK.Chart (2 * d - 1)) :
      (WithLp.ofLp c).1 = inner ℝ n (P c) := by
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    rw [hc, hP]
    exact (hcoord' s y).symm
  have hrange : Set.range E = {v | inner ℝ n v = 0} := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      exact hE y
    · intro hv
      obtain ⟨c, hc⟩ := hFsurj v
      let s := (WithLp.ofLp c).1
      let y := (WithLp.ofLp c).2
      have hcPair : c = WithLp.toLp 2 (s, y) := by
        apply (WithLp.ext_iff (p := 2)).2
        exact Prod.ext rfl rfl
      have hPc : P c = s • w + E y := by rw [hcPair]; exact hP s y
      have hPcEq : P c = v := hc
      have hs : s = 0 := by
        calc
          s = inner ℝ n (P c) := hcoord c
          _ = inner ℝ n v := by rw [hPcEq]
          _ = 0 := hv
      refine ⟨y, ?_⟩
      rw [← hPcEq, hPc, hs]
      simp
  have hsymm : Matrix.IsSymm Bstar :=
    ekBlockTransverseMatrixIsSymm A hA.1 E
  have hquad : ∀ y, WithLp.ofLp y ⬝ᵥ Bstar *ᵥ WithLp.ofLp y =
      GKEK.hamHessForm A (E y) := by
    intro y
    exact ekBlockTransverseQuadratic A E y
  have hpSq : ‖n.p‖ ^ 2 = (1 + GKEK.qsTilt γ lam1 ^ 2)⁻¹ := by
    have hrad : 0 ≤ 1 + GKEK.qsTilt γ lam1 ^ 2 := by positivity
    have hsqrt : Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2) ^ 2 =
        1 + GKEK.qsTilt γ lam1 ^ 2 := Real.sq_sqrt hrad
    simp only [n, GKEK.Phase.p, GKEK.qsNormal, GKEK.Phase.mk,
      WithLp.ofLp_smul, Prod.smul_mk, norm_smul, norm_inv,
      Real.norm_eq_abs, hA.2.2.1, mul_one, inv_pow, sq_abs, inv_inj]
    exact hsqrt
  have hDiffChart : GKEK.DiffChart γ n E P a := by
    refine ⟨hn, hnp, hE, ?_, ?_⟩
    · change GKEK.qsDiff γ lam1 = γ * ‖n.p‖ ^ 2
      rw [hpSq]
      rfl
    · simpa [w] using hP
  have hdetEq : GKEK.Internal.Assembly.ekChartDeterminant hd P =
      GKEK.Internal.Assembly.ekFrameDeterminant hd n E := by
    obtain ⟨S, hPcomp, hSdet⟩ := ekBlockChartShear n w E P hn hnw hE hP
    let Bc := GKEK.Internal.Assembly.ekChartCoordinateBasis d hd
    let Bp := GKEK.Internal.Assembly.ekPhaseCoordinateBasis d
    have hmat : LinearMap.toMatrix Bc Bp P.toLinearMap =
        LinearMap.toMatrix Bc Bp (GKEK.Internal.Assembly.ekFrameMap n E) *
          LinearMap.toMatrix Bc Bc S.toLinearMap := by
      rw [hPcomp]
      exact LinearMap.toMatrix_comp Bc Bc Bp
        (GKEK.Internal.Assembly.ekFrameMap n E) S.toLinearMap
    unfold GKEK.Internal.Assembly.ekChartDeterminant
      GKEK.Internal.Assembly.ekFrameDeterminant
    rw [hmat, Matrix.det_mul, LinearMap.det_toMatrix Bc S.toLinearMap,
      ← LinearEquiv.coe_det S, hSdet]
    simp [Bc, Bp]
  have hframeSq := ekBlockFrameDeterminant_sq hd n E hn hE
  have hdetSq : (GKEK.Internal.Assembly.ekChartDeterminant hd P) ^ 2 = 1 := by
    rw [hdetEq]
    exact hframeSq
  have hDstar : ekBlockOperator A w = -(μ / a) • n := by
    rw [ekBlockOperator_apply]
    change Dstar w = -(μ / a) • n
    simpa [μ, a, n, w] using hDw
  have hcrossRight (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      ekBlockHessianForm A (E y) w = 0 := by
    have hinner : inner ℝ (E y) n = 0 := by
      rw [real_inner_comm]
      simpa [n] using hE y
    rw [ekBlockHessianForm_innerOperator, hDstar, inner_smul_right, hinner]
    simp
  have hcrossLeft (y : EuclideanSpace ℝ (Fin (2 * d - 1))) :
      ekBlockHessianForm A w (E y) = 0 := by
    rw [ekBlockBilinearSymm A hA.1, hcrossRight]
  have hBww : ekBlockHessianForm A w w = -(μ / a) := by
    rw [ekBlockHessianForm_eq_ham]
    calc
      GKEK.hamHessForm A w =
          -GKEK.qsRate γ lam1 / GKEK.qsDiff γ lam1 := by
            simpa [w, μ, a, n] using hww
      _ = -(μ / a) := by simp [μ, a]; ring
  have hquadChart : ∀ s y, (1 / 2) * GKEK.hamHessForm A
      (P (WithLp.toLp 2 (s, y))) =
        -(μ / (2 * a)) * s ^ 2 + (1 / 2) * GKEK.hamHessForm A (E y) := by
    intro s y
    rw [← ekBlockHessianForm_eq_ham, hP]
    have hexpand : ekBlockHessianForm A (s • w + E y) (s • w + E y) =
        s ^ 2 * ekBlockHessianForm A w w +
          s * ekBlockHessianForm A w (E y) +
          s * ekBlockHessianForm A (E y) w +
          ekBlockHessianForm A (E y) (E y) := by
      simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      ring
    rw [hexpand, hBww, hcrossLeft, hcrossRight, ekBlockHessianForm_eq_ham]
    ring
  let Q := ekBlockHessianForm A
  let Qpull := Q.comp P.toLinearMap P.toLinearMap
  let bc0 := ekBlockChartProductBasis d
  let bp0 := ekBlockPhaseProductBasis d
  let M00 : Matrix Unit Unit ℝ := fun _ _ => -(μ / a)
  have hPLeft : P (bc0 (Sum.inl ())) = w := by
    have hb : bc0 (Sum.inl ()) = WithLp.toLp 2 ((1 : ℝ), 0) := by
      simp [bc0, ekBlockChartProductBasis, OrthonormalBasis.prod_apply]
    rw [hb, hP]
    simp
  have hPRight (i : Fin (2 * d - 1)) :
      P (bc0 (Sum.inr i)) = E (EuclideanSpace.single i 1) := by
    have hb : bc0 (Sum.inr i) =
        WithLp.toLp 2 (0, EuclideanSpace.single i 1) := by
      simp [bc0, ekBlockChartProductBasis, OrthonormalBasis.prod_apply,
        EuclideanSpace.basisFun_apply]
    rw [hb, hP]
    simp
  have hBentry (i j : Fin (2 * d - 1)) :
      Q (E (EuclideanSpace.single i 1)) (E (EuclideanSpace.single j 1)) =
        Bstar i j := by
    have hij := congrArg (fun M : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ => M i j)
      (ekBlockHessianMatrix_eq A E)
    simpa [Q, Bstar, LinearMap.BilinForm.toMatrix_apply,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using hij.symm
  have hChartProductMatrix :
      LinearMap.BilinForm.toMatrix bc0 Qpull =
        Matrix.fromBlocks M00 0 0 Bstar := by
    ext i j
    cases i with
    | inl i =>
      cases i
      cases j with
      | inl j =>
        cases j
        rw [Matrix.fromBlocks_apply₁₁]
        rw [LinearMap.BilinForm.toMatrix_apply]
        change Q (P (bc0 (Sum.inl ()))) (P (bc0 (Sum.inl ()))) = _
        rw [hPLeft]
        change Q w w = -(μ / a)
        exact hBww
      | inr j =>
        rw [Matrix.fromBlocks_apply₁₂]
        rw [LinearMap.BilinForm.toMatrix_apply]
        change Q (P (bc0 (Sum.inl ()))) (P (bc0 (Sum.inr j))) = _
        rw [hPLeft, hPRight]
        change Q w (E (EuclideanSpace.single j 1)) = 0
        exact hcrossLeft (EuclideanSpace.single j 1)
    | inr i =>
      cases j with
      | inl j =>
        cases j
        rw [Matrix.fromBlocks_apply₂₁]
        rw [LinearMap.BilinForm.toMatrix_apply]
        change Q (P (bc0 (Sum.inr i))) (P (bc0 (Sum.inl ()))) = _
        rw [hPRight, hPLeft]
        change Q (E (EuclideanSpace.single i 1)) w = 0
        exact hcrossRight (EuclideanSpace.single i 1)
      | inr j =>
        rw [Matrix.fromBlocks_apply₂₂]
        rw [LinearMap.BilinForm.toMatrix_apply]
        change Q (P (bc0 (Sum.inr i))) (P (bc0 (Sum.inr j))) = _
        rw [hPRight, hPRight]
        exact hBentry i j
  let bp := ekBlockPhaseBasis d
  let bchart := ekBlockChartBasis d hd
  let ep := GKEK.Internal.Assembly.ekPhaseCoordinateIndexEquiv d
  let ec := GKEK.Internal.Assembly.ekChartCoordinateIndexEquiv d hd
  have hPhaseBasis : (ekBlockPhaseBasis d).toBasis = bp0.reindex ep := by
    simp [bp0, ep, ekBlockPhaseBasis, ekBlockPhaseProductBasis]
  have hChartBasis : (ekBlockChartBasis d hd).toBasis = bc0.reindex ec := by
    simp [bc0, ec, ekBlockChartBasis, ekBlockChartProductBasis]
  have hPhaseMatrix :
      LinearMap.BilinForm.toMatrix bp.toBasis Q =
        (Matrix.fromBlocks A 0 0 1).reindex ep ep := by
    calc
      LinearMap.BilinForm.toMatrix bp.toBasis Q =
          (LinearMap.BilinForm.toMatrix bp0 Q).reindex ep ep :=
        by rw [hPhaseBasis]; exact ekBlockBilinMatrixReindex bp0 ep Q
      _ = (Matrix.fromBlocks A 0 0 1).reindex ep ep := by
        rw [ekBlockPhaseMatrix_eq]
  have hPhaseDet : (LinearMap.BilinForm.toMatrix bp.toBasis Q).det = A.det := by
    rw [hPhaseMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    simp
  have hChartMatrix :
      LinearMap.BilinForm.toMatrix bchart.toBasis Qpull =
        (Matrix.fromBlocks M00 0 0 Bstar).reindex ec ec := by
    calc
      LinearMap.BilinForm.toMatrix bchart.toBasis Qpull =
          (LinearMap.BilinForm.toMatrix bc0 Qpull).reindex ec ec :=
        by rw [hChartBasis]; exact ekBlockBilinMatrixReindex bc0 ec Qpull
      _ = (Matrix.fromBlocks M00 0 0 Bstar).reindex ec ec := by
        rw [hChartProductMatrix]
  have hChartDet : (LinearMap.BilinForm.toMatrix bchart.toBasis Qpull).det =
      (-μ / a) * Bstar.det := by
    rw [hChartMatrix, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
    calc
      M00.det * Bstar.det = (-(μ / a)) * Bstar.det := by
        rw [Matrix.det_unique]
      _ = (-μ / a) * Bstar.det := by congr 1; ring
  have hPMatrixDet :
      (LinearMap.toMatrix bchart.toBasis bp.toBasis P.toLinearMap).det =
        GKEK.Internal.Assembly.ekChartDeterminant hd P := by
    simp [GKEK.Internal.Assembly.ekChartDeterminant, bchart, bp,
      ekBlockChartBasis_eq, ekBlockPhaseBasis_eq]
  have hPullMatrix := LinearMap.BilinForm.toMatrix_comp
    bp.toBasis bchart.toBasis Q P.toLinearMap P.toLinearMap
  have hPullDet : (LinearMap.BilinForm.toMatrix bchart.toBasis Qpull).det =
      A.det * (GKEK.Internal.Assembly.ekChartDeterminant hd P) ^ 2 := by
    calc
      (LinearMap.BilinForm.toMatrix bchart.toBasis Qpull).det =
          ((LinearMap.toMatrix bchart.toBasis bp.toBasis P.toLinearMap).transpose *
            LinearMap.BilinForm.toMatrix bp.toBasis Q *
              LinearMap.toMatrix bchart.toBasis bp.toBasis P.toLinearMap).det := by
                rw [hPullMatrix]
      _ = A.det * (GKEK.Internal.Assembly.ekChartDeterminant hd P) ^ 2 := by
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hPhaseDet,
          hPMatrixDet]
        ring
  have hdetProduct : (-μ / a) * Bstar.det =
      A.det * (GKEK.Internal.Assembly.ekChartDeterminant hd P) ^ 2 := by
    calc
      (-μ / a) * Bstar.det =
          (LinearMap.BilinForm.toMatrix bchart.toBasis Qpull).det := hChartDet.symm
      _ = A.det * (GKEK.Internal.Assembly.ekChartDeterminant hd P) ^ 2 := hPullDet
  exact ⟨hrange, hsymm, hquad, P, hDiffChart, hdetEq, hdetSq, hquadChart,
    hdetProduct⟩

end GKEK.Internal.Examples.Quadratic

end


