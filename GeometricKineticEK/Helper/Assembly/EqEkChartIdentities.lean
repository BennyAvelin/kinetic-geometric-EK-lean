/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Assembly.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian

/-!
# Differential identities for the current-adapted Eyring--Kramers chart
-/

@[expose] public section

namespace GKEK.Internal.Assembly

open scoped Laplacian

private theorem gradient_comp_inner_affine
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (m x : V) (c : ℝ) :
    gradient (fun y : V => f (c + inner ℝ m y)) x =
      deriv f (c + inner ℝ m x) • m := by
  let L : V →L[ℝ] ℝ := innerSL ℝ m
  have hL : HasFDerivAt (fun y : V => c + inner ℝ m y) L x := by
    simpa [L, innerSL_apply_apply] using (L.hasFDerivAt (x := x)).const_add c
  have hf' : HasDerivAt f (deriv f (c + inner ℝ m x)) (c + inner ℝ m x) :=
    (hf.contDiffAt.differentiableAt (by norm_num)).hasDerivAt
  have hcomp : HasFDerivAt (fun y : V => f (c + inner ℝ m y))
      ((deriv f (c + inner ℝ m x)) • L) x := by
    convert hf'.hasFDerivAt.comp x hL using 1
    · rfl
    · apply ContinuousLinearMap.ext
      intro y
      simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      ring
  change gradient (fun y : V => f (c + inner ℝ m y)) x = _
  rw [gradient, hcomp.fderiv]
  apply (InnerProductSpace.toDual ℝ V).injective
  have hdual : (InnerProductSpace.toDual ℝ V) m = innerSL ℝ m := by
    ext y
    simp [innerSL_apply_apply]
  simp only [LinearIsometryEquiv.apply_symm_apply, map_smul]
  simp only [L]
  rw [← hdual]

private theorem laplacian_comp_inner_affine
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [CompleteSpace V]
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (m x : V) (c : ℝ) :
    Δ (fun y : V => f (c + inner ℝ m y)) x =
      ‖m‖ ^ 2 * iteratedDeriv 2 f (c + inner ℝ m x) := by
  let L : V →L[ℝ] ℝ := innerSL ℝ m
  let h : ℝ → ℝ := fun t => f (c + t)
  have hh : ContDiff ℝ 2 h := by
    change ContDiff ℝ 2 (fun t : ℝ => f (c + t))
    exact hf.comp (contDiff_const.add contDiff_id)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (stdOrthonormalBasis ℝ V)]
  simp_rw [show (fun y : V => f (c + inner ℝ m y)) = h ∘ L by
    funext y
    simp [h, L]]
  calc
    _ = ∑ i, (L ((stdOrthonormalBasis ℝ V) i)) ^ 2 *
        iteratedDeriv 2 h (L x) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [L.iteratedFDeriv_comp_right (n := 2) hh x (i := 2) (by norm_num)]
      simp [ContinuousMultilinearMap.compContinuousLinearMap_apply,
        iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, pow_two]
    _ = (∑ i, (inner ℝ m ((stdOrthonormalBasis ℝ V) i)) ^ 2) *
        iteratedDeriv 2 h (L x) := by
      rw [← Finset.sum_mul]
      simp [L, innerSL_apply_apply]
    _ = ‖m‖ ^ 2 * iteratedDeriv 2 f (c + inner ℝ m x) := by
      rw [(stdOrthonormalBasis ℝ V).sum_sq_inner_left m]
      simp [h, L, innerSL_apply_apply, iteratedDeriv_comp_const_add]

private theorem ekChartFirstCoordinate {d : ℕ} (n w : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hnw : inner ℝ n w = 1) (hE : ∀ y, inner ℝ n (E y) = 0)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y) :
    ∀ c, (WithLp.ofLp c).1 = inner ℝ n (P c) := by
  intro c
  rw [← (WithLp.toLp_ofLp (p := 2) c)]
  rw [hP]
  simp [inner_add_right, inner_smul_right, hnw, hE]

private theorem ekChartShear {d : ℕ} (n w : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (hn : ‖n‖ = 1) (hnw : inner ℝ n w = 1)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y) :
    ∃ S : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Chart (2 * d - 1),
      P.toLinearMap = (ekFrameMap n E).comp S.toLinearMap ∧ S.det = 1 := by
  have hcoord := ekChartFirstCoordinate n w E P hnw hE hP
  have hfirst0 : (WithLp.ofLp (P.symm (w - n))).1 = 0 := by
    rw [hcoord, P.apply_symm_apply]
    simp [inner_sub_right, hnw, hn]
  let y₀ : EuclideanSpace ℝ (Fin (2 * d - 1)) :=
    (WithLp.ofLp (P.symm (w - n))).2
  have hc₀ : WithLp.toLp 2 (0, y₀) = P.symm (w - n) := by
    have hpair : (0, y₀) = WithLp.ofLp (P.symm (w - n)) :=
      Prod.ext hfirst0.symm rfl
    rw [hpair, WithLp.toLp_ofLp]
  have hEy₀ : E y₀ = w - n := by
    have hP₀ := hP 0 y₀
    have hvalue : P (WithLp.toLp 2 (0, y₀)) = E y₀ := by simpa using hP₀
    rw [← hvalue, hc₀, P.apply_symm_apply]
  let F : GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d := ekFrameMap n E
  let ell : GKEK.Chart (2 * d - 1) →ₗ[ℝ] ℝ :=
    (LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin (2 * d - 1)))).comp
      (WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin (2 * d - 1)))).toLinearMap
  let v : GKEK.Chart (2 * d - 1) := WithLp.toLp 2 (0, y₀)
  have hv : ell v = 0 := by simp [ell, v]
  let S : GKEK.Chart (2 * d - 1) ≃ₗ[ℝ] GKEK.Chart (2 * d - 1) :=
    LinearEquiv.transvection hv
  have hFv : F v = w - n := by simp [F, v, ekFrameMap, hEy₀]
  have hFc (c : GKEK.Chart (2 * d - 1)) :
      F c = (WithLp.ofLp c).1 • n + E (WithLp.ofLp c).2 := by
    simp [F, ekFrameMap]
  have hPcomp : P.toLinearMap = F.comp S.toLinearMap := by
    ext c
    change P c = F (S c)
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    have hc : c = WithLp.toLp 2 (s, y) := by
      apply (WithLp.ext_iff (p := 2)).2
      exact Prod.ext rfl rfl
    have hPc : P c = s • w + E y := by
      rw [hc]
      exact hP s y
    rw [hPc, LinearEquiv.transvection.apply, F.map_add, F.map_smul,
      hFc, hFv]
    change s • w + E y = (s • n + E y) + ell c • (w - n)
    have hell : ell c = s := by simp [ell, s]
    rw [hell]
    module
  refine ⟨S, hPcomp, ?_⟩
  simp [S, LinearEquiv.transvection.det_eq_one hv]

/-- Orientation-independent Jacobian for the current-adapted chart (the identities step in the proof
of equation (eq:ek-chart)). -/
theorem ekChartNormDet {d : ℕ} (γ : ℝ) (hγ : 0 < γ) (n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a : ℝ) (hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (ha : a = γ * ‖n.p‖ ^ 2)
    (hP : ∀ s y,
      P (WithLp.toLp 2 (s, y)) = s • (a⁻¹ • GKEK.Mγ γ n) + E y) :
    P.toLinearMap.normDet = 1 := by
  have hnormp : ‖n.p‖ ≠ 0 := norm_ne_zero_iff.mpr hnp
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact mul_ne_zero hγ.ne' (pow_ne_zero 2 hnormp)
  have hM : inner ℝ n (GKEK.Mγ γ n) = a := by
    rw [ha]
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  let w : GKEK.Phase d := a⁻¹ • GKEK.Mγ γ n
  have hnw : inner ℝ n w = 1 := by
    change inner ℝ n (a⁻¹ • GKEK.Mγ γ n) = 1
    rw [inner_smul_right, hM]
    field_simp
  have hP' : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y := by
    simpa [w] using hP
  obtain ⟨S, hPcomp, hSdet⟩ := ekChartShear n w E P hn hnw hE hP'
  let F : GKEK.Chart (2 * d - 1) →ₗ[ℝ] GKEK.Phase d := ekFrameMap n E
  have hFc (c : GKEK.Chart (2 * d - 1)) :
      F c = (WithLp.ofLp c).1 • n + E (WithLp.ofLp c).2 := by
    simp [F, ekFrameMap]
  have hFinner : ∀ c c' : GKEK.Chart (2 * d - 1),
      inner ℝ (F c) (F c') = inner ℝ c c' := by
    intro c c'
    let s := (WithLp.ofLp c).1
    let y := (WithLp.ofLp c).2
    let t := (WithLp.ofLp c').1
    let y' := (WithLp.ofLp c').2
    have hc : inner ℝ c c' = s * t + inner ℝ y y' := by
      simp [WithLp.prod_inner_apply, s, y, t, y']; ring
    have hnn : inner ℝ n n = 1 := by simp [hn]
    have hEn (u : EuclideanSpace ℝ (Fin (2 * d - 1))) :
        inner ℝ (E u) n = 0 := by rw [real_inner_comm, hE]
    rw [hFc c, hFc c']
    simp only [inner_add_left, inner_add_right]
    simp only [inner_smul_left, inner_smul_right]
    rw [hE y', hEn y, E.inner_map_map, hnn, hc]
    simp [s, y, t, y']; ring
  have hFnorm : F.normDet = 1 := by
    let FI : GKEK.Chart (2 * d - 1) →ₗᵢ[ℝ] GKEK.Phase d :=
      F.isometryOfInner hFinner
    simpa [FI] using FI.normDet_eq_one
  have hSnorm : S.toLinearMap.normDet = 1 := by
    rw [LinearMap.normDet_eq_abs_det, ← LinearEquiv.coe_det S]
    simp [hSdet]
  rw [hPcomp, LinearMap.normDet_comp_of_finrank_eq S.toLinearMap F rfl,
    hFnorm, hSnorm]
  norm_num

/-- The identities step in the proof of equation (eq:ek-chart): the supplied current-adapted chart
has unit signed volume, the expected longitudinal coordinate and metric, and the stated first- and
second-order identities. -/
theorem ekChartIdentities {d : ℕ} (hd : 0 < d) (γ ε : ℝ) (hγ : 0 < γ)
    (z n : GKEK.Phase d)
    (E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d)
    (P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d)
    (a : ℝ) (w : GKEK.Phase d) (hn : ‖n‖ = 1) (hnp : n.p ≠ 0)
    (hE : ∀ y, inner ℝ n (E y) = 0)
    (hEorient : ekFrameDeterminant hd n E = 1)
    (hP : ∀ s y, P (WithLp.toLp 2 (s, y)) = s • w + E y)
    (ha : a = γ * ‖n.p‖ ^ 2)
    (hw : w = a⁻¹ • GKEK.Mγ γ n) :
    ((ekChartData γ hγ z n hn hnp E hE hd hEorient P
      (by simpa [ha, hw] using hP)).1 = a ∧
      ∀ c, (ekChartData γ hγ z n hn hnp E hE hd hEorient P
        (by simpa [ha, hw] using hP)).2.1 c = P c) ∧
    ekChartDeterminant hd P = 1 ∧ inner ℝ n w = 1 ∧
    GKEK.Mγ γ n = a • w ∧
    (∀ x : GKEK.Phase d, (WithLp.ofLp (P.symm x)).1 = inner ℝ n x) ∧
    (∀ x y : GKEK.Phase d, ekChartMetric P x y = inner ℝ (P.symm x) (P.symm y)) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ∀ x : GKEK.Phase d,
      gradient (fun y : GKEK.Phase d => f (inner ℝ n (y - z))) x =
        deriv f (inner ℝ n (x - z)) • n) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ∀ x : GKEK.Phase d,
      GKEK.gradP (fun u : ℝ × GKEK.Phase d => f (inner ℝ n (u.2 - z))) (0, x) =
        deriv f (inner ℝ n (x - z)) • n.p) ∧
    (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ∀ x : GKEK.Phase d,
      GKEK.lapP (fun u : ℝ × GKEK.Phase d => f (inner ℝ n (u.2 - z))) (0, x) =
        ‖n.p‖ ^ 2 * iteratedDeriv 2 f (inner ℝ n (x - z)) ∧
      γ * ε * GKEK.lapP (fun u : ℝ × GKEK.Phase d => f (inner ℝ n (u.2 - z))) (0, x) =
        ε * a * iteratedDeriv 2 f (inner ℝ n (x - z))) := by
  have hnormp : ‖n.p‖ ≠ 0 := norm_ne_zero_iff.mpr hnp
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact mul_ne_zero hγ.ne' (pow_ne_zero 2 hnormp)
  have hM : inner ℝ n (GKEK.Mγ γ n) = a := by
    rw [ha]
    simp [GKEK.Mγ, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      inner_add_right, inner_neg_right, inner_smul_right, real_inner_comm]
  have hnw : inner ℝ n w = 1 := by
    rw [hw, inner_smul_right, hM]
    field_simp
  have hMw : GKEK.Mγ γ n = a • w := by
    rw [hw]
    simp [ha0]
  have hcoord := ekChartFirstCoordinate n w E P hnw hE hP
  obtain ⟨S, hPcomp, hSdet⟩ := ekChartShear n w E P hn hnw hE hP
  have hdetP : ekChartDeterminant hd P = 1 := by
    let Bc := ekChartCoordinateBasis d hd
    let Bp := ekPhaseCoordinateBasis d
    change Matrix.det (LinearMap.toMatrix Bc Bp P.toLinearMap) = 1
    calc
      Matrix.det (LinearMap.toMatrix Bc Bp P.toLinearMap) =
          Matrix.det (LinearMap.toMatrix Bc Bp (ekFrameMap n E)) *
            Matrix.det (LinearMap.toMatrix Bc Bc S.toLinearMap) := by
        rw [hPcomp, LinearMap.toMatrix_comp Bc Bc Bp (ekFrameMap n E) S.toLinearMap,
          Matrix.det_mul]
      _ = ekFrameDeterminant hd n E * S.det := by
        simp [ekFrameDeterminant, Bc, Bp]
      _ = 1 := by
        rw [hEorient, hSdet]
        norm_num
  have hchartData :
      (ekChartData γ hγ z n hn hnp E hE hd hEorient P
        (by simpa [ha, hw] using hP)).1 = a ∧
      ∀ c, (ekChartData γ hγ z n hn hnp E hE hd hEorient P
        (by simpa [ha, hw] using hP)).2.1 c = P c := by
    constructor
    · simp [ekChartData, ha]
    · intro c
      rfl
  have harg (x : GKEK.Phase d) (p : GKEK.Pos d) :
      inner ℝ n (GKEK.Phase.mk x.q p - z) =
        (inner ℝ n.q (x.q - z.q) - inner ℝ n.p z.p) + inner ℝ n.p p := by
    simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, inner_sub_right,
      real_inner_comm]
    ring
  have hargAt (x : GKEK.Phase d) :
      (inner ℝ n.q (x.q - z.q) - inner ℝ n.p z.p) + inner ℝ n.p x.p =
        inner ℝ n (x - z) := by
    calc
      _ = inner ℝ n (GKEK.Phase.mk x.q x.p - z) := (harg x x.p).symm
      _ = inner ℝ n (x - z) := by
        congr 1
  refine ⟨hchartData, hdetP, hnw, hMw, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    simpa using hcoord (P.symm x)
  · intro x y
    rfl
  · intro f hf x
    have hshift (y : GKEK.Phase d) :
        inner ℝ n (y - z) = -inner ℝ n z + inner ℝ n y := by
      rw [inner_sub_right]
      ring
    rw [show (fun y : GKEK.Phase d => f (inner ℝ n (y - z))) =
        fun y => f (-inner ℝ n z + inner ℝ n y) by
      funext y
      rw [hshift y]]
    rw [hshift x]
    exact gradient_comp_inner_affine f hf n x (-inner ℝ n z)
  · intro f hf x
    let c := inner ℝ n.q (x.q - z.q) - inner ℝ n.p z.p
    have hfun :
        (fun p : GKEK.Pos d =>
          f (inner ℝ n (GKEK.Phase.mk x.q p - z))) =
        fun p => f (c + inner ℝ n.p p) := by
      funext p
      rw [harg x p]
    change gradient (fun p : GKEK.Pos d =>
      f (inner ℝ n (GKEK.Phase.mk x.q p - z))) x.p = _
    rw [hfun, ← hargAt x]
    exact gradient_comp_inner_affine f hf n.p x.p c
  · intro f hf x
    let c := inner ℝ n.q (x.q - z.q) - inner ℝ n.p z.p
    have hfun :
        (fun p : GKEK.Pos d =>
          f (inner ℝ n (GKEK.Phase.mk x.q p - z))) =
        fun p => f (c + inner ℝ n.p p) := by
      funext p
      rw [harg x p]
    have hlap :
        Δ (fun p : GKEK.Pos d =>
          f (inner ℝ n (GKEK.Phase.mk x.q p - z))) x.p =
        ‖n.p‖ ^ 2 * iteratedDeriv 2 f (inner ℝ n (x - z)) := by
      rw [hfun, ← hargAt x]
      exact laplacian_comp_inner_affine f hf n.p x.p c
    constructor
    · simpa [GKEK.lapP] using hlap
    · change γ * ε * Δ (fun p : GKEK.Pos d =>
        f (inner ℝ n (GKEK.Phase.mk x.q p - z))) x.p = _
      rw [hlap]
      rw [ha]
      ring

end GKEK.Internal.Assembly
