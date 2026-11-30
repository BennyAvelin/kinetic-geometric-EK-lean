/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Examples.Quadratic.LemEkMorseGlobalSideAssignment

/-! # A friction independent choice of saddle orientation -/

@[expose] public section

noncomputable section

open Filter Topology Set Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private def uniformOrientationMatrixCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    GKEK.Pos d →L[ℝ] GKEK.Pos d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' A).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)

private theorem uniformOrientationMatrixCLM_apply {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Pos d) :
    uniformOrientationMatrixCLM A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := by
  simp [uniformOrientationMatrixCLM, EuclideanSpace.equiv, Matrix.toLin'_apply,
    PiLp.coe_continuousLinearEquiv]

private theorem uniformOrientationBilinear_eq_matrixCLM {d : ℕ}
    (H : GKEK.Pos d →L[ℝ] GKEK.Pos d →L[ℝ] ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, A i j = H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (x y : GKEK.Pos d) :
    H x y = inner ℝ x (uniformOrientationMatrixCLM A y) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hbasis (i j : Fin d) :
      H (b i) (b j) = inner ℝ (b i) (uniformOrientationMatrixCLM A (b j)) := by
    simp [b, EuclideanSpace.basisFun_apply, hA, uniformOrientationMatrixCLM,
      EuclideanSpace.inner_single_left, EuclideanSpace.equiv, Matrix.toLin'_apply,
      PiLp.coe_continuousLinearEquiv]
  have hfirst (i : Fin d) (y : GKEK.Pos d) :
      H (b i) y = inner ℝ (b i) (uniformOrientationMatrixCLM A y) := by
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hbasis]
    simp
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, sum_apply, smul_apply, sum_inner,
    real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hfirst i y]

private theorem uniformOrientation_hessMat_bilinear {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qs x y : GKEK.Pos d) :
    fderiv ℝ (fderiv ℝ U) qs x y =
      inner ℝ x (uniformOrientationMatrixCLM (GKEK.hessMat U qs) y) := by
  apply uniformOrientationBilinear_eq_matrixCLM
  intro i j
  rfl

private theorem uniformOrientation_ray_taylor {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qs : GKEK.Pos d) (lam1 : ℝ) (e : GKEK.Pos d)
    (hU : ContDiff ℝ 2 U) (hcrit : fderiv ℝ U qs = 0)
    (hIndex : GKEK.MorseIndexOne (GKEK.hessMat U qs) lam1 e) :
    (fun t : ℝ => U (qs + t • e) - U qs + (lam1 / 2) * t ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun t => t ^ 2) := by
  have hHess : (fderiv ℝ (fderiv ℝ U) qs e) e = -lam1 := by
    rw [uniformOrientation_hessMat_bilinear]
    rw [uniformOrientationMatrixCLM_apply, WithLp.ofLp_toLp, hIndex.2.2.2.1]
    simp [inner_smul_right, hIndex.2.2.1]
  have hUdiff : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hf : ∀ x ∈ interior (Set.univ : Set (GKEK.Pos d)),
      HasFDerivAt U (fderiv ℝ U x) x := by
    intro x _
    exact (hUdiff x).hasFDerivAt
  have hgrad : ContDiffAt ℝ 1 (fderiv ℝ U) qs :=
    hU.contDiffAt.fderiv_right (m := 1) (by norm_num)
  have hgradF : HasFDerivAt (fderiv ℝ U)
      (fderiv ℝ (fderiv ℝ U) qs) qs :=
    (hgrad.differentiableAt (by norm_num)).hasFDerivAt
  have hTaylor := Convex.taylor_approx_two_segment
    (s_conv := convex_univ) hf (by simp)
    hgradF.hasFDerivWithinAt (v := (0 : GKEK.Pos d)) (w := e) (by simp) (by simp)
  have hTaylor' :
      (fun t : ℝ => U (qs + t • e) - U qs - t * (fderiv ℝ U qs e) -
        (t ^ 2 / 2) * ((fderiv ℝ (fderiv ℝ U) qs e) e)) =o[𝓝[>] (0 : ℝ)]
          (fun t => t ^ 2) := by
    simpa [zero_smul, mul_zero, smul_eq_mul] using hTaylor
  have hTaylor'' :
      (fun t : ℝ => U (qs + t • e) - U qs + (lam1 / 2) * t ^ 2) =o[𝓝[>] (0 : ℝ)]
          (fun t => t ^ 2) := by
    convert hTaylor' using 1
    · funext t
      simp only [hHess]
      rw [hcrit]
      simp only [zero_apply, mul_zero, sub_zero]
      ring
  exact hTaylor''

private theorem uniformOrientation_ray_below {d : ℕ}
    (U : GKEK.Pos d → ℝ) (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e : GKEK.Pos d)
    (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t ∈ Ioo (0 : ℝ) δ →
      GKEK.ham U (GKEK.Phase.mk (qs + t • e) 0) <
        GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0) := by
  have hTaylor := uniformOrientation_ray_taylor U qs lam1 e hM.c2 hM.crit hM.index
  have hlam : 0 < lam1 := hM.index.2.1
  let R : ℝ → ℝ := fun t => U (qs + t • e) - U qs + (lam1 / 2) * t ^ 2
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ‖R t‖ ≤ (lam1 / 4) * t ^ 2 := by
    have hsmall := (isLittleO_iff.mp hTaylor) (show 0 < lam1 / 4 by positivity)
    filter_upwards [hsmall] with t ht
    have habs : ‖R t‖ ≤ (lam1 / 4) * ‖t ^ 2‖ := ht
    simpa [R, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using habs
  obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhdsWithin_iff.mp
    (Filter.eventually_iff.mp hbound)
  refine ⟨δ, hδ, ?_⟩
  intro t ht
  have hBallt : t ∈ Metric.ball 0 δ ∩ Ioi (0 : ℝ) := by
    constructor
    · simpa only [Metric.mem_ball, dist_eq_norm, norm_zero, sub_zero,
        Real.norm_eq_abs, abs_of_pos ht.1] using ht.2
    · exact ht.1
  have hRnorm : ‖R t‖ ≤ (lam1 / 4) * t ^ 2 := by
    simpa [R, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] using hBall hBallt
  have hRupper : R t ≤ (lam1 / 4) * t ^ 2 := by
    have h := (abs_le.mp (by simpa only [Real.norm_eq_abs] using hRnorm)).2
    exact h
  have hquad : 0 < (lam1 / 4) * t ^ 2 :=
    mul_pos (by positivity : 0 < lam1 / 4) (sq_pos_of_pos ht.1)
  have hUbelow : U (qs + t • e) < U qs := by
    dsimp [R] at hRupper
    linarith only [hRupper, hquad]
  simpa [GKEK.ham, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk, hM.height] using hUbelow

private theorem uniformOrientation_box_open {d m : ℕ}
    (z : GKEK.Phase d) (P : GKEK.Chart m ≃L[ℝ] GKEK.Phase d)
    (g : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin m) → ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hg : Continuous g) (hG : Continuous G) (hg0 : g 0 = 0) (hG0 : G 0 = 0) :
    IsOpen ((fun c : GKEK.Chart m => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))) ∧
      z ∈ (fun c : GKEK.Chart m => z + P c) ''
        (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ})) := by
  let A : Set ℝ := {s | g s < ρ}
  let B : Set (EuclideanSpace ℝ (Fin m)) := {y | G y < ρ}
  let D : Set (GKEK.Chart m) :=
    {c | g (WithLp.ofLp c).1 < ρ ∧ G (WithLp.ofLp c).2 < ρ}
  let Ψ : GKEK.Chart m ≃ₜ GKEK.Phase d :=
    P.toHomeomorph.trans (Homeomorph.addLeft z)
  have hOfLp : Continuous (WithLp.ofLp : GKEK.Chart m → ℝ × EuclideanSpace ℝ (Fin m)) :=
    WithLp.prod_continuous_ofLp 2 ℝ (EuclideanSpace ℝ (Fin m))
  have hDopen : IsOpen D := by
    dsimp [D]
    exact (isOpen_lt (hg.comp (continuous_fst.comp hOfLp)) continuous_const).inter
      (isOpen_lt (hG.comp (continuous_snd.comp hOfLp)) continuous_const)
  have hD0 : (0 : GKEK.Chart m) ∈ D := by
    simp [D, hg0, hG0, hρ]
  have hDimage : WithLp.toLp 2 '' (A ×ˢ B) = D := by
    ext c
    constructor
    · rintro ⟨⟨s, y⟩, hsy, rfl⟩
      simpa [D, A, B, Set.mem_prod, Set.mem_ofPred_eq] using hsy
    · intro hc
      refine ⟨WithLp.ofLp c, ?_, WithLp.toLp_ofLp 2 c⟩
      simpa [D, A, B, Set.mem_prod, Set.mem_ofPred_eq] using hc
  have hImage :
      (fun c : GKEK.Chart m => z + P c) ''
          (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ})) = Ψ '' D := by
    change (fun c : GKEK.Chart m => z + P c) '' (WithLp.toLp 2 '' (A ×ˢ B)) = Ψ '' D
    rw [hDimage]
    rfl
  constructor
  · rw [hImage]
    exact Ψ.isOpenMap D hDopen
  · rw [hImage]
    refine ⟨0, hD0, ?_⟩
    simp [Ψ]

private theorem uniformOrientation_hamHessForm_continuous {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (GKEK.hamHessForm A) := by
  let Aop : GKEK.Pos d →L[ℝ] GKEK.Pos d :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  let qProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  let pProj : GKEK.Phase d →L[ℝ] GKEK.Pos d :=
    WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
    change Continuous (fun x => qProj x)
    exact qProj.continuous
  have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
    change Continuous (fun x => pProj x)
    exact pProj.continuous
  have hAq : Continuous (fun x : GKEK.Phase d => Aop x.q) := Aop.continuous.comp hq
  have hinner : Continuous (fun x : GKEK.Phase d => inner ℝ x.q (Aop x.q)) :=
    hq.inner hAq
  have hnorm : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := by
    fun_prop
  have hrepr : GKEK.hamHessForm A =
      fun x => inner ℝ x.q (Aop x.q) + ‖x.p‖ ^ 2 := by
    funext x
    change WithLp.ofLp x.q ⬝ᵥ
        (A *ᵥ WithLp.ofLp x.q) + ‖x.p‖ ^ 2 = _
    dsimp [Aop]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm]
  rw [hrepr]
  exact hinner.add hnorm

private theorem uniformOrientation_ray_sameComponent {α : Type*} [TopologicalSpace α]
    (f : ℝ → α) (hf : Continuous f) (L : Set α) (δ t₀ t : ℝ)
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) δ) (ht : t ∈ Ioo (0 : ℝ) δ)
    (hL : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) δ → f s ∈ L) :
    f t ∈ connectedComponentIn L (f t₀) := by
  let J : Set ℝ := Icc (min t₀ t) (max t₀ t)
  have hJ : IsConnected J := by
    apply isConnected_Icc
    exact (min_le_left t₀ t).trans (le_max_left t₀ t)
  have hImage := hJ.image f hf.continuousOn
  have hJsub : f '' J ⊆ L := by
    rintro x ⟨s, hs, rfl⟩
    have hs' : s ∈ Ioo (0 : ℝ) δ := by
      refine ⟨lt_of_lt_of_le (lt_min ht₀.1 ht.1) hs.1,
        lt_of_le_of_lt hs.2 (max_lt ht₀.2 ht.2)⟩
    exact hL s hs'
  have ht₀J : t₀ ∈ J := by
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  have htJ : t ∈ J := by
    exact ⟨min_le_right _ _, le_max_right _ _⟩
  have hComp : f '' J ⊆ connectedComponentIn L (f t₀) :=
    hImage.2.subset_connectedComponentIn ⟨t₀, ht₀J, rfl⟩ hJsub
  exact hComp ⟨t, htJ, rfl⟩

private theorem uniformOrientation_normal_axis_inner {d : ℕ}
    (γ lam1 : ℝ) (e : GKEK.Pos d) (t : ℝ) :
    inner ℝ (GKEK.qsNormal γ lam1 e) (t • GKEK.Phase.mk e 0) =
      (Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2))⁻¹ *
        GKEK.qsTilt γ lam1 * t * ‖e‖ ^ 2 := by
  rw [GKEK.qsNormal]
  rw [WithLp.prod_inner_apply]
  simp [GKEK.Phase.mk, inner_smul_left, inner_smul_right]
  ring

private theorem uniformOrientation_normal_neg {d : ℕ}
    (γ lam1 : ℝ) (e : GKEK.Pos d) :
    GKEK.qsNormal γ lam1 (-e) = -GKEK.qsNormal γ lam1 e := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext <;>
    simp [GKEK.qsNormal, GKEK.Phase.mk, smul_neg]

private theorem uniformOrientation_normal_axis_pos {d : ℕ}
    (γ lam1 : ℝ) (e : GKEK.Pos d) (t : ℝ)
    (he : ‖e‖ = 1) (htilt : 0 < GKEK.qsTilt γ lam1) (ht : 0 < t) :
    0 < inner ℝ (GKEK.qsNormal γ lam1 e) (t • GKEK.Phase.mk e 0) := by
  rw [uniformOrientation_normal_axis_inner, he]
  norm_num
  have hsqrt : 0 < Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  exact mul_pos (mul_pos (inv_pos.mpr hsqrt) htilt) ht

private theorem uniformOrientation_normal_axis_neg {d : ℕ}
    (γ lam1 : ℝ) (e : GKEK.Pos d) (t : ℝ)
    (he : ‖e‖ = 1) (htilt : 0 < GKEK.qsTilt γ lam1) (ht : 0 < t) :
    inner ℝ (GKEK.qsNormal γ lam1 (-e)) (t • GKEK.Phase.mk e 0) < 0 := by
  rw [uniformOrientation_normal_neg, inner_neg_left]
  exact neg_lt_zero.mpr (uniformOrientation_normal_axis_pos γ lam1 e t he htilt ht)

private theorem uniformOrientation_ray_sub {d : ℕ}
    (q e : GKEK.Pos d) (t : ℝ) :
    GKEK.Phase.mk (q + t • e) 0 - GKEK.Phase.mk q 0 =
      t • GKEK.Phase.mk e 0 := by
  apply (WithLp.ext_iff (p := 2)).2
  apply Prod.ext <;> simp [GKEK.Phase.mk]

/-! The positive configuration ray determines which chart orientation points toward `C_b`. -/

/-- The uniform orientation step in the proof of Lemma (lem:ek-morse-global), sourced from the
source-gap obligation and the frozen target at
`GeometricKineticEK/Frozen/Thm/morse_double_well_global.lean`: choose one sign of `e₀` before the
friction and chart are fixed, with chart-dependent local radii. -/
theorem lemEkMorseGlobalUniformOrientation {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qa qb qs : GKEK.Pos d) (lam1 : ℝ) (e₀ : GKEK.Pos d)
    (hM : GKEK.MorseDoubleWell U qa qb qs lam1 e₀) :
    ∃ e : GKEK.Pos d, (e = e₀ ∨ e = -e₀) ∧
      ∀ γ > 0, ∀ E : EuclideanSpace ℝ (Fin (2 * d - 1)) →ₗᵢ[ℝ] GKEK.Phase d,
        ∀ P : GKEK.Chart (2 * d - 1) ≃L[ℝ] GKEK.Phase d,
          GKEK.DiffChart γ (GKEK.qsNormal γ lam1 e) E P
            (GKEK.qsDiff γ lam1) →
      let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
      let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
      let Ca : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qa 0)
      let Cb : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qb 0)
      let z : GKEK.Phase d := GKEK.Phase.mk qs 0
      let μ := GKEK.qsRate γ lam1
      let a := GKEK.qsDiff γ lam1
      let n := GKEK.qsNormal γ lam1 e
      let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
      let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
        fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
      let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
      ∃ ρ₁ ρ : ℝ, 0 < ρ ∧ ρ < ρ₁ ∧
        let Uρ₁ := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁}))
        let Uρ := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
        let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
        let Sminus := Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
        let Splus := Uρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
        Sminus ⊆ Ca ∧ Splus ⊆ Cb ∧
          closure Ca ∩ Uρ ⊆ {x | sOf x ≤ 0} ∧
          closure Cb ∩ Uρ ⊆ {x | 0 ≤ sOf x} := by
  classical
  let Hs := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let L : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs}
  let Ca : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qa 0)
  let Cb : Set (GKEK.Phase d) := connectedComponentIn L (GKEK.Phase.mk qb 0)
  let xRay : ℝ → GKEK.Phase d := fun t => GKEK.Phase.mk (qs + t • e₀) 0
  have hRay := uniformOrientation_ray_below U qa qb qs lam1 e₀ hM
  rcases hRay with ⟨δ, hδ, hRay⟩
  have hRayL : ∀ s : ℝ, s ∈ Ioo (0 : ℝ) δ → xRay s ∈ L := by
    intro s hs
    have h := hRay s hs
    simpa [xRay, L, Hs] using h
  let t₀ : ℝ := δ / 2
  have ht₀ : t₀ ∈ Ioo (0 : ℝ) δ := by
    constructor <;> dsimp [t₀] <;> linarith
  let x₀ := xRay t₀
  have hx₀L : x₀ ∈ L := by
    exact hRayL t₀ ht₀
  let e : GKEK.Pos d := if x₀ ∈ Cb then e₀ else -e₀
  have he : e = e₀ ∨ e = -e₀ := by
    by_cases h : x₀ ∈ Cb <;> simp [e, h]
  refine ⟨e, he, ?_⟩
  intro γ hγ E P hChart
  let z : GKEK.Phase d := GKEK.Phase.mk qs 0
  let μ := GKEK.qsRate γ lam1
  let a := GKEK.qsDiff γ lam1
  let n : GKEK.Phase d := GKEK.qsNormal γ lam1 e
  let g : ℝ → ℝ := fun s => μ / (2 * a) * s ^ 2
  let G : EuclideanSpace ℝ (Fin (2 * d - 1)) → ℝ :=
    fun y => (1 / 2) * GKEK.hamHessForm (GKEK.hessMat U qs) (E y)
  let Φ : GKEK.Chart (2 * d - 1) → GKEK.Phase d := fun c => z + P c
  let Uρ₁ (ρ₁ : ℝ) :=
    Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁}))
  let Uρ (ρ : ℝ) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  let sOf : GKEK.Phase d → ℝ := fun x => inner ℝ n (x - z)
  let Sminus (ρ₁ : ℝ) := Uρ₁ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | sOf x < 0}
  let Splus (ρ₁ : ℝ) := Uρ₁ ρ₁ ∩ {x | GKEK.ham U x < Hs} ∩ {x | 0 < sOf x}
  let Hs' := GKEK.Raw.commHeight U (GKEK.Phase.mk qa 0) (GKEK.Phase.mk qb 0)
  let L' : Set (GKEK.Phase d) := {x | GKEK.ham U x < Hs'}
  let Ca' : Set (GKEK.Phase d) := connectedComponentIn L' (GKEK.Phase.mk qa 0)
  let Cb' : Set (GKEK.Phase d) := connectedComponentIn L' (GKEK.Phase.mk qb 0)
  have hAssign := GKEK.Internal.Examples.Quadratic.lemEkMorseGlobalSideAssignment
    U qa qb qs lam1 e₀ e hM he γ hγ E P hChart
  rcases hAssign with ⟨ρ₁, hρ₁, hBranches⟩
  let Uρ₁' := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ₁} ×ˢ {y | G y < ρ₁}))
  let Uρ' (ρ : ℝ) := Φ '' (WithLp.toLp 2 '' ({s | g s < ρ} ×ˢ {y | G y < ρ}))
  let Sminus' := Uρ₁' ∩ {x | GKEK.ham U x < Hs'} ∩ {x | sOf x < 0}
  let Splus' := Uρ₁' ∩ {x | GKEK.ham U x < Hs'} ∩ {x | 0 < sOf x}
  change
    ((Sminus' ⊆ Ca' ∧ Splus' ⊆ Cb' ∧ Ca' ∩ Uρ₁' = Sminus' ∧
        Cb' ∩ Uρ₁' = Splus' ∧
        ∀ ρ ∈ Ioo 0 ρ₁,
          closure Ca' ∩ closure (Uρ' ρ) ⊆ {x | sOf x ≤ 0} ∧
            closure Cb' ∩ closure (Uρ' ρ) ⊆ {x | 0 ≤ sOf x}) ∨
      (Splus' ⊆ Ca' ∧ Sminus' ⊆ Cb' ∧ Ca' ∩ Uρ₁' = Splus' ∧
        Cb' ∩ Uρ₁' = Sminus' ∧
        ∀ ρ ∈ Ioo 0 ρ₁,
          closure Ca' ∩ closure (Uρ' ρ) ⊆ {x | 0 ≤ sOf x} ∧
            closure Cb' ∩ closure (Uρ' ρ) ⊆ {x | sOf x ≤ 0})) at hBranches
  let Gmat := GKEK.hessMat U qs
  have hgcont : Continuous g := by fun_prop
  have hGcont : Continuous G := by
    change Continuous (fun y => (1 / 2 : ℝ) *
      GKEK.hamHessForm Gmat (E y))
    exact continuous_const.mul
      ((uniformOrientation_hamHessForm_continuous Gmat).comp E.continuous)
  have hg0 : g 0 = 0 := by simp [g]
  have hG0 : G 0 = 0 := by
    simp [G, GKEK.hamHessForm, GKEK.Phase.q, GKEK.Phase.p]
  have hBox := uniformOrientation_box_open z P g G ρ₁ hρ₁ hgcont hGcont hg0 hG0
  have hUopen : IsOpen Uρ₁' := by simpa [Uρ₁'] using hBox.1
  have hzU : z ∈ Uρ₁' := by
    refine ⟨WithLp.toLp 2 (0, 0), ?_, ?_⟩
    · refine ⟨(0, 0), ?_, rfl⟩
      change g 0 < ρ₁ ∧ G 0 < ρ₁
      exact ⟨by rw [hg0]; exact hρ₁, by rw [hG0]; exact hρ₁⟩
    · simp [Φ, z]
  have hUmem : Uρ₁' ∈ 𝓝 z := hUopen.mem_nhds hzU
  have hxRayContinuous : Continuous xRay := by
    change Continuous (fun t : ℝ => WithLp.toLp 2 (qs + t • e₀, (0 : GKEK.Pos d)))
    exact (WithLp.prod_continuous_toLp 2 (GKEK.Pos d) (GKEK.Pos d)).comp
      ((continuous_const.add (continuous_id.smul continuous_const)).prodMk continuous_const)
  have hxRay0 : xRay 0 = z := by simp [xRay, z]
  have hUmem' : Uρ₁' ∈ 𝓝 (xRay 0) := by rw [hxRay0]; exact hUmem
  have hRayEvent : {t : ℝ | xRay t ∈ Uρ₁'} ∈ 𝓝 (0 : ℝ) :=
    hxRayContinuous.continuousAt.preimage_mem_nhds hUmem'
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hRayEvent
  let t : ℝ := min (δ / 2) (ε / 2)
  have htpos : 0 < t := by
    dsimp [t]
    exact lt_min (by linarith) (by linarith)
  have htδ : t < δ := by
    dsimp [t]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have htε : t < ε := by
    dsimp [t]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have ht : t ∈ Ioo (0 : ℝ) δ := ⟨htpos, htδ⟩
  have hParamBall : t ∈ Metric.ball 0 ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simpa [Real.norm_eq_abs, abs_of_pos htpos] using htε
  have hxRayU : xRay t ∈ Uρ₁' := hεball hParamBall
  have hxRayL : xRay t ∈ L := by
    exact hRayL t ht
  have hxRaySame := uniformOrientation_ray_sameComponent xRay hxRayContinuous
    L δ t₀ t ht₀ ht hRayL
  have hlam : 0 < lam1 := hM.index.2.1
  have hμ : 0 < GKEK.qsRate γ lam1 := by
    dsimp [GKEK.qsRate]
    have hroot : γ < Real.sqrt (γ ^ 2 + 4 * lam1) := by
      apply Real.lt_sqrt_of_sq_lt
      nlinarith only [hγ, hlam]
    linarith
  have htilt : 0 < GKEK.qsTilt γ lam1 := by
    dsimp [GKEK.qsTilt]
    linarith
  have hAxisDelta : xRay t - z = t • GKEK.Phase.mk e₀ 0 := by
    exact uniformOrientation_ray_sub qs e₀ t
  have hRaySign : 0 < sOf (xRay t) ∨ sOf (xRay t) < 0 := by
    by_cases hbase : x₀ ∈ Cb
    · left
      have hePos : e = e₀ := by simp [e, hbase]
      change 0 < inner ℝ (GKEK.qsNormal γ lam1 e) (xRay t - z)
      rw [hePos, hAxisDelta, uniformOrientation_normal_axis_inner]
      have heNorm : ‖e₀‖ = 1 := hM.index.2.2.1
      rw [heNorm]
      norm_num
      have hsqrt : 0 < Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2) :=
        Real.sqrt_pos.2 (by positivity)
      positivity
    · right
      have heNeg : e = -e₀ := by simp [e, hbase]
      change inner ℝ (GKEK.qsNormal γ lam1 e) (xRay t - z) < 0
      rw [heNeg, hAxisDelta, uniformOrientation_normal_neg, inner_neg_left,
        uniformOrientation_normal_axis_inner]
      have heNorm : ‖e₀‖ = 1 := hM.index.2.2.1
      rw [heNorm]
      norm_num
      have hsqrt : 0 < Real.sqrt (1 + GKEK.qsTilt γ lam1 ^ 2) :=
        Real.sqrt_pos.2 (by positivity)
      positivity
  have hDisjoint : Disjoint Ca' Cb' := by
    refine Set.disjoint_left.mpr ?_
    intro x hxCa hxCb
    have hCompEq : Ca' = Cb' := by
      calc
        Ca' = connectedComponentIn L' x := connectedComponentIn_eq hxCa
        _ = Cb' := (connectedComponentIn_eq hxCb).symm
    have hSetEq : Sminus' = Splus' := by
      rcases hBranches with hForward | hReverse
      · calc
          Sminus' = Ca' ∩ Uρ₁' := hForward.2.2.1.symm
          _ = Cb' ∩ Uρ₁' := by rw [hCompEq]
          _ = Splus' := hForward.2.2.2.1
      · calc
          Sminus' = Cb' ∩ Uρ₁' := hReverse.2.2.2.1.symm
          _ = Ca' ∩ Uρ₁' := by rw [hCompEq]
          _ = Splus' := hReverse.2.2.1
    rcases hRaySign with hpos | hneg
    · have hxPlus : xRay t ∈ Splus' := ⟨⟨hxRayU, hxRayL⟩, hpos⟩
      have hxMinus : xRay t ∈ Sminus' := by rw [hSetEq]; exact hxPlus
      exact (lt_asymm hpos hxMinus.2)
    · have hxMinus : xRay t ∈ Sminus' := ⟨⟨hxRayU, hxRayL⟩, hneg⟩
      have hxPlus : xRay t ∈ Splus' := by rw [← hSetEq]; exact hxMinus
      exact (lt_asymm hxPlus.2 hneg)
  have hForward :
      Sminus' ⊆ Ca' ∧ Splus' ⊆ Cb' ∧ Ca' ∩ Uρ₁' = Sminus' ∧
        Cb' ∩ Uρ₁' = Splus' ∧
        ∀ ρ ∈ Ioo 0 ρ₁,
          closure Ca' ∩ closure (Uρ' ρ) ⊆ {x | sOf x ≤ 0} ∧
            closure Cb' ∩ closure (Uρ' ρ) ⊆ {x | 0 ≤ sOf x} := by
    rcases hBranches with hForward | hReverse
    · exact hForward
    · by_cases hbase : x₀ ∈ Cb
      · have hCompEq : connectedComponentIn L x₀ = Cb :=
          (connectedComponentIn_eq hbase).symm
        have hxCbOuter : xRay t ∈ Cb := hCompEq ▸ hxRaySame
        have hxCb : xRay t ∈ Cb' := by
          simpa [Cb', L', L, Hs', Hs, Cb] using hxCbOuter
        have hePos : e = e₀ := by simp [e, hbase]
        have hpos : 0 < sOf (xRay t) := by
          change 0 < inner ℝ (GKEK.qsNormal γ lam1 e) (xRay t - z)
          rw [hePos, hAxisDelta]
          exact uniformOrientation_normal_axis_pos γ lam1 e₀ t
            hM.index.2.2.1 htilt htpos
        have hxPlus : xRay t ∈ Splus' := ⟨⟨hxRayU, hxRayL⟩, hpos⟩
        have hxCa : xRay t ∈ Ca' := hReverse.1 hxPlus
        exact (Set.disjoint_left.mp hDisjoint hxCa hxCb).elim
      · have heNeg : e = -e₀ := by simp [e, hbase]
        have hneg : sOf (xRay t) < 0 := by
          change inner ℝ (GKEK.qsNormal γ lam1 e) (xRay t - z) < 0
          rw [heNeg, hAxisDelta]
          exact uniformOrientation_normal_axis_neg γ lam1 e₀ t
            hM.index.2.2.1 htilt htpos
        have hxMinus : xRay t ∈ Sminus' := ⟨⟨hxRayU, hxRayL⟩, hneg⟩
        have hxCb : xRay t ∈ Cb' := hReverse.2.1 hxMinus
        have hxCbOuter : xRay t ∈ Cb := by
          simpa [Cb', L', L, Hs', Hs, Cb] using hxCb
        have hCompEq : connectedComponentIn L x₀ = Cb := by
          calc
            connectedComponentIn L x₀ = connectedComponentIn L (xRay t) :=
              connectedComponentIn_eq hxRaySame
            _ = Cb := (connectedComponentIn_eq hxCbOuter).symm
        exact False.elim (hbase (hCompEq ▸ mem_connectedComponentIn hx₀L))
  have hForward' : Sminus' ⊆ Ca' ∧ Splus' ⊆ Cb' := ⟨hForward.1, hForward.2.1⟩
  have hρhalf : ρ₁ / 2 ∈ Ioo (0 : ℝ) ρ₁ := by
    constructor <;> linarith [hρ₁]
  have hClosure := hForward.2.2.2.2 (ρ₁ / 2) hρhalf
  refine ⟨ρ₁, ρ₁ / 2, ?_, ?_, ?_⟩
  · linarith [hρ₁]
  · linarith [hρ₁]
  · change Sminus' ⊆ Ca' ∧ Splus' ⊆ Cb' ∧
      closure Ca' ∩ Uρ' (ρ₁ / 2) ⊆ {x | sOf x ≤ 0} ∧
      closure Cb' ∩ Uρ' (ρ₁ / 2) ⊆ {x | 0 ≤ sOf x}
    refine ⟨hForward'.1, hForward'.2, ?_, ?_⟩
    · intro x hx
      exact hClosure.1 ⟨hx.1, subset_closure hx.2⟩
    · intro x hx
      exact hClosure.2 ⟨hx.1, subset_closure hx.2⟩

end GKEK.Internal.Examples.Quadratic

end
