/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.QuadSaddleExpansion
public import GeometricKineticEK.Frozen.Defs.hessMat
public import GeometricKineticEK.Frozen.Defs.MorseIndexOne

import GeometricKineticEK.Helper.Examples.Std.StdC3TaylorRemainder
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quadratic expansion at a Morse saddle
-/

@[expose] public section

noncomputable section

open Filter Topology Asymptotics
open scoped Matrix

namespace GKEK.Internal.Examples.Quadratic

private def matrixCLM {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    GKEK.Pos d →L[ℝ] GKEK.Pos d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp
    ((Matrix.toLin' A).toContinuousLinearMap.comp
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap)

private theorem matrixCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Pos d) :
    matrixCLM A x = WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) := by
  simp [matrixCLM, EuclideanSpace.equiv, Matrix.toLin'_apply,
    PiLp.coe_continuousLinearEquiv]

private theorem matrixCLM_inner_comm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsSymm) (x y : GKEK.Pos d) :
    inner ℝ x (matrixCLM A y) = inner ℝ y (matrixCLM A x) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, matrixCLM_apply, WithLp.ofLp_toLp,
    star_trivial, EuclideanSpace.inner_eq_star_dotProduct, matrixCLM_apply,
    WithLp.ofLp_toLp, star_trivial]
  calc
    A *ᵥ y.ofLp ⬝ᵥ x.ofLp = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := dotProduct_comm _ _
    _ = y.ofLp ⬝ᵥ A *ᵥ x.ofLp := hA.dotProduct_mulVec_comm
    _ = A *ᵥ x.ofLp ⬝ᵥ y.ofLp := dotProduct_comm _ _

private theorem bilinear_eq_matrixCLM {d : ℕ}
    (H : GKEK.Pos d →L[ℝ] GKEK.Pos d →L[ℝ] ℝ)
    (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ i j, A i j = H (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
    (x y : GKEK.Pos d) : H x y = inner ℝ x (matrixCLM A y) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hbasis (i j : Fin d) :
      H (b i) (b j) = inner ℝ (b i) (matrixCLM A (b j)) := by
    simp [b, EuclideanSpace.basisFun_apply, hA, matrixCLM,
      EuclideanSpace.inner_single_left, EuclideanSpace.equiv,
      Matrix.toLin'_apply, PiLp.coe_continuousLinearEquiv]
  have hfirst (i : Fin d) (y : GKEK.Pos d) :
      H (b i) y = inner ℝ (b i) (matrixCLM A y) := by
    rw [← b.sum_repr y]
    simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    apply Finset.sum_congr rfl
    intro j hj
    rw [hbasis]
    simp
  rw [← b.sum_repr x]
  simp only [map_sum, map_smul, sum_apply, smul_apply, sum_inner, real_inner_smul_left]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hfirst i y]

private def quadForm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : GKEK.Pos d) : ℝ :=
  (1 / 2) * inner ℝ x (matrixCLM A x)

private theorem quadForm_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : GKEK.Pos d) :
    quadForm A x = (1 / 2) * (WithLp.ofLp x ⬝ᵥ A *ᵥ WithLp.ofLp x) := by
  rw [quadForm, EuclideanSpace.inner_eq_star_dotProduct, matrixCLM_apply,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm]

private theorem quadForm_fderiv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.IsSymm) (x y : GKEK.Pos d) :
    fderiv ℝ (quadForm A) x y = inner ℝ (matrixCLM A x) y := by
  have hTdiff : Differentiable ℝ (matrixCLM A) := (matrixCLM A).differentiable
  have hInnerDiff : DifferentiableAt ℝ (fun z : GKEK.Pos d =>
      inner ℝ z (matrixCLM A z)) x :=
    DifferentiableAt.inner ℝ differentiableAt_id (hTdiff x)
  change fderiv ℝ ((1 / 2 : ℝ) • (fun z => inner ℝ z (matrixCLM A z))) x y = _
  rw [fderiv_const_smul hInnerDiff]
  change (1 / 2 : ℝ) • fderiv ℝ
    (fun z => inner ℝ (id z) (matrixCLM A z)) x y = _
  rw [fderiv_inner_apply ℝ differentiableAt_id (hTdiff x) y]
  rw [fderiv_id, ContinuousLinearMap.fderiv]
  calc
    (1 / 2) * (inner ℝ x (matrixCLM A y) + inner ℝ y (matrixCLM A x)) =
        (1 / 2) * (inner ℝ y (matrixCLM A x) + inner ℝ y (matrixCLM A x)) := by
          rw [matrixCLM_inner_comm A hA x y]
    _ = inner ℝ (matrixCLM A x) y := by rw [real_inner_comm]; ring

private theorem hessMat_bilinear {d : ℕ} (U : GKEK.Pos d → ℝ) (qs : GKEK.Pos d)
    (x y : GKEK.Pos d) :
    fderiv ℝ (fderiv ℝ U) qs x y =
      inner ℝ x (matrixCLM (GKEK.hessMat U qs) y) := by
  apply bilinear_eq_matrixCLM
  intro i j
  rfl

private theorem fderiv_clm_apply_const
    {E G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (c : E → G →L[ℝ] H) (x v : E) (y : G)
    (hc : DifferentiableAt ℝ c x) :
    fderiv ℝ (fun z => (c z) y) x v = (fderiv ℝ c x v) y := by
  have h := fderiv_clm_apply hc (differentiableAt_const y)
  have hv := congrArg (fun L : E →L[ℝ] H => L v) h
  simpa [ContinuousLinearMap.fderiv] using hv

/-- The saddle expansion step in the proof of Lemma (lem:ek-morse-global). -/
theorem lemEkMorseGlobalSaddleExpansion {d : ℕ} (U : GKEK.Pos d → ℝ)
    (qs : GKEK.Pos d) (Hs lam1 : ℝ) (e : GKEK.Pos d)
    (hU : ContDiff ℝ 2 U) (hcrit : fderiv ℝ U qs = 0) (hheight : U qs = Hs)
    (_hunique : ∀ q, fderiv ℝ U q = 0 → U q = Hs → q = qs)
    (hA : GKEK.MorseIndexOne (GKEK.hessMat U qs) lam1 e)
    (hC3 : ∃ ρ > 0, ContDiffOn ℝ 3 U (Metric.ball qs ρ)) :
    GKEK.QuadSaddleExpansion U qs Hs (GKEK.hessMat U qs) := by
  rcases hC3 with ⟨ρ, hρ, hU3⟩
  let F : GKEK.Pos d → ℝ := fun ξ =>
    U (qs + ξ) - Hs - quadForm (GKEK.hessMat U qs) ξ
  refine ⟨⟨ρ, hρ, hU3⟩, ?_⟩
  have hWopen : IsOpen (Metric.ball (0 : GKEK.Pos d) ρ) := Metric.isOpen_ball
  have hWconvex : Convex ℝ (Metric.ball (0 : GKEK.Pos d) ρ) := convex_ball _ _
  have hW0 : (0 : GKEK.Pos d) ∈ Metric.ball 0 ρ := by
    simpa [Metric.mem_ball] using hρ
  have hTranslate : ContDiffOn ℝ 3 (fun ξ : GKEK.Pos d => qs + ξ)
      (Metric.ball 0 ρ) := by
    fun_prop
  have hTranslateMaps : Set.MapsTo (fun ξ : GKEK.Pos d => qs + ξ)
      (Metric.ball 0 ρ) (Metric.ball qs ρ) := by
    intro ξ hξ
    simpa [Metric.mem_ball, dist_eq_norm] using hξ
  have hShift : ContDiffOn ℝ 3 (fun ξ : GKEK.Pos d => U (qs + ξ))
      (Metric.ball 0 ρ) := by
    exact hU3.comp hTranslate hTranslateMaps
  have hQuad : ContDiff ℝ 3 (quadForm (GKEK.hessMat U qs)) := by
    change ContDiff ℝ 3 (fun ξ => (1 / 2) *
      inner ℝ ξ (matrixCLM (GKEK.hessMat U qs) ξ))
    have hPair : ContDiff ℝ 3
        (fun ξ : GKEK.Pos d => (ξ, matrixCLM (GKEK.hessMat U qs) ξ)) := by
      exact contDiff_id.prodMk (matrixCLM (GKEK.hessMat U qs)).contDiff
    have hInner : ContDiff ℝ 3
        (fun ξ : GKEK.Pos d => inner ℝ ξ (matrixCLM (GKEK.hessMat U qs) ξ)) := by
      exact contDiff_inner.comp hPair
    exact contDiff_const.mul hInner
  have hQuadOn : ContDiffOn ℝ 3 (quadForm (GKEK.hessMat U qs))
      (Metric.ball 0 ρ) := hQuad.contDiffOn
  have hF3 : ContDiffOn ℝ 3 F (Metric.ball 0 ρ) := by
    change ContDiffOn ℝ 3
      (fun ξ => (U (qs + ξ) - Hs) - quadForm (GKEK.hessMat U qs) ξ)
      (Metric.ball 0 ρ)
    exact (hShift.sub contDiffOn_const).sub hQuadOn
  have hF0 : F 0 = 0 := by
    simp [F, quadForm, hheight]
  have hSdiff (ξ : GKEK.Pos d) :
      DifferentiableAt ℝ (fun z : GKEK.Pos d => U (qs + z)) ξ := by
    exact (hU.differentiable (by norm_num) (qs + ξ)).comp ξ (by fun_prop)
  have hQdiff (ξ : GKEK.Pos d) :
      DifferentiableAt ℝ (quadForm (GKEK.hessMat U qs)) ξ := by
    exact hQuad.differentiable (by norm_num) ξ
  have hFderiv (ξ : GKEK.Pos d) :
      fderiv ℝ F ξ =
        fderiv ℝ (fun z : GKEK.Pos d => U (qs + z)) ξ -
          fderiv ℝ (quadForm (GKEK.hessMat U qs)) ξ := by
    change fderiv ℝ
      ((fun z : GKEK.Pos d => U (qs + z) - Hs) -
        quadForm (GKEK.hessMat U qs)) ξ = _
    rw [fderiv_sub (hSdiff ξ |>.sub_const Hs) (hQdiff ξ), fderiv_sub_const]
  have hShiftFderiv (ξ : GKEK.Pos d) :
      fderiv ℝ (fun z : GKEK.Pos d => U (qs + z)) ξ = fderiv ℝ U (qs + ξ) := by
    simpa only [add_comm] using
      (fderiv_comp_add_right (𝕜 := ℝ) (f := U) (x := ξ) qs)
  have hDF0 : fderiv ℝ F 0 = 0 := by
    have hQ0 : fderiv ℝ (quadForm (GKEK.hessMat U qs)) 0 = 0 := by
      ext ξ
      rw [quadForm_fderiv (GKEK.hessMat U qs) hA.1 0 ξ]
      simp [matrixCLM_apply]
    ext ξ
    rw [hFderiv 0, hShiftFderiv 0]
    simp only [add_zero]
    rw [hcrit, hQ0]
    simp
  have hD2F0 : fderiv ℝ (fderiv ℝ F) 0 = 0 := by
    have hFAt : ContDiffAt ℝ 3 F 0 := hF3.contDiffAt (hWopen.mem_nhds hW0)
    have hFGradAt : ContDiffAt ℝ 2 (fderiv ℝ F) 0 :=
      hFAt.fderiv_right (by norm_num)
    have hFGradDiff : DifferentiableAt ℝ (fun z => fderiv ℝ F z) 0 :=
      hFGradAt.differentiableAt (by norm_num)
    have hUGradDiff : DifferentiableAt ℝ (fun q => fderiv ℝ U q) qs := by
      exact (hU.fderiv_right (m := 1) (by norm_num)).differentiable
        (by norm_num) qs
    have hTdiff : Differentiable ℝ (matrixCLM (GKEK.hessMat U qs)) :=
      (matrixCLM (GKEK.hessMat U qs)).differentiable
    have hFirstEvalDiff (ξ : GKEK.Pos d) :
        DifferentiableAt ℝ (fun z => fderiv ℝ U (qs + z) ξ) 0 := by
      have hEval : DifferentiableAt ℝ (fun q => fderiv ℝ U q ξ) qs :=
        hUGradDiff.clm_apply (differentiableAt_const ξ)
      have hShiftDiff : DifferentiableAt ℝ (fun z : GKEK.Pos d => qs + z) 0 := by
        fun_prop
      have hEvalAt : DifferentiableAt ℝ (fun q => fderiv ℝ U q ξ) (qs + 0) := by
        simpa only [add_zero] using hEval
      exact hEvalAt.comp 0 hShiftDiff
    have hInnerEvalDiff (ξ : GKEK.Pos d) :
        DifferentiableAt ℝ (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 := by
      exact DifferentiableAt.inner ℝ (hTdiff 0) (differentiableAt_const ξ)
    have hFirstEvalDeriv (η ξ : GKEK.Pos d) :
        fderiv ℝ (fun z => fderiv ℝ U (qs + z) ξ) 0 η =
          fderiv ℝ (fun q => fderiv ℝ U q ξ) qs η := by
      have h := fderiv_comp_add_right (𝕜 := ℝ)
        (f := fun q : GKEK.Pos d => fderiv ℝ U q ξ) (x := 0) qs
      simpa only [add_comm, add_zero] using
        congrArg (fun L : GKEK.Pos d →L[ℝ] ℝ => L η) h
    have hGradUEvalDeriv (η ξ : GKEK.Pos d) :
        fderiv ℝ (fun q => fderiv ℝ U q ξ) qs η =
          fderiv ℝ (fderiv ℝ U) qs η ξ := by
      exact fderiv_clm_apply_const (fun q => fderiv ℝ U q) qs η ξ hUGradDiff
    have hInnerEvalDeriv (η ξ : GKEK.Pos d) :
        fderiv ℝ (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 η =
          inner ℝ (matrixCLM (GKEK.hessMat U qs) η) ξ := by
      rw [fderiv_inner_apply ℝ (hTdiff 0) (differentiableAt_const ξ) η]
      simp [ContinuousLinearMap.fderiv]
    have hFderivApply (z ξ : GKEK.Pos d) :
        fderiv ℝ F z ξ =
          fderiv ℝ U (qs + z) ξ - inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ := by
      rw [hFderiv z, hShiftFderiv z]
      change fderiv ℝ U (qs + z) ξ -
        fderiv ℝ (quadForm (GKEK.hessMat U qs)) z ξ = _
      rw [quadForm_fderiv (GKEK.hessMat U qs) hA.1 z ξ]
    ext η ξ
    have hScalarEq :
        (fun z : GKEK.Pos d => fderiv ℝ F z ξ) =
          (fun z => fderiv ℝ U (qs + z) ξ -
            inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) := by
      funext z
      exact hFderivApply z ξ
    have hDerivativeEq := congrArg (fun g : GKEK.Pos d → ℝ => fderiv ℝ g 0 η) hScalarEq
    calc
      (fderiv ℝ (fderiv ℝ F) 0 η) ξ =
          fderiv ℝ (fun z : GKEK.Pos d => fderiv ℝ F z ξ) 0 η := by
            symm
            exact fderiv_clm_apply_const (fun z => fderiv ℝ F z) 0 η ξ hFGradDiff
      _ = fderiv ℝ (fun z => fderiv ℝ U (qs + z) ξ -
          inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 η := hDerivativeEq
      _ = fderiv ℝ (fun z => fderiv ℝ U (qs + z) ξ) 0 η -
          fderiv ℝ (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ) 0 η := by
            change fderiv ℝ
              ((fun z => fderiv ℝ U (qs + z) ξ) -
                (fun z => inner ℝ (matrixCLM (GKEK.hessMat U qs) z) ξ)) 0 η = _
            rw [fderiv_sub (hFirstEvalDiff ξ) (hInnerEvalDiff ξ)]
            simp only [sub_apply]
      _ = fderiv ℝ (fderiv ℝ U) qs η ξ -
          inner ℝ (matrixCLM (GKEK.hessMat U qs) η) ξ := by
            rw [hFirstEvalDeriv η ξ, hGradUEvalDeriv η ξ, hInnerEvalDeriv η ξ]
      _ = 0 := by
            rw [hessMat_bilinear U qs η ξ,
              matrixCLM_inner_comm (GKEK.hessMat U qs) hA.1 η ξ,
              real_inner_comm]
            simp
  obtain ⟨r, C, hr, hC, hball, hbound⟩ :=
    GKEK.Internal.Examples.Std.c3TaylorRemainder hWopen hWconvex hW0 F hF3 hF0 hDF0 hD2F0
  have hFBigO : F =O[𝓝 (0 : GKEK.Pos d)] (fun ξ => ‖ξ‖ ^ 3) := by
    rw [isBigO_iff]
    refine ⟨C, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : GKEK.Pos d) hr] with ξ hξ
    have hξnorm : ‖ξ‖ < r := by
      simpa [Metric.mem_ball] using hξ
    simpa only [F, Real.norm_eq_abs, norm_pow,
      abs_of_nonneg (norm_nonneg ξ)] using (hbound ξ hξnorm).1
  have hTargetEq :
      (fun ξ : GKEK.Pos d => U (qs + ξ) - Hs -
        (1 / 2) * (WithLp.ofLp ξ ⬝ᵥ GKEK.hessMat U qs *ᵥ WithLp.ofLp ξ)) = F := by
    funext ξ
    simp [F, quadForm_eq_dotProduct]
  rw [hTargetEq]
  exact hFBigO

end GKEK.Internal.Examples.Quadratic

end
