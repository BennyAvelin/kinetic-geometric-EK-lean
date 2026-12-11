/-
Copyright (c) 2026 Benny Avelin, Marçal Font. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShEqPlaneProfileComparison
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesTransverseGenerator

/-!
# Transverse supersolution barrier

Equation (sh:eq:trans-barrier). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open InnerProductSpace
open GKEK
open scoped ENNReal NNReal ContDiff Laplacian

namespace GKEK.Internal.Cusp

private theorem cuspBarrier_bounded_intervalIntegrable {j : ℝ → ℝ} {M : ℝ}
    (hj : Measurable j) (hbound : ∀ t, ‖j t‖ ≤ M) :
    ∀ a b, IntervalIntegrable j volume a b := by
  have hjIcc (a b : ℝ) : IntegrableOn j (Icc (min a b) (max a b)) volume := by
    apply IntegrableOn.of_bound measure_Icc_lt_top hj.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound t
  intro a b
  rw [intervalIntegrable_iff]
  exact (hjIcc a b).mono_set (by simpa [uIcc] using uIoc_subset_uIcc (a := a) (b := b))

private theorem cuspBarrierPrimitive_lipschitz {j : ℝ → ℝ} {M : ℝ}
    (hj : Measurable j) (hM : 0 ≤ M) (hbound : ∀ t, ‖j t‖ ≤ M) :
    LipschitzWith ⟨M, hM⟩ (fun s => ∫ t in (0 : ℝ)..s, j t ∂volume) := by
  have hjInt := cuspBarrier_bounded_intervalIntegrable hj hbound
  let L : NNReal := ⟨M, hM⟩
  apply LipschitzWith.of_dist_le_mul (K := L)
  intro x y
  have hsub : (∫ t in (0 : ℝ)..y, j t ∂volume) -
      (∫ t in (0 : ℝ)..x, j t ∂volume) = ∫ t in x..y, j t ∂volume :=
    intervalIntegral.integral_interval_sub_left (hjInt 0 y) (hjInt 0 x)
  rw [dist_eq_norm]
  calc
    ‖(∫ t in (0 : ℝ)..x, j t ∂volume) - (∫ t in (0 : ℝ)..y, j t ∂volume)‖ =
        ‖∫ t in x..y, j t ∂volume‖ := by rw [← hsub]; simp [norm_sub_rev]
    _ ≤ M * |y - x| := intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t _ => hbound t)
    _ = (L : ℝ) * dist x y := by
      have hL : (L : ℝ) = M := by
        dsimp [L]
        exact NNReal.coe_mk M hM
      rw [Real.dist_eq, abs_sub_comm, ← hL]

private theorem cuspBarrier_ae_differentiableAt_of_locallyLipschitz
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]
    (μ : Measure F) [MeasureTheory.Measure.IsAddHaarMeasure μ]
    (g : F → ℝ) (hg : LocallyLipschitz g) :
    ∀ᵐ x ∂μ, DifferentiableAt ℝ g x := by
  have hballs (n : ℕ) : ∀ᵐ x ∂μ,
      x ∈ Metric.closedBall (0 : F) (n : ℝ) →
        DifferentiableWithinAt ℝ g (Metric.closedBall (0 : F) (n : ℝ)) x := by
    obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall (0 : F) (n : ℝ)) hg.locallyLipschitzOn
    exact hK.ae_differentiableWithinAt_of_mem
  have hballDiff (n : ℕ) :
      ∀ᵐ x ∂(μ.restrict (Metric.ball (0 : F) (n : ℝ))), DifferentiableAt ℝ g x := by
    rw [ae_restrict_iff' measurableSet_ball]
    filter_upwards [hballs (n + 1)] with x hx hxball
    have hinner : x ∈ Metric.ball (0 : F) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_ball (by norm_num) hxball
    have hclosed : x ∈ Metric.closedBall (0 : F) ((n + 1 : ℕ) : ℝ) :=
      Metric.ball_subset_closedBall hinner
    exact (hx hclosed).differentiableAt (Metric.closedBall_mem_nhds_of_mem hinner)
  have hcover : (⋃ n : ℕ, Metric.ball (0 : F) (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x (0 : F))
    exact ⟨n, by simpa using hn⟩
  have hAE := (ae_restrict_iUnion_iff (μ := μ)
    (s := fun n : ℕ => Metric.ball (0 : F) (n : ℝ))
    (p := fun x => DifferentiableAt ℝ g x)).2 hballDiff
  simpa [hcover] using hAE

private theorem cuspBarrierNormSqDifferentiableAt {N : ℕ}
    (x : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2) x :=
  DifferentiableAt.norm_sq ℝ differentiableAt_id

private theorem cuspBarrierGradientHalfNormSq {N : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) :
    gradient (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) v = v := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  rw [toDual_gradient]
  have hfun : (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) =
      fun w => ‖w‖ ^ 2 * (2 : ℝ)⁻¹ := by funext w; ring
  rw [hfun, fderiv_mul_const (cuspBarrierNormSqDifferentiableAt v) (2 : ℝ)⁻¹]
  rw [fderiv_norm_sq_apply]
  change (2⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ v) =
    toDual ℝ (EuclideanSpace ℝ (Fin N)) v
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
  rfl

private theorem cuspBarrierHalfNormSqScalarHessian {N : ℕ}
    (v e : EuclideanSpace ℝ (Fin N)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) =>
      fderiv ℝ (fun w' => ‖w'‖ ^ 2 / 2) w e) v e = inner ℝ e e := by
  have hfun : (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) =
      fun w => ‖w‖ ^ 2 * (2 : ℝ)⁻¹ := by funext w; ring
  have hfd : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) =
      innerSL ℝ := by
    funext x
    rw [hfun, fderiv_mul_const (cuspBarrierNormSqDifferentiableAt x) (2 : ℝ)⁻¹]
    rw [fderiv_norm_sq_apply]
    change (2⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ x) = innerSL ℝ x
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    norm_num
  have hscalar : (fun y : EuclideanSpace ℝ (Fin N) => innerSL ℝ y e) = innerSL ℝ e := by
    funext y
    simp [innerSL_apply_apply, real_inner_comm]
  calc
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ (fun w' => ‖w'‖ ^ 2 / 2) w e) v e =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin N) => innerSL ℝ y e) v e := by rw [hfd]
    _ = inner ℝ e e := by rw [hscalar, ContinuousLinearMap.fderiv]; rfl

private theorem cuspBarrierTransverseGenerator_energy {N : ℕ} (γ ε : ℝ)
    (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E : ℝ) (y v : EuclideanSpace ℝ (Fin N)) :
    cuspTransverseGenerator γ ε W R
      (fun _ _ y' v' => W y' + ‖v'‖ ^ 2 / 2) s E y v =
      -inner ℝ v (gradient (fun y' => R s y') y) - γ * ‖v‖ ^ 2 +
        γ * ε * (N : ℝ) := by
  have hW : gradient (fun y' : EuclideanSpace ℝ (Fin N) => W y' + ‖v‖ ^ 2 / 2) y =
      gradient W y := by simp [gradient]
  have hv : gradient (fun v' : EuclideanSpace ℝ (Fin N) => W y + ‖v'‖ ^ 2 / 2) v = v := by
    simpa [gradient] using cuspBarrierGradientHalfNormSq v
  have hterm (i : Fin N) :
      fderiv ℝ (fun v' => fderiv ℝ
        (fun v'' : EuclideanSpace ℝ (Fin N) => W y + ‖v''‖ ^ 2 / 2) v'
        (EuclideanSpace.single i (1 : ℝ))) v (EuclideanSpace.single i (1 : ℝ)) =
          inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) := by
    simp only [fderiv_const_add]
    exact cuspBarrierHalfNormSqScalarHessian v (EuclideanSpace.single i (1 : ℝ))
  have htrace : (∑ i : Fin N,
      fderiv ℝ (fun v' => fderiv ℝ
        (fun v'' : EuclideanSpace ℝ (Fin N) => W y + ‖v''‖ ^ 2 / 2) v'
        (EuclideanSpace.single i (1 : ℝ))) v (EuclideanSpace.single i (1 : ℝ))) = (N : ℝ) := by
    calc
      _ = ∑ i : Fin N, inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact hterm i
      _ = (N : ℝ) := by simp
  unfold cuspTransverseGenerator
  rw [hW, hv, htrace]
  simp only [inner_add_left, inner_smul_left, real_inner_comm]
  simp
  ring

private theorem cuspBarrierTransverseGenerator_scaledEnergy {N : ℕ}
    (γ ε a b : ℝ) (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (s E : ℝ) (y v : EuclideanSpace ℝ (Fin N)) :
    cuspTransverseGenerator γ ε W R
      (fun _ _ y' v' => a * (W y' + ‖v'‖ ^ 2 / 2) + b) s E y v =
      a * cuspTransverseGenerator γ ε W R
        (fun _ _ y' v' => W y' + ‖v'‖ ^ 2 / 2) s E y v := by
  let H : EuclideanSpace ℝ (Fin N) → ℝ := fun w => W w + ‖w‖ ^ 2 / 2
  have hy : gradient (fun y' => a * (W y' + ‖v‖ ^ 2 / 2) + b) y =
      a • gradient (fun y' => W y' + ‖v‖ ^ 2 / 2) y := by
    have hfun : (fun y' => a * (W y' + ‖v‖ ^ 2 / 2) + b) =
        fun y' => b + a • (fun y' => W y' + ‖v‖ ^ 2 / 2) y' := by
      funext y'
      simp [smul_eq_mul, add_comm]
    have hfd : fderiv ℝ
        (fun y' : EuclideanSpace ℝ (Fin N) => b + a • (fun y'' => W y'' + ‖v‖ ^ 2 / 2) y') y =
        a • fderiv ℝ (fun y' : EuclideanSpace ℝ (Fin N) => W y' + ‖v‖ ^ 2 / 2) y := by
      rw [fderiv_const_add]
      change fderiv ℝ (a • (fun y' : EuclideanSpace ℝ (Fin N) =>
        W y' + ‖v‖ ^ 2 / 2)) y = _
      rw [fderiv_const_smul_field]
      simp only [Pi.smul_apply]
    rw [hfun, gradient, hfd, gradient, map_smul]
  have hv : gradient (fun v' => a * (W y + ‖v'‖ ^ 2 / 2) + b) v = a • v := by
    have hfun : (fun v' => a * (W y + ‖v'‖ ^ 2 / 2) + b) =
        fun v' => (a * W y + b) + a • (fun w : EuclideanSpace ℝ (Fin N) =>
          ‖w‖ ^ 2 / 2) v' := by
      funext v'
      simp [smul_eq_mul]
      ring
    have hgrad : gradient (fun v' => (a * W y + b) + a • (fun w => ‖w‖ ^ 2 / 2) v') v =
        a • gradient (fun w => ‖w‖ ^ 2 / 2) v := by
      have hfd : fderiv ℝ (fun v' : EuclideanSpace ℝ (Fin N) =>
          (a * W y + b) + a • (fun w => ‖w‖ ^ 2 / 2) v') v =
          a • fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) v := by
        rw [fderiv_const_add]
        change fderiv ℝ (a • (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2)) v = _
        rw [fderiv_const_smul_field]
        simp only [Pi.smul_apply]
      rw [gradient, hfd, gradient, map_smul]
    rw [hfun, hgrad, cuspBarrierGradientHalfNormSq]
  have hterm (i : Fin N) :
      fderiv ℝ (fun v' => fderiv ℝ
        (fun v'' : EuclideanSpace ℝ (Fin N) =>
          a * (W y + ‖v''‖ ^ 2 / 2) + b) v'
        (EuclideanSpace.single i (1 : ℝ))) v (EuclideanSpace.single i (1 : ℝ)) =
          a * inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) := by
    let e := EuclideanSpace.single i (1 : ℝ)
    have hinner (v' : EuclideanSpace ℝ (Fin N)) :
        fderiv ℝ (fun v'' : EuclideanSpace ℝ (Fin N) =>
          a * (W y + ‖v''‖ ^ 2 / 2) + b) v' e =
          a * fderiv ℝ (fun v'' : EuclideanSpace ℝ (Fin N) =>
            ‖v''‖ ^ 2 / 2) v' e := by
      have hfun : (fun v'' : EuclideanSpace ℝ (Fin N) =>
          a * (W y + ‖v''‖ ^ 2 / 2) + b) =
          fun v'' => (a * W y + b) + a • (fun w => ‖w‖ ^ 2 / 2) v'' := by
        funext v''
        simp [smul_eq_mul]
        ring
      rw [hfun]
      change fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) =>
        a * W y + b + a • (fun w' => ‖w'‖ ^ 2 / 2) w) v' e = _
      rw [fderiv_const_add]
      change fderiv ℝ (a • (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2)) v' e = _
      rw [fderiv_const_smul_field]
      simp only [Pi.smul_apply]
      rfl
    have houterFun : (fun v' => fderiv ℝ
        (fun v'' : EuclideanSpace ℝ (Fin N) =>
          a * (W y + ‖v''‖ ^ 2 / 2) + b) v' e) =
        fun v' => a * fderiv ℝ
          (fun v'' : EuclideanSpace ℝ (Fin N) => ‖v''‖ ^ 2 / 2) v' e := by
      funext v'
      exact hinner v'
    calc
      _ = fderiv ℝ (fun v' => a * fderiv ℝ
          (fun v'' : EuclideanSpace ℝ (Fin N) => ‖v''‖ ^ 2 / 2) v' e)
          v e := by rw [houterFun]
      _ = a * fderiv ℝ (fun v' => fderiv ℝ
          (fun v'' : EuclideanSpace ℝ (Fin N) => ‖v''‖ ^ 2 / 2) v' e) v e := by
            rw [show (fun v' => a * fderiv ℝ
              (fun v'' : EuclideanSpace ℝ (Fin N) => ‖v''‖ ^ 2 / 2) v' e) =
              a • (fun v' => fderiv ℝ
                (fun v'' : EuclideanSpace ℝ (Fin N) => ‖v''‖ ^ 2 / 2) v' e) by
                  funext v'; simp [smul_eq_mul]]
            rw [fderiv_const_smul_field]
            rfl
      _ = a * inner ℝ e e := by rw [cuspBarrierHalfNormSqScalarHessian]
  have htrace : (∑ i : Fin N,
      fderiv ℝ (fun v' => fderiv ℝ
        (fun v'' : EuclideanSpace ℝ (Fin N) =>
          a * (W y + ‖v''‖ ^ 2 / 2) + b) v'
        (EuclideanSpace.single i (1 : ℝ))) v
          (EuclideanSpace.single i (1 : ℝ))) = a * (N : ℝ) := by
    calc
      _ = ∑ i : Fin N, a * inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (EuclideanSpace.single i (1 : ℝ)) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hterm i
      _ = a * (N : ℝ) := by
        rw [← Finset.mul_sum]
        simp
  rw [cuspBarrierTransverseGenerator_energy]
  unfold cuspTransverseGenerator
  rw [hy, hv, htrace]
  have hW : gradient (fun y' : EuclideanSpace ℝ (Fin N) => W y' + ‖v‖ ^ 2 / 2) y =
      gradient W y := by simp [gradient]
  rw [hW]
  rw [inner_smul_right_eq_smul, inner_add_left, inner_add_left,
    inner_smul_left, inner_gradient_left, inner_gradient_left]
  have hWlin : (fderiv ℝ W y) (a • v) = a * (fderiv ℝ W y v) := by
    rw [map_smul]
    simp only [smul_eq_mul]
  have hRlin : (fderiv ℝ (R s) y) (a • v) = a * (fderiv ℝ (R s) y v) := by
    rw [map_smul]
    simp only [smul_eq_mul]
  rw [inner_gradient_right, hWlin, hRlin, inner_gradient_right]
  rw [inner_smul_right_eq_smul]
  simp only [smul_eq_mul, starRingEnd_apply, star_trivial, real_inner_self_eq_norm_sq]
  ring

private theorem cuspBarrierPotential_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (f : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hG : ConvexOn ℝ Set.univ G)
    (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      (cuspPlaneData Ψ U Hstar f G).potential y) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hcoord : LocallyLipschitz (fun y : E => ((0 : ℝ), y)) := by
    have hfst : LipschitzWith 0 (fun _ : E => (0 : ℝ)) := LipschitzWith.const _
    have hlip : LipschitzWith 1 (fun y : E => ((0 : ℝ), y)) := by
      simpa using hfst.prodMk LipschitzWith.id
    exact hlip.locallyLipschitz
  have hrem : LocallyLipschitz (fun z : ℝ × E => cuspRemainder Ψ U Hstar f G z.1 z.2) := by
    let coord : ℝ × E → Pos d := fun z => Ψ.symm (WithLp.toLp 2 z)
    have hcoord' : LocallyLipschitz coord := by
      dsimp [coord]
      exact (AffineIsometryEquiv.lipschitzWith Ψ.symm).comp
        (WithLp.prod_lipschitzWith_toLp 2 ℝ E) |>.locallyLipschitz
    have hu₁ : LocallyLipschitz (fun z : ℝ × E => U (coord z)) := hU.comp hcoord'
    have hf' : LocallyLipschitz (fun z : ℝ × E => f z.1) :=
      hf.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
    have hG' : LocallyLipschitz (fun z : ℝ × E => G z.2) :=
      hG.locallyLipschitz.comp LipschitzWith.prod_snd.locallyLipschitz
    change LocallyLipschitz (fun z : ℝ × E =>
      U (coord z) - (Hstar - f z.1 + G z.2))
    exact hu₁.sub ((LocallyLipschitz.const Hstar).sub hf' |>.add hG')
  have hG' : LocallyLipschitz G := hG.locallyLipschitz
  have hrem0 : LocallyLipschitz (fun y : E => cuspRemainder Ψ U Hstar f G 0 y) :=
    hrem.comp hcoord
  change LocallyLipschitz (fun y : E => G y + cuspRemainder Ψ U Hstar f G 0 y)
  exact hG'.add hrem0

private theorem cuspBarrierMixedRemainder_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) (U : Pos d → ℝ)
    (Hstar : ℝ) (f : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin (d - 1)) → ℝ)
    (hf : ConvexOn ℝ Set.univ f) (hU : LocallyLipschitz U) :
    LocallyLipschitz (fun z : ℝ × EuclideanSpace ℝ (Fin (d - 1)) =>
      cuspMixedRemainder Ψ U Hstar f G z.1 z.2) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let coord : ℝ × E → Pos d := fun z => Ψ.symm (WithLp.toLp 2 z)
  have hcoord : LocallyLipschitz coord := by
    dsimp [coord]
    exact (AffineIsometryEquiv.lipschitzWith Ψ.symm).comp
      (WithLp.prod_lipschitzWith_toLp 2 ℝ E) |>.locallyLipschitz
  have hzeroMap : LipschitzWith 1 (fun z : ℝ × E => ((0 : ℝ), z.2)) := by
    have hfst : LipschitzWith 0 (fun _ : ℝ × E => (0 : ℝ)) := LipschitzWith.const _
    simpa using hfst.prodMk LipschitzWith.prod_snd
  have hu₁ : LocallyLipschitz (fun z : ℝ × E => U (coord z)) := hU.comp hcoord
  have hu₀ : LocallyLipschitz (fun z : ℝ × E => U (coord (0, z.2))) :=
    hU.comp (hcoord.comp hzeroMap.locallyLipschitz)
  have hf' : LocallyLipschitz (fun z : ℝ × E => f z.1) :=
    hf.locallyLipschitz.comp LipschitzWith.prod_fst.locallyLipschitz
  have hconst : LocallyLipschitz (fun _ : ℝ × E => f 0) := LocallyLipschitz.const _
  have hrepr : (fun z : ℝ × E => cuspMixedRemainder Ψ U Hstar f G z.1 z.2) =
      (fun z => U (coord z) - U (coord (0, z.2)) + (f z.1 - f 0)) := by
    funext z
    simp [coord, cuspMixedRemainder, cuspRemainder]
    ring
  rw [hrepr]
  exact (hu₁.sub hu₀).add (hf'.sub hconst)

private theorem cuspBarrierGenerator_congr_of_localEq {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (ψ₁ ψ₂ : ℝ × Phase d → ℝ)
    (x : Phase d)
    (hq : (fun q => ψ₁ (0, Phase.mk q x.p)) =ᶠ[nhds x.q]
      (fun q => ψ₂ (0, Phase.mk q x.p)))
    (hp : (fun p => ψ₁ (0, Phase.mk x.q p)) =ᶠ[nhds x.p]
      (fun p => ψ₂ (0, Phase.mk x.q p))) :
    GKEK.generator U γ ε ψ₁ (0, x) = GKEK.generator U γ ε ψ₂ (0, x) := by
  have hqgrad : gradient (fun q => ψ₁ (0, Phase.mk q x.p)) x.q =
      gradient (fun q => ψ₂ (0, Phase.mk q x.p)) x.q := by
    unfold gradient
    rw [hq.fderiv_eq]
  have hpgrad : gradient (fun p => ψ₁ (0, Phase.mk x.q p)) x.p =
      gradient (fun p => ψ₂ (0, Phase.mk x.q p)) x.p := by
    unfold gradient
    rw [hp.fderiv_eq]
  have hlap := (InnerProductSpace.laplacian_congr_nhds hp).self_of_nhds
  unfold GKEK.generator GKEK.gradQ GKEK.gradP GKEK.lapP
  rw [hqgrad, hpgrad, hlap]

private theorem cuspBarrierChartPhase_measurePreserving {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (Chart (d - 1))) :
    MeasurePreserving
      (fun z : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))) =>
          cuspChartPhase Ψ z.1.1 z.1.2 z.2.1 z.2.2)
      (volume : Measure ((ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
        (ℝ × EuclideanSpace ℝ (Fin (d - 1))))) (volume : Measure (Phase d)) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let A := ℝ × E
  let toChart : A → Chart (d - 1) := WithLp.toLp 2
  have hto : MeasurePreserving toChart (volume : Measure A) (volume : Measure (Chart (d - 1))) :=
    WithLp.volume_preserving_toLp ℝ E
  have hchart : MeasurePreserving
      (fun z : A × A => (toChart z.1, toChart z.2))
      (volume : Measure (A × A)) (volume : Measure (Chart (d - 1) × Chart (d - 1))) := by
    have h := hto.prod hto
    rw [MeasureTheory.Measure.volume_eq_prod A A,
      MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1))]
    exact h
  have hq : MeasurePreserving (Ψ.symm : Chart (d - 1) → Pos d)
      (volume : Measure (Chart (d - 1))) (volume : Measure (Pos d)) := by
    have hlin : MeasurePreserving (Ψ.symm.linearIsometryEquiv : Chart (d - 1) → Pos d)
        volume volume := LinearIsometryEquiv.measurePreserving _
    have hshift : MeasurePreserving (fun q : Pos d => q + Ψ.symm 0) volume volume :=
      measurePreserving_add_right volume (Ψ.symm 0)
    have h := hshift.comp hlin
    convert h using 1
    funext c
    have hc := Ψ.symm.map_vadd (0 : Chart (d - 1)) c
    simpa using hc
  have hp : MeasurePreserving
      (Ψ.linearIsometryEquiv.symm : Chart (d - 1) → Pos d) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have hcoords : MeasurePreserving
      (fun z : Chart (d - 1) × Chart (d - 1) => (Ψ.symm z.1,
        Ψ.linearIsometryEquiv.symm z.2))
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (Pos d × Pos d)) := by
    rw [MeasureTheory.Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
      MeasureTheory.Measure.volume_eq_prod (Pos d) (Pos d)]
    exact hq.prod hp
  have hphase : MeasurePreserving (WithLp.toLp 2 : Pos d × Pos d → Phase d)
      (volume : Measure (Pos d × Pos d)) (volume : Measure (Phase d)) :=
    WithLp.volume_preserving_toLp (Pos d) (Pos d)
  have h := hphase.comp (hcoords.comp hchart)
  convert h using 1
  funext z
  rfl

/-- Partial face bounds for equation (sh:eq:trans-barrier). On the closure of the common tube the
transverse barrier is nonnegative and is at least one on the transverse energy face. -/
theorem cuspTransverseBarrierFaceBounds {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (C ε K δ θ : ℝ) (Ebar : ℝ → ℝ)
    (hC : 0 < C) (hε : 0 < ε) (hK : 1 ≤ K)
    (hδa : δ < force.positive.controls.a₁) :
    let Y := cuspTransverseWell geo.transverse geo.saddleRadius
    let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
    let B := fun z : Chart (d - 1) × Chart (d - 1) =>
      let q := WithLp.ofLp z.1
      let p := WithLp.ofLp z.2
      cuspTransverseBarrier
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
        geo.unstable force.positive.controls.k force.positive.controls.J ε K δ C q.1 q.2 p.2
    let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
    ∀ z ∈ closure tube,
      0 ≤ B z ∧
        (Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
          K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) → 1 ≤ B z) := by
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let W := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  let B := fun z : Chart (d - 1) × Chart (d - 1) =>
    let q := WithLp.ofLp z.1
    let p := WithLp.ofLp z.2
    cuspTransverseBarrier W geo.unstable force.positive.controls.k force.positive.controls.J
      ε K δ C q.1 q.2 p.2
  let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
  let geom : CuspGeometryData hd U := {
    chart := geo.chart
    height := geo.height
    radius := geo.radius
    radius_pos := geo.radius_pos
    transverseDomain := geo.transverseDomain
    transverseDomain_open := geo.transverseDomain_open
    transverseDomain_convex := geo.transverseDomain_convex
    zero_mem_transverseDomain := geo.zero_mem_transverseDomain
    unstable := geo.unstable
    transverse := geo.transverse
    modulus := geo.modulus
    unstable_convex := geo.unstable_convex
    transverse_convex := geo.transverse_convex
    unstable_nonneg := geo.unstable_nonneg
    transverse_nonneg := geo.transverse_nonneg
    unstable_zero := geo.unstable_zero
    transverse_zero := geo.transverse_zero
    modulus_monotone := geo.modulus_monotone
    modulus_nonneg := geo.modulus_nonneg
    modulus_zero := geo.modulus_zero
    modulus_small := geo.modulus_small
    split := geo.split
    compactRadius := geo.compactRadius
    compactRadius_pos := geo.compactRadius_pos
    compactSublevel := geo.compactSublevel
    compactSublevel_subset := geo.compactSublevel_subset
    saddleRadius := geo.saddleRadius
    saddleRadius_pos := geo.saddleRadius_pos
    saddleRadius_le := geo.saddleRadius_le
    modulus_eighth := geo.modulus_eighth
  }
  have hprofile := cuspPlaneProfileComparison hd U geom
  have hUcont : Continuous U := hstand.lip.continuous
  have hGcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hcoordinates : Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.chart.symm (WithLp.toLp 2 (0, y))) := by
    exact geo.chart.symm.continuous.comp (by fun_prop)
  have hWcont : Continuous W := by
    change Continuous (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
      geo.transverse y +
        (U (geo.chart.symm (WithLp.toLp 2 (0, y))) -
          (geo.height - geo.unstable 0 + geo.transverse y)))
    exact hGcont.add
      ((hUcont.comp hcoordinates).sub (continuous_const.add hGcont))
  have hWnonneg : ∀ y ∈ closure Y, 0 ≤ W y := by
    have hYnonneg : ∀ y ∈ Y, 0 ≤ W y := by
      intro y hy
      have hlow := (hprofile.2 y hy).1
      have hG := geo.transverse_nonneg y
      dsimp [W]
      exact le_trans (by positivity) hlow
    have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin (d - 1)) | 0 ≤ W y} :=
      isClosed_Ici.preimage hWcont
    have hYsub : Y ⊆ {y : EuclideanSpace ℝ (Fin (d - 1)) | 0 ≤ W y} := by
      intro y hy
      exact hYnonneg y hy
    intro y hy
    exact closure_minimal hYsub hclosed hy
  have hk_nonneg : ∀ t ∈ Ico 0 force.positive.controls.a₁,
      0 ≤ force.positive.controls.k t := by
    intro t ht
    have hzero : (0 : ℝ) ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨le_rfl, force.positive.controls.a₁_pos⟩
    have hmono := force.positive.controls.k_monotone hzero ht ht.1
    simpa [force.positive.controls.k_zero] using hmono
  have hqprojection : ∀ z ∈ closure tube,
      (WithLp.ofLp z.1).2 ∈ closure Y := by
    let f : Chart (d - 1) × Chart (d - 1) → EuclideanSpace ℝ (Fin (d - 1)) :=
      fun z => (WithLp.ofLp z.1).2
    have hfcont : Continuous f := by
      change Continuous (fun z : Chart (d - 1) × Chart (d - 1) =>
        (WithLp.ofLp z.1).2)
      exact continuous_snd.comp
        ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
    have hclosed : IsClosed (f ⁻¹' closure Y) := isClosed_closure.preimage hfcont
    have hsub : tube ⊆ f ⁻¹' closure Y := by
      intro z hz
      simp only [tube, cuspTube, Set.mem_ofPred_eq] at hz
      rcases hz with ⟨_, _, _, _, hy, _⟩
      exact subset_closure hy
    have hclosure := closure_minimal hsub hclosed
    intro z hz
    exact hclosure hz
  change ∀ z ∈ closure tube,
    0 ≤ B z ∧
      (Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
        K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) → 1 ≤ B z)
  intro z hz
  have hzq := hqprojection z hz
  have hztube : z ∈ closure tube := hz
  have hq₁cont : Continuous
      (fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).1) := by
    exact continuous_fst.comp
      ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)
  have hzcoords :
      0 ≤ (WithLp.ofLp z.1).1 ∧
      (WithLp.ofLp z.1).1 ≤ δ := by
    have hclosed : IsClosed {z : Chart (d - 1) × Chart (d - 1) |
        0 ≤ (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 ≤ δ} := by
      exact (isClosed_Ici.preimage hq₁cont).inter
        (isClosed_Iic.preimage hq₁cont)
    have hsub : tube ⊆ {z : Chart (d - 1) × Chart (d - 1) |
        0 ≤ (WithLp.ofLp z.1).1 ∧ (WithLp.ofLp z.1).1 ≤ δ} := by
      intro z hz
      simp only [tube, cuspTube, Set.mem_ofPred_eq] at hz
      rcases hz with ⟨h0, hδ', _, _, _, _⟩
      exact ⟨h0.le, hδ'.le⟩
    exact closure_minimal hsub hclosed hz
  have hdenom : 0 < K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) := by
    apply mul_pos (by linarith)
    apply lt_of_lt_of_le hε
    have hk := hk_nonneg _ ⟨hzcoords.1, lt_of_le_of_lt hzcoords.2 hδa⟩
    linarith
  have hint : 0 ≤ ∫ t in (WithLp.ofLp z.1).1..δ,
      (ε + force.positive.controls.J t ^ 2) /
        (Real.sqrt (ε + geo.unstable t) *
          (ε + force.positive.controls.k t)) ∂volume := by
    apply intervalIntegral.integral_nonneg hzcoords.2
    intro t ht
    have ht0 : 0 ≤ t := le_trans hzcoords.1 ht.1
    have hta : t < force.positive.controls.a₁ := lt_of_le_of_lt ht.2 hδa
    have htk : t ∈ Ico 0 force.positive.controls.a₁ := ⟨ht0, hta⟩
    have hsqrt : 0 < Real.sqrt (ε + geo.unstable t) :=
      Real.sqrt_pos.2 (by linarith [geo.unstable_nonneg t])
    have hk : 0 ≤ force.positive.controls.k t := hk_nonneg t htk
    have hs : 0 < ε + force.positive.controls.k t := by linarith
    positivity
  have hQnonneg : 0 ≤ Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 := by
    change 0 ≤ W (WithLp.ofLp z.1).2 + ‖(WithLp.ofLp z.2).2‖ ^ 2 / 2
    exact add_nonneg (hWnonneg _ hzq) (by positivity)
  have hKeps : 0 < K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) := hdenom
  have hBnonneg : 0 ≤ B z := by
    dsimp [B, cuspTransverseBarrier]
    exact add_nonneg (div_nonneg hQnonneg hdenom.le)
      (mul_nonneg (div_nonneg hC.le (by linarith)) hint)
  refine ⟨hBnonneg, ?_⟩
  intro hface
  have hbarrier_eq :
      cuspTransverseBarrier W geo.unstable force.positive.controls.k
        force.positive.controls.J ε K δ C (WithLp.ofLp z.1).1
        (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
      1 + (C / K) *
          ∫ t in (WithLp.ofLp z.1).1..δ,
            (ε + force.positive.controls.J t ^ 2) /
              (Real.sqrt (ε + geo.unstable t) *
                (ε + force.positive.controls.k t)) ∂volume := by
    have hface' : cuspTransverseEnergy W (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).2 = K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) := by
      change Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 = _ at hface
      exact hface
    unfold cuspTransverseBarrier
    rw [hface', div_self (ne_of_gt hdenom)]
  change 1 ≤ cuspTransverseBarrier W geo.unstable force.positive.controls.k
    force.positive.controls.J ε K δ C (WithLp.ofLp z.1).1
    (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2
  rw [hbarrier_eq]
  have htail : 0 ≤ (C / K) *
      ∫ t in (WithLp.ofLp z.1).1..δ,
        (ε + force.positive.controls.J t ^ 2) /
          (Real.sqrt (ε + geo.unstable t) *
            (ε + force.positive.controls.k t)) ∂volume :=
    mul_nonneg (div_nonneg hC.le (by linarith)) hint
  linarith

private theorem cuspTransverseGenerator_congr {N : ℕ} (γ ε : ℝ)
    (W : EuclideanSpace ℝ (Fin N) → ℝ)
    (R : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (φ ψ : ℝ → ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (s e : ℝ) (y v : EuclideanSpace ℝ (Fin N))
    (h : ∀ y' v', φ s e y' v' = ψ s e y' v') :
    cuspTransverseGenerator γ ε W R φ s e y v =
      cuspTransverseGenerator γ ε W R ψ s e y v := by
  have hy : (fun y' => φ s e y' v) = (fun y' => ψ s e y' v) := funext (fun y' => h y' v)
  have hv : (fun v' => φ s e y v') = (fun v' => ψ s e y v') := funext (h y)
  simp only [cuspTransverseGenerator, hy, hv]

/-- The full transverse supersolution barrier of equation (sh:eq:trans-barrier). -/
theorem cuspTransverseBarrierSuperSolution {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (γ c₀ C₀ : ℝ) (hγ : 0 < γ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C, 0 < C ∧ ∀ ε K δ θ,
      0 < ε → 1 ≤ K → 0 < δ → δ < force.positive.controls.a₁ →
      0 < θ → θ ≤ c₀ / 4 →
      ∀ Ebar : ℝ → ℝ,
      (∀ t ∈ Icc 0 δ,
        c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
        2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) →
      (let Y := cuspTransverseWell geo.transverse geo.saddleRadius
       let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
       let B := fun z : Chart (d - 1) × Chart (d - 1) =>
         let q := WithLp.ofLp z.1
         let p := WithLp.ofLp z.2
         cuspTransverseBarrier
           (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
           geo.unstable force.positive.controls.k force.positive.controls.J ε K δ C q.1 q.2 p.2
       let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
       (∀ z ∈ closure tube, 0 ≤ B z) ∧
       (∀ z ∈ closure tube,
         Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
           K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) → 1 ≤ B z) ∧
       ∀ᵐ z ∂(volume.restrict tube),
         GKEK.generator U γ ε
           (fun w : ℝ × Phase d => B (cuspPhaseCoordinates geo.chart w.2))
           (0, cuspChartPhase geo.chart
             (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
             (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ 0) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  let W := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  obtain ⟨Cγ, hCγ, hDrift⟩ :=
    cuspTransverseEnergyDrift hd U qa qb geo hstand force γ hγ
  let C := Cγ / Real.sqrt (c₀ / 2) + C₀ / C₀
  have hroot : 0 < Real.sqrt (c₀ / 2) := Real.sqrt_pos.2 (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCabsorb : Cγ ≤ C * Real.sqrt (c₀ / 2) := by
    dsimp [C]
    have hratio : 0 < C₀ / C₀ := div_pos hC₀ hC₀
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hroot)]
    nlinarith
  refine ⟨C, hC, ?_⟩
  intro ε K δ θ hε hK hδ hδa hθ hθc Ebar hEbar
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let B := fun z : Chart (d - 1) × Chart (d - 1) =>
    let q := WithLp.ofLp z.1
    let p := WithLp.ofLp z.2
    cuspTransverseBarrier W geo.unstable force.positive.controls.k force.positive.controls.J
      ε K δ C q.1 q.2 p.2
  let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
  let geom : CuspGeometryData hd U := {
    chart := geo.chart
    height := geo.height
    radius := geo.radius
    radius_pos := geo.radius_pos
    transverseDomain := geo.transverseDomain
    transverseDomain_open := geo.transverseDomain_open
    transverseDomain_convex := geo.transverseDomain_convex
    zero_mem_transverseDomain := geo.zero_mem_transverseDomain
    unstable := geo.unstable
    transverse := geo.transverse
    modulus := geo.modulus
    unstable_convex := geo.unstable_convex
    transverse_convex := geo.transverse_convex
    unstable_nonneg := geo.unstable_nonneg
    transverse_nonneg := geo.transverse_nonneg
    unstable_zero := geo.unstable_zero
    transverse_zero := geo.transverse_zero
    modulus_monotone := geo.modulus_monotone
    modulus_nonneg := geo.modulus_nonneg
    modulus_zero := geo.modulus_zero
    modulus_small := geo.modulus_small
    split := geo.split
    compactRadius := geo.compactRadius
    compactRadius_pos := geo.compactRadius_pos
    compactSublevel := geo.compactSublevel
    compactSublevel_subset := geo.compactSublevel_subset
    saddleRadius := geo.saddleRadius
    saddleRadius_pos := geo.saddleRadius_pos
    saddleRadius_le := geo.saddleRadius_le
    modulus_eighth := geo.modulus_eighth
  }
  have hprofile := cuspPlaneProfileComparison hd U geom
  have hWnonnegOnY : ∀ y ∈ Y, 0 ≤ W y := by
    intro y hy
    have hlow := (hprofile.2 y hy).1
    have hG := geo.transverse_nonneg y
    dsimp [W]
    exact le_trans (by positivity) hlow
  have hfaces := cuspTransverseBarrierFaceBounds hd U qa qb geo hstand force C ε K δ θ Ebar
    hC hε hK hδa
  let δ' := (δ + force.positive.controls.a₁) / 2
  have hδδ' : δ ≤ δ' := by dsimp [δ']; linarith
  have hδ'a : δ' < force.positive.controls.a₁ := by dsimp [δ']; linarith
  have hδ'pos : 0 < δ' := lt_of_lt_of_le hδ hδδ'
  have hkLoc : LocallyLipschitzOn (Icc 0 δ') force.positive.controls.k :=
    force.positive.controls.k_locally_lipschitz.mono (by
      intro t ht
      exact ⟨ht.1, lt_of_le_of_lt ht.2 hδ'a⟩)
  have hcompact : IsCompact (Icc (0 : ℝ) δ') :=
    CompactIccSpace.isCompact_Icc (a := 0) (b := δ')
  obtain ⟨Lk, hkLip⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hcompact hkLoc
  obtain ⟨kExt, hkExtLip, hkExtEq⟩ := hkLip.extend_real
  let clamp : ℝ → ℝ := fun t => max 0 (min t δ')
  have hminLip : LipschitzWith 1 (fun t : ℝ => min t δ') := by
    have hp : LipschitzWith 1 (fun t : ℝ => (t, δ')) := by
      simpa using LipschitzWith.id.prodMk (LipschitzWith.const δ')
    simpa [Function.comp_def] using lipschitzWith_min.comp hp
  have hclampLip : LipschitzWith 1 clamp := by
    have hp : LipschitzWith 1 (fun t : ℝ => ((0 : ℝ), min t δ')) := by
      simpa using (LipschitzWith.const (0 : ℝ)).prodMk hminLip
    simpa [clamp, Function.comp_def] using lipschitzWith_max.comp hp
  have hclampLL : LocallyLipschitz clamp := hclampLip.locallyLipschitz
  have hclampMono : Monotone clamp := by
    intro x y hxy
    dsimp [clamp]
    exact max_le_max le_rfl (min_le_min hxy le_rfl)
  have hclampRange (t : ℝ) : clamp t ∈ Icc 0 δ' := by
    dsimp [clamp]
    exact ⟨le_max_left _ _, max_le_iff.mpr ⟨le_of_lt hδ'pos, min_le_right _ _⟩⟩
  let kbar : ℝ → ℝ := fun t => kExt (clamp t)
  have hkbarLL : LocallyLipschitz kbar := by
    dsimp [kbar]
    exact hkExtLip.locallyLipschitz.comp hclampLL
  have hkbarEq (t : ℝ) : kbar t = force.positive.controls.k (clamp t) := by
    dsimp [kbar]
    exact (hkExtEq (hclampRange t)).symm
  have hkbarMono : Monotone kbar := by
    intro x y hxy
    rw [hkbarEq, hkbarEq]
    apply force.positive.controls.k_monotone
      ⟨(hclampRange x).1, lt_of_le_of_lt (hclampRange x).2 hδ'a⟩
      ⟨(hclampRange y).1, lt_of_le_of_lt (hclampRange y).2 hδ'a⟩
      (hclampMono hxy)
  have hkbarNonneg (t : ℝ) : 0 ≤ kbar t := by
    rw [hkbarEq]
    have hz : (0 : ℝ) ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨le_rfl, force.positive.controls.a₁_pos⟩
    have ht : clamp t ∈ Ico 0 force.positive.controls.a₁ :=
      ⟨(hclampRange t).1, lt_of_le_of_lt (hclampRange t).2 hδ'a⟩
    have hmono := force.positive.controls.k_monotone hz ht (hclampRange t).1
    simpa [force.positive.controls.k_zero] using hmono
  have hkbarEqOn (t : ℝ) (ht : t ∈ Icc 0 δ) :
      kbar t = force.positive.controls.k t := by
    rw [hkbarEq]
    simp [clamp, min_eq_left (le_trans ht.2 hδδ'), max_eq_right ht.1]
  let Iforce := Ico 0 force.positive.controls.a₁
  let Jext : ℝ → ℝ := fun t => if t ∈ Iforce then force.positive.controls.J t else 0
  have hJmeas : Measurable Jext := by
    simpa [Jext, Iforce] using
      force.positive.controls.J_measurable.dite measurable_const measurableSet_Ico
  obtain ⟨MJ, hMJ⟩ := force.positive.controls.J_locally_bounded (Icc 0 δ')
    hcompact (by
      intro t ht
      exact ⟨ht.1, lt_of_le_of_lt ht.2 hδ'a⟩)
  have hMJnonneg : 0 ≤ MJ := by
    have hJ0 := force.positive.controls.J_nonneg 0
      ⟨le_rfl, force.positive.controls.a₁_pos⟩
    have hM0 := hMJ 0 ⟨le_rfl, hδ'pos.le⟩
    linarith
  have hJextBound (t : ℝ) (ht : t ∈ Icc 0 δ') : ‖Jext t‖ ≤ MJ := by
    have htI : t ∈ Iforce := ⟨ht.1, lt_of_le_of_lt ht.2 hδ'a⟩
    have hJnonneg := force.positive.controls.J_nonneg t htI
    have heq : Jext t = force.positive.controls.J t := by
      change (if t ∈ Iforce then force.positive.controls.J t else 0) = _
      rw [ite_eq_left htI]
    rw [heq, Real.norm_eq_abs, abs_of_nonneg hJnonneg]
    exact hMJ t ht
  let jcut : ℝ → ℝ := fun t =>
    if t ∈ Icc 0 δ' then
      (ε + Jext t ^ 2) /
        (Real.sqrt (ε + geo.unstable t) * (ε + kbar t))
    else 0
  have hjraw : Measurable (fun t =>
      (ε + Jext t ^ 2) /
        (Real.sqrt (ε + geo.unstable t) * (ε + kbar t))) := by
    have hfcont : Continuous geo.unstable :=
      geo.unstable_convex.locallyLipschitz.continuous
    have hkcont : Continuous kbar := hkbarLL.continuous
    fun_prop
  have hjcutMeas : Measurable jcut := by
    dsimp [jcut]
    exact hjraw.ite measurableSet_Icc measurable_const
  let Mj := (ε + MJ ^ 2) / (Real.sqrt ε * ε)
  have hMjpos : 0 < Mj := by dsimp [Mj]; positivity
  have hjcutBound (t : ℝ) : ‖jcut t‖ ≤ Mj := by
    by_cases ht : t ∈ Icc 0 δ'
    · have hJbound := hJextBound t ht
      have hJabs : |Jext t| ≤ MJ := by
        simpa [Real.norm_eq_abs] using hJbound
      have hnum : 0 ≤ ε + Jext t ^ 2 := by positivity
      have hnumle : ε + Jext t ^ 2 ≤ ε + MJ ^ 2 := by
        have habs : |Jext t| ≤ |MJ| := by
          simpa [abs_of_nonneg hMJnonneg] using hJabs
        have hsq : Jext t ^ 2 ≤ MJ ^ 2 := (sq_le_sq).2 habs
        linarith
      have hrootε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
      have hrootle : Real.sqrt ε ≤ Real.sqrt (ε + geo.unstable t) :=
        Real.sqrt_le_sqrt (by linarith [geo.unstable_nonneg t])
      have hdenle : Real.sqrt ε * ε ≤
          Real.sqrt (ε + geo.unstable t) * (ε + kbar t) :=
        mul_le_mul hrootle (by linarith [hkbarNonneg t]) (by positivity)
          (by positivity)
      have hdenpos : 0 < Real.sqrt ε * ε := mul_pos hrootε hε
      have hdenactual : 0 <
          Real.sqrt (ε + geo.unstable t) * (ε + kbar t) := by
        apply mul_pos
        · exact Real.sqrt_pos.2 (by linarith [geo.unstable_nonneg t])
        · linarith [hkbarNonneg t]
      have hratio := div_le_div₀ (by positivity) hnumle hdenpos hdenle
      have hcut : jcut t = (ε + Jext t ^ 2) /
          (Real.sqrt (ε + geo.unstable t) * (ε + kbar t)) := by
        change (if t ∈ Icc 0 δ' then _ else 0) = _
        rw [ite_eq_left ht]
      rw [hcut]
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hdenactual.le)]
      dsimp [Mj]
      exact hratio
    · have hcut : jcut t = 0 := by
        change (if t ∈ Icc 0 δ' then _ else 0) = 0
        rw [ite_eq_right ht]
      rw [hcut]
      norm_num
      exact le_of_lt hMjpos
  have hJcutInt (a b : ℝ) : IntervalIntegrable jcut volume a b :=
    cuspBarrier_bounded_intervalIntegrable hjcutMeas hjcutBound a b
  let MjNN : NNReal := ⟨Mj, le_of_lt hMjpos⟩
  have hPll : LipschitzWith MjNN
      (fun s => ∫ t in (0 : ℝ)..s, jcut t ∂volume) :=
    cuspBarrierPrimitive_lipschitz hjcutMeas (le_of_lt hMjpos) hjcutBound
  let P : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, jcut t ∂volume
  let a : ℝ → ℝ := fun s => 1 / (K * (ε + kbar s))
  let b : ℝ → ℝ := fun s => C / K * (P δ - P s)
  have hkbarLip : LipschitzWith (Lk * 1) kbar := by
    dsimp [kbar]
    exact hkExtLip.comp hclampLip
  let Lbar : ℝ := (Lk * 1 : NNReal)
  have hLbar : 0 ≤ Lbar := by positivity
  have hKnonneg : 0 ≤ K := by linarith
  let D : ℝ → ℝ := fun s => K * (ε + kbar s)
  let Lden : ℝ := K * Lbar
  have hDlow (s : ℝ) : K * ε ≤ D s := by
    dsimp [D]
    nlinarith [hkbarNonneg s, hKnonneg]
  have hDpos (s : ℝ) : 0 < D s := by
    dsimp [D]
    exact mul_pos (by linarith) (by linarith [hkbarNonneg s])
  have hKpos : 0 < K := by linarith
  have hDdist (s t : ℝ) : |D s - D t| ≤ Lden * |s - t| := by
    have hkdist : |kbar s - kbar t| ≤ Lbar * |s - t| := by
      have h := hkbarLip.dist_le_mul s t
      simpa [Lbar, Real.dist_eq] using h
    have heq : D s - D t = K * (kbar s - kbar t) := by dsimp [D]; ring
    rw [heq, abs_mul, abs_of_nonneg hKnonneg]
    dsimp [Lden]
    calc
      K * |kbar s - kbar t| ≤ K * (Lbar * |s - t|) :=
        mul_le_mul_of_nonneg_left hkdist hKnonneg
      _ = K * Lbar * |s - t| := by ring
  let La : ℝ := Lden / (K * ε) ^ 2
  have hLapos : 0 ≤ La := by
    dsimp [La, Lden]
    exact div_nonneg (mul_nonneg hKnonneg hLbar) (sq_nonneg _)
  let LaNN : NNReal := ⟨La, hLapos⟩
  have haLip : LipschitzWith LaNN a := by
    apply LipschitzWith.of_dist_le_mul (K := LaNN)
    intro s t
    have hs : 0 < D s := hDpos s
    have ht : 0 < D t := hDpos t
    have hdiff : 1 / D s - 1 / D t = (D t - D s) / (D s * D t) := by
      field_simp [ne_of_gt hs, ne_of_gt ht]
    have hden : (K * ε) ^ 2 ≤ D s * D t := by
      calc
        (K * ε) ^ 2 = (K * ε) * (K * ε) := by ring
        _ ≤ D s * D t := mul_le_mul (hDlow s) (hDlow t) (by positivity)
          (le_of_lt (hDpos s))
    rw [Real.dist_eq]
    change |a s - a t| ≤ (LaNN : ℝ) * |s - t|
    rw [show a s - a t = 1 / D s - 1 / D t by rfl, hdiff, abs_div,
      abs_of_pos (mul_pos hs ht)]
    have hratio := div_le_div₀ (by positivity) (hDdist t s) (by positivity) hden
    calc
      |D t - D s| / (D s * D t) ≤ Lden * |t - s| / (K * ε) ^ 2 := hratio
      _ = (LaNN : ℝ) * |s - t| := by
        have hLa : (LaNN : ℝ) = La := NNReal.coe_mk La hLapos
        rw [hLa]
        dsimp [La]
        rw [abs_sub_comm]
        ring
  have haLoc : LocallyLipschitz a := haLip.locallyLipschitz
  have hPloc : LocallyLipschitz P := by
    dsimp [P]
    exact hPll.locallyLipschitz
  have hcoef : 0 ≤ C / K := div_nonneg hC.le (by linarith)
  let Lb : ℝ := (C / K) * Mj
  have hLb : 0 ≤ Lb := mul_nonneg hcoef (le_of_lt hMjpos)
  let LbNN : NNReal := ⟨Lb, hLb⟩
  have hbLip : LipschitzWith LbNN b := by
    apply LipschitzWith.of_dist_le_mul (K := LbNN)
    intro s t
    have hPdist : |P s - P t| ≤ Mj * |s - t| := by
      have h := hPll.dist_le_mul s t
      rw [Real.dist_eq, Real.dist_eq] at h
      change |P s - P t| ≤ (MjNN : ℝ) * |s - t| at h
      have hcast : (MjNN : ℝ) = Mj := by
        dsimp [MjNN]
        exact NNReal.coe_mk Mj (le_of_lt hMjpos)
      rw [hcast] at h
      exact h
    have hdiff : b s - b t = (C / K) * (P t - P s) := by dsimp [b]; ring
    rw [Real.dist_eq]
    change |b s - b t| ≤ (LbNN : ℝ) * |s - t|
    rw [hdiff, abs_mul, abs_of_nonneg hcoef]
    calc
      (C / K) * |P t - P s| ≤ (C / K) * (Mj * |s - t|) :=
        mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hPdist) hcoef
      _ = (LbNN : ℝ) * |s - t| := by
        have hLb' : (LbNN : ℝ) = Lb := NNReal.coe_mk Lb hLb
        rw [hLb']
        dsimp [Lb]
        ring
  have hbLoc : LocallyLipschitz b := hbLip.locallyLipschitz
  let φ : ℝ → ℝ → E → E → ℝ := fun s _ y v =>
    a s * (W y + ‖v‖ ^ 2 / 2) + b s
  have hWloc : LocallyLipschitz W :=
    cuspBarrierPotential_locallyLipschitz geo.chart U geo.height geo.unstable geo.transverse
      geo.unstable_convex geo.transverse_convex hstand.lip
  let R : ℝ → E → ℝ := fun s y =>
    cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y
  have hRloc : LocallyLipschitz (fun z : ℝ × E => R z.1 z.2) := by
    simpa [R] using cuspBarrierMixedRemainder_locallyLipschitz geo.chart U geo.height
      geo.unstable geo.transverse geo.unstable_convex hstand.lip
  have hfloc : LocallyLipschitz geo.unstable := geo.unstable_convex.locallyLipschitz
  let Ω : Set (ℝ × E) := Ioo (-geo.radius) geo.radius ×ˢ geo.transverseDomain
  have hΩ : IsOpen Ω := isOpen_Ioo.prod geo.transverseDomain_open
  have hsplit : ∀ z ∈ Ω,
      U (geo.chart.symm (WithLp.toLp 2 z)) =
        geo.height - geo.unstable z.1 + W z.2 + R z.1 z.2 := by
    intro z hz
    simp [W, R, cuspPlaneData, cuspMixedRemainder, cuspRemainder]
    ring
  let Z := (ℝ × E) × (ℝ × E)
  have hsLip : LipschitzWith 1 (fun z : Z => z.1.1) := by
    change LipschitzWith 1 (Prod.fst ∘ Prod.fst)
    simpa using LipschitzWith.prod_fst.comp LipschitzWith.prod_fst
  have hyLip : LipschitzWith 1 (fun z : Z => z.1.2) := by
    change LipschitzWith 1 (Prod.snd ∘ Prod.fst)
    simpa using LipschitzWith.prod_snd.comp LipschitzWith.prod_fst
  have hvLip : LipschitzWith 1 (fun z : Z => z.2.2) := by
    change LipschitzWith 1 (Prod.snd ∘ Prod.snd)
    simpa using LipschitzWith.prod_snd.comp LipschitzWith.prod_snd
  have hAcomp : LocallyLipschitz (fun z : Z => a z.1.1) :=
    haLoc.comp hsLip.locallyLipschitz
  have hBcomp : LocallyLipschitz (fun z : Z => b z.1.1) :=
    hbLoc.comp hsLip.locallyLipschitz
  have hWcomp : LocallyLipschitz (fun z : Z => W z.1.2) :=
    hWloc.comp hyLip.locallyLipschitz
  have hnormSq : ContDiff ℝ 1
      (fun z : Z => ‖z.2.2‖ ^ 2 / 2) := by
    have hproj : ContDiff ℝ 1 (fun z : Z => z.2.2) := by fun_prop
    exact ((contDiff_norm_sq ℝ).comp hproj).div_const 2
  have hQcomp : LocallyLipschitz (fun z : Z => W z.1.2 + ‖z.2.2‖ ^ 2 / 2) :=
    hWcomp.add hnormSq.locallyLipschitz
  have hpair : LocallyLipschitz (fun z : Z =>
      (a z.1.1, W z.1.2 + ‖z.2.2‖ ^ 2 / 2)) := hAcomp.prodMk hQcomp
  have hmulLoc : LocallyLipschitz (fun p : ℝ × ℝ => p.1 * p.2) := by
    have hmulCont : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
    exact hmulCont.locallyLipschitz
  have hphiLoc : LocallyLipschitz (fun z : Z =>
      φ z.1.1 z.2.1 z.1.2 z.2.2) := by
    change LocallyLipschitz (fun z : Z =>
      a z.1.1 * (W z.1.2 + ‖z.2.2‖ ^ 2 / 2) + b z.1.1)
    exact hmulLoc.comp hpair |>.add hBcomp
  have hφC2 : ∀ s y, ContDiff ℝ 2
      (fun ev : ℝ × E => φ s ev.1 y ev.2) := by
    intro s y
    dsimp [φ]
    have hproj : ContDiff ℝ 2 (fun ev : ℝ × E => ev.2) := by fun_prop
    have hsq : ContDiff ℝ 2 (fun ev : ℝ × E => ‖ev.2‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp hproj
    fun_prop
  have hPsub (s : ℝ) : P δ - P s = ∫ t in s..δ, jcut t ∂volume := by
    dsimp [P]
    exact intervalIntegral.integral_interval_sub_left (hJcutInt 0 δ) (hJcutInt 0 s)
  have hjcutEq (s t : ℝ) (hs : s ∈ Ioo 0 δ) (ht : t ∈ uIcc s δ) :
      jcut t = (ε + force.positive.controls.J t ^ 2) /
        (Real.sqrt (ε + geo.unstable t) * (ε + force.positive.controls.k t)) := by
    have hsle : s ≤ δ := hs.2.le
    have htcc : t ∈ Icc s δ := by simpa only [uIcc_of_le hsle] using ht
    have ht0δ : t ∈ Icc 0 δ := ⟨le_trans hs.1.le htcc.1, htcc.2⟩
    have ht0δ' : t ∈ Icc 0 δ' := ⟨ht0δ.1, le_trans ht0δ.2 hδδ'⟩
    have htIforce : t ∈ Iforce := ⟨ht0δ'.1, lt_of_le_of_lt ht0δ'.2 hδ'a⟩
    have hJ : Jext t = force.positive.controls.J t := by
      change (if t ∈ Iforce then force.positive.controls.J t else 0) = _
      simp [htIforce]
    have hk := hkbarEqOn t ht0δ
    change (if t ∈ Icc 0 δ' then
      (ε + Jext t ^ 2) / (Real.sqrt (ε + geo.unstable t) * (ε + kbar t)) else 0) = _
    rw [ite_eq_left ht0δ', hJ, hk]
  have hIntegralEq (s : ℝ) (hs : s ∈ Ioo 0 δ) :
      (∫ t in s..δ, jcut t ∂volume) =
        ∫ t in s..δ,
          (ε + force.positive.controls.J t ^ 2) /
            (Real.sqrt (ε + geo.unstable t) *
              (ε + force.positive.controls.k t)) ∂volume := by
    apply intervalIntegral.integral_congr
    intro t ht
    exact hjcutEq s t hs ht
  have hprofileEq (s : ℝ) (y v : E) (hs : s ∈ Ioo 0 δ) :
      B (cuspChartPoint s y 0 v) = φ s 0 y v := by
    have hsIcc : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.le⟩
    have hk := hkbarEqOn s hsIcc
    change cuspTransverseBarrier W geo.unstable force.positive.controls.k
        force.positive.controls.J ε K δ C s y v =
      a s * (W y + ‖v‖ ^ 2 / 2) + b s
    dsimp [a, b]
    unfold cuspTransverseBarrier
    rw [hk, hPsub, hIntegralEq s hs, cuspTransverseEnergy]
    ring
  let ψB : ℝ × Phase d → ℝ := fun w => B (cuspPhaseCoordinates geo.chart w.2)
  let ψφ : ℝ × Phase d → ℝ := fun w =>
    let q := WithLp.ofLp (geo.chart w.2.q)
    let p := WithLp.ofLp (geo.chart.linearIsometryEquiv w.2.p)
    φ q.1 (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2
  have hprofileEqPhase (x : Phase d)
      (hx : (WithLp.ofLp (geo.chart x.q)).1 ∈ Ioo 0 δ) :
      ψB (0, x) = ψφ (0, x) := by
    let q := WithLp.ofLp (geo.chart x.q)
    let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)
    have h := hprofileEq q.1 q.2 p.2 hx
    change cuspTransverseBarrier W geo.unstable force.positive.controls.k
        force.positive.controls.J ε K δ C q.1 q.2 p.2 =
      a q.1 * (W q.2 + ‖p.2‖ ^ 2 / 2) + b q.1 at h
    change cuspTransverseBarrier W geo.unstable force.positive.controls.k
        force.positive.controls.J ε K δ C q.1 q.2 p.2 =
      φ q.1 (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2
    simpa [φ] using h
  have hqCoordCont : Continuous
      (fun x : Phase d => (WithLp.ofLp (geo.chart x.q)).1) := by
    have hqLip : LipschitzWith 1 (Phase.q : Phase d → Pos d) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
      rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
      exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)
    exact continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ E).comp
      (geo.chart.continuous.comp hqLip.continuous))
  have hgenEq (x : Phase d)
      (hx : (WithLp.ofLp (geo.chart x.q)).1 ∈ Ioo 0 δ) :
      GKEK.generator U γ ε ψB (0, x) = GKEK.generator U γ ε ψφ (0, x) := by
    have hmkq : Continuous (fun q : Pos d => Phase.mk q x.p) := by
      exact (WithLp.prod_continuous_toLp 2 (Pos d) (Pos d)).comp
        (continuous_id.prodMk continuous_const)
    have hqEvent : ∀ᶠ q in 𝓝 x.q,
        (WithLp.ofLp (geo.chart (Phase.mk q x.p).q)).1 ∈ Ioo 0 δ := by
      have hcont : ContinuousAt (fun q =>
          (WithLp.ofLp (geo.chart (Phase.mk q x.p).q)).1) x.q := by
        exact ContinuousAt.comp
          (f := fun q : Pos d => Phase.mk q x.p)
          (g := fun x : Phase d => (WithLp.ofLp (geo.chart x.q)).1)
          (x := x.q)
          (hqCoordCont.continuousAt (x := Phase.mk x.q x.p))
          (hmkq.continuousAt (x := x.q))
      have hval : (WithLp.ofLp (geo.chart (Phase.mk x.q x.p).q)).1 ∈ Ioo 0 δ := by
        simpa [Phase.mk, Phase.q] using hx
      exact hcont.eventually (isOpen_Ioo.mem_nhds hval)
    have hq : (fun q => ψB (0, Phase.mk q x.p)) =ᶠ[𝓝 x.q]
        (fun q => ψφ (0, Phase.mk q x.p)) := by
      filter_upwards [hqEvent] with q hq
      exact hprofileEqPhase (Phase.mk q x.p) (by simpa [Phase.mk, Phase.q] using hq)
    have hp : (fun p => ψB (0, Phase.mk x.q p)) =ᶠ[𝓝 x.p]
        (fun p => ψφ (0, Phase.mk x.q p)) := by
      filter_upwards [] with p
      exact hprofileEqPhase (Phase.mk x.q p) (by simpa [Phase.mk, Phase.q] using hx)
    exact cuspBarrierGenerator_congr_of_localEq U γ ε ψB ψφ x hq hp
  have hbarrier := cuspBarrierOperatorIdentity U hstand.lip geo.chart geo.height
    geo.unstable W R Ω hΩ hfloc hWloc hRloc hsplit γ ε hγ hε φ hphiLoc hφC2
  let A := ℝ × E
  let left : A → A → ℝ := fun z u =>
    GKEK.generator U γ ε ψφ (0, cuspChartPhase geo.chart z.1 z.2 u.1 u.2)
  have hbarrierGlobal : ∀ᵐ x ∂(volume : Measure (Phase d)),
      let q := WithLp.ofLp (geo.chart x.q)
      let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)
      ((q.1, q.2) ∈ Ω ∧ 0 < p.1) →
        GKEK.generator U γ ε ψφ (0, x) / p.1 =
          deriv (fun s => φ s (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2) q.1 +
          (γ * (ε / p.1 - p.1) - deriv (fun s => R s q.2) q.1) *
            deriv (fun e => φ q.1 e q.2 p.2)
              (p.1 ^ 2 / 2 - geo.unstable q.1) +
          γ * ε * p.1 * deriv (deriv (fun e => φ q.1 e q.2 p.2))
            (p.1 ^ 2 / 2 - geo.unstable q.1) +
          (1 / p.1) * cuspTransverseGenerator γ ε W R φ q.1
            (p.1 ^ 2 / 2 - geo.unstable q.1) q.2 p.2 := by
    simpa [ψφ, φ, cuspPlaneData, W] using ae_imp_of_ae_restrict hbarrier
  have hbarrierCoordFull : ∀ᵐ w : A × A ∂(volume : Measure (A × A)),
      ((w.1.1, w.1.2) ∈ Ω ∧ 0 < w.2.1) →
        left w.1 w.2 / w.2.1 =
          deriv (fun s => φ s (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) w.1.2 w.2.2)
              w.1.1 +
          (γ * (ε / w.2.1 - w.2.1) - deriv (fun s => R s w.1.2) w.1.1) *
            deriv (fun e => φ w.1.1 e w.1.2 w.2.2)
              (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) +
          γ * ε * w.2.1 * deriv (deriv (fun e => φ w.1.1 e w.1.2 w.2.2))
              (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) +
          (1 / w.2.1) * cuspTransverseGenerator γ ε W R φ w.1.1
            (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) w.1.2 w.2.2 := by
    have hmp := (cuspBarrierChartPhase_measurePreserving geo.chart).quasiMeasurePreserving
    have h := hmp.ae hbarrierGlobal
    filter_upwards [h] with w hw
    intro hwmem
    have hmem :
        (let q := WithLp.ofLp (geo.chart
          (cuspChartPhase geo.chart w.1.1 w.1.2 w.2.1 w.2.2).q)
         let p := WithLp.ofLp (geo.chart.linearIsometryEquiv
          (cuspChartPhase geo.chart w.1.1 w.1.2 w.2.1 w.2.2).p)
         (q.1, q.2) ∈ Ω ∧ 0 < p.1) := by
      simpa [cuspChartPhase, Phase.mk, Phase.q, Phase.p, WithLp.ofLp_toLp] using hwmem
    have hw' := hw hmem
    simpa [left, ψφ, cuspChartPhase, Phase.mk, Phase.q, Phase.p,
      WithLp.ofLp_toLp, φ] using hw'
  have hbarrierCoord : ∀ᵐ w : A × A ∂(volume : Measure (A × A)),
      ((w.1.1, w.1.2) ∈ Ω ∧ 0 < w.2.1) →
        left w.1 w.2 / w.2.1 =
          deriv (fun s => φ s (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) w.1.2 w.2.2)
              w.1.1 +
          (1 / w.2.1) * cuspTransverseGenerator γ ε W R φ w.1.1
            (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) w.1.2 w.2.2 := by
    filter_upwards [hbarrierCoordFull] with w hw
    intro hwmem
    have h := hw hwmem
    have he0 : deriv (fun e => φ w.1.1 e w.1.2 w.2.2)
        (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) = 0 := by simp [φ]
    have hee0 : deriv (deriv (fun e => φ w.1.1 e w.1.2 w.2.2))
        (w.2.1 ^ 2 / 2 - geo.unstable w.1.1) = 0 := by simp [φ]
    rw [he0, hee0] at h
    simpa only [zero_mul, mul_zero, add_zero] using h
  have hbarrierProd : ∀ᵐ z ∂(volume : Measure A),
      ∀ᵐ u ∂(volume : Measure A),
        ((z.1, z.2) ∈ Ω ∧ 0 < u.1) →
          left z u / u.1 =
            deriv (fun s => φ s (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2) z.1 +
            (1 / u.1) * cuspTransverseGenerator γ ε W R φ z.1
              (u.1 ^ 2 / 2 - geo.unstable z.1) z.2 u.2 := by
    rw [Measure.volume_eq_prod A A] at hbarrierCoord
    exact MeasureTheory.Measure.ae_ae_of_ae_prod hbarrierCoord
  change (∀ z ∈ closure tube, 0 ≤ B z) ∧
    (∀ z ∈ closure tube, Q (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
      K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) → 1 ≤ B z) ∧
    ∀ᵐ z ∂(volume.restrict tube), _ ≤ 0
  refine ⟨fun z hz => (hfaces z hz).1, fun z hz => (hfaces z hz).2, ?_⟩
  let Bsp : Set A := Ioo 0 force.positive.controls.a₁ ×ˢ geo.transverseDomain
  have hBspMeas : MeasurableSet Bsp :=
    measurableSet_Ioo.prod geo.transverseDomain_open.measurableSet
  have hDriftAE : ∀ᵐ z ∂(volume : Measure A),
      z ∈ Bsp → ∀ p₁, 0 < p₁ → ∀ v : E,
        GKEK.generator U γ ε
          (fun x : ℝ × Phase d => Q (WithLp.ofLp (geo.chart x.2.q)).2
            (WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)).2)
          (0, cuspChartPhase geo.chart z.1 z.2 p₁ v) =
            -inner ℝ v (gradient (fun y => R z.1 y) z.2) - γ * ‖v‖ ^ 2 +
              γ * ε * ((d : ℝ) - 1) ∧
        GKEK.generator U γ ε
          (fun x : ℝ × Phase d => Q (WithLp.ofLp (geo.chart x.2.q)).2
            (WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)).2)
          (0, cuspChartPhase geo.chart z.1 z.2 p₁ v) ≤
            Cγ * (force.positive.controls.J z.1 ^ 2 + ε) := by
    exact (ae_restrict_iff' hBspMeas).1 (hDrift ε hε)
  have hTubeSpeedLower (s p₁ : ℝ) (hs : s ∈ Ioo 0 δ)
      (hwidth : |p₁ ^ 2 / 2 - geo.unstable s - Ebar s| <
        θ * (ε + geo.unstable s)) :
      c₀ / 2 * (ε + geo.unstable s) ≤ p₁ ^ 2 := by
    have hω : 0 < ε + geo.unstable s := by
      have hf := geo.unstable_nonneg s
      linarith
    have hsIcc : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.le⟩
    have hlow := (hEbar s hsIcc).1
    have hwidthLow :
        -(θ * (ε + geo.unstable s)) <
          p₁ ^ 2 / 2 - geo.unstable s - Ebar s := (abs_lt.mp hwidth).1
    have hthetaω : θ * (ε + geo.unstable s) ≤
        (c₀ / 4) * (ε + geo.unstable s) :=
      mul_le_mul_of_nonneg_right hθc hω.le
    have hhalf : c₀ / 4 * (ε + geo.unstable s) ≤
        (Ebar s + geo.unstable s) - θ * (ε + geo.unstable s) := by
      linarith
    have hhalf' : c₀ / 4 * (ε + geo.unstable s) ≤ p₁ ^ 2 / 2 := by
      linarith
    linarith
  let goodBase : Set (A × A) := {w |
    w.1.1 ∈ Ioo 0 δ ∧ w.1.2 ∈ geo.transverseDomain ∧
      0 ≤ W w.1.2 ∧ 0 < w.2.1 ∧
      c₀ / 2 * (ε + geo.unstable w.1.1) ≤ w.2.1 ^ 2}
  have hscont : Continuous (fun w : A × A => w.1.1) :=
    continuous_fst.comp continuous_fst
  have hycont : Continuous (fun w : A × A => w.1.2) :=
    continuous_snd.comp continuous_fst
  have hpcont : Continuous (fun w : A × A => w.2.1) :=
    continuous_fst.comp continuous_snd
  have hWcont : Continuous (fun w : A × A => W w.1.2) := hWloc.continuous.comp hycont
  have hfcont : Continuous (fun w : A × A => geo.unstable w.1.1) :=
    hfloc.continuous.comp hscont
  have hspeedcont : Continuous (fun w : A × A =>
      c₀ / 2 * (ε + geo.unstable w.1.1) - w.2.1 ^ 2) := by
    exact continuous_const.mul (continuous_const.add hfcont) |>.sub (hpcont.pow 2)
  have hgoodMeas : MeasurableSet goodBase := by
    have hm1 : MeasurableSet ((fun w : A × A => w.1.1) ⁻¹' Ioo (0 : ℝ) δ) :=
      (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) δ)).preimage hscont.measurable
    have hm2 : MeasurableSet
        ((fun w : A × A => w.1.2) ⁻¹' geo.transverseDomain) :=
      geo.transverseDomain_open.measurableSet.preimage hycont.measurable
    have hm3 : MeasurableSet ((fun w : A × A => W w.1.2) ⁻¹' Ici (0 : ℝ)) :=
      (isClosed_Ici : IsClosed (Ici (0 : ℝ))).measurableSet.preimage hWcont.measurable
    have hm4 : MeasurableSet ((fun w : A × A => w.2.1) ⁻¹' Ioi (0 : ℝ)) :=
      (isOpen_Ioi : IsOpen (Ioi (0 : ℝ))).measurableSet.preimage hpcont.measurable
    have hm5 : MeasurableSet ((fun w : A × A =>
        c₀ / 2 * (ε + geo.unstable w.1.1) - w.2.1 ^ 2) ⁻¹' Iic (0 : ℝ)) :=
      (isClosed_Iic : IsClosed (Iic (0 : ℝ))).measurableSet.preimage hspeedcont.measurable
    have hEq : goodBase =
        ((fun w : A × A => w.1.1) ⁻¹' Ioo (0 : ℝ) δ) ∩
        ((fun w : A × A => w.1.2) ⁻¹' geo.transverseDomain) ∩
        ((fun w : A × A => W w.1.2) ⁻¹' Ici (0 : ℝ)) ∩
        ((fun w : A × A => w.2.1) ⁻¹' Ioi (0 : ℝ)) ∩
        ((fun w : A × A =>
          c₀ / 2 * (ε + geo.unstable w.1.1) - w.2.1 ^ 2) ⁻¹' Iic (0 : ℝ)) := by
      ext w
      simp only [goodBase, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff,
        Set.mem_Ioo, Set.mem_Ici, Set.mem_Ioi, Set.mem_Iic]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5⟩
        exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by linarith⟩
      · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
        exact ⟨h1, h2, h3, h4, by linarith⟩
    rw [hEq]
    exact (((hm1.inter hm2).inter hm3).inter hm4).inter hm5
  let chartToBase : Chart (d - 1) × Chart (d - 1) → A × A :=
    fun z => (WithLp.ofLp z.1, WithLp.ofLp z.2)
  have hchartToBaseCont : Continuous chartToBase := by
    dsimp [chartToBase]
    exact (WithLp.prod_continuous_ofLp 2 ℝ E).comp continuous_fst |>.prodMk
      ((WithLp.prod_continuous_ofLp 2 ℝ E).comp continuous_snd)
  let goodChart : Set (Chart (d - 1) × Chart (d - 1)) := chartToBase ⁻¹' goodBase
  have hgoodChartMeas : MeasurableSet goodChart := hgoodMeas.preimage hchartToBaseCont.measurable
  have hDmono : Monotone D := by
    intro s t hst
    dsimp [D]
    exact mul_le_mul_of_nonneg_left (by
      simpa [add_comm] using add_le_add_left (hkbarMono hst) ε) hKnonneg
  have haAnti : Antitone a := by
    intro s t hst
    dsimp [a]
    exact one_div_le_one_div_of_le (hDpos s) (hDmono hst)
  have hader : ∀ᵐ s : ℝ ∂volume, DifferentiableAt ℝ a s :=
    cuspBarrier_ae_differentiableAt_of_locallyLipschitz volume a haLoc
  have hbder : ∀ᵐ s : ℝ ∂volume, DifferentiableAt ℝ b s :=
    cuspBarrier_ae_differentiableAt_of_locallyLipschitz volume b hbLoc
  have hPder : ∀ᵐ s : ℝ ∂volume, s ∈ Ioo 0 δ → deriv P s = jcut s := by
    filter_upwards [(hJcutInt 0 δ').ae_hasDerivAt_integral] with s hs
    intro hsδ
    have hsU : s ∈ uIcc 0 δ' := by
      rw [uIcc_of_le hδ'pos.le]
      exact ⟨hsδ.1.le, le_trans hsδ.2.le hδδ'⟩
    have hzero : (0 : ℝ) ∈ uIcc 0 δ' := by
      rw [uIcc_of_le hδ'pos.le]
      exact ⟨le_rfl, hδ'pos.le⟩
    have hhas := hs hsU 0 hzero
    change HasDerivAt (fun t => ∫ x in (0 : ℝ)..t, jcut x ∂volume) (jcut s) s at hhas
    simpa [P] using hhas.deriv
  have hPdiff : ∀ᵐ s : ℝ ∂volume, DifferentiableAt ℝ P s :=
    cuspBarrier_ae_differentiableAt_of_locallyLipschitz volume P hPloc
  have hfstA : MeasureTheory.QuasiMeasurePreserving (Prod.fst : A → ℝ)
      (volume : Measure A) volume := by
    rw [Measure.volume_eq_prod ℝ E]
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hfstAA : MeasureTheory.QuasiMeasurePreserving (Prod.fst : A × A → A)
      (volume : Measure (A × A)) (volume : Measure A) := by
    rw [Measure.volume_eq_prod A A]
    exact MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hfstPair : MeasureTheory.QuasiMeasurePreserving
      (fun w : A × A => w.1.1) (volume : Measure (A × A)) volume := by
    exact hfstA.comp hfstAA
  have hDriftPair := hfstAA.ae hDriftAE
  have haderPair := hfstPair.ae hader
  have hbderPair := hfstPair.ae hbder
  have hPderPair := hfstPair.ae hPder
  have hPdiffPair := hfstPair.ae hPdiff
  have hcoordTarget : ∀ᵐ w : A × A ∂(volume : Measure (A × A)),
      w ∈ goodBase →
        GKEK.generator U γ ε ψB
          (0, cuspChartPhase geo.chart w.1.1 w.1.2 w.2.1 w.2.2) ≤ 0 := by
    filter_upwards [hbarrierCoord, hDriftPair, haderPair, hbderPair,
      hPderPair, hPdiffPair] with w hbar hDriftPoint ha hb hp hpD
    intro hgood
    rcases w with ⟨⟨s, y⟩, ⟨p₁, v⟩⟩
    change s ∈ Ioo 0 δ ∧ y ∈ geo.transverseDomain ∧
      0 ≤ W y ∧ 0 < p₁ ∧ c₀ / 2 * (ε + geo.unstable s) ≤ p₁ ^ 2 at hgood
    rcases hgood with ⟨hs, hyDomain, hWnonneg, hp₁, hspeedSq⟩
    have hsIcc : s ∈ Icc 0 δ := ⟨hs.1.le, hs.2.le⟩
    have hsA₁ : s < force.positive.controls.a₁ := lt_trans hs.2 hδa
    have hsΩ : (s, y) ∈ Ω := by
      change s ∈ Ioo (-geo.radius) geo.radius ∧ y ∈ geo.transverseDomain
      have hsLower : -geo.radius < s := by linarith [geo.radius_pos, hs.1]
      have hsUpper : s < geo.radius :=
        lt_trans hs.2 (lt_trans hδa force.positive.controls.a₁_lt)
      exact ⟨⟨hsLower, hsUpper⟩, hyDomain⟩
    have hΩp : (s, y) ∈ Ω ∧ 0 < p₁ := ⟨hsΩ, hp₁⟩
    have hDrift := hDriftPoint ⟨⟨hs.1, hsA₁⟩, hsΩ.2⟩ p₁ hp₁ v
    have hdNat : d = (d - 1) + 1 := by simpa using hd
    have hdPos : 1 ≤ d := by omega
    have hdCast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
      rw [Nat.cast_sub hdPos]
      simp
    have henergyEq :
        cuspTransverseGenerator γ ε W R
          (fun _ _ y' v' => W y' + ‖v'‖ ^ 2 / 2)
          s (p₁ ^ 2 / 2 - geo.unstable s) y v =
        GKEK.generator U γ ε
          (fun x : ℝ × Phase d => Q (WithLp.ofLp (geo.chart x.2.q)).2
            (WithLp.ofLp (geo.chart.linearIsometryEquiv x.2.p)).2)
          (0, cuspChartPhase geo.chart s y p₁ v) := by
      rw [cuspBarrierTransverseGenerator_energy]
      simpa [R, hdCast, cuspPlaneData, W, Q] using hDrift.1.symm
    have henergyBound :
        cuspTransverseGenerator γ ε W R
          (fun _ _ y' v' => W y' + ‖v'‖ ^ 2 / 2)
          s (p₁ ^ 2 / 2 - geo.unstable s) y v ≤
        Cγ * (force.positive.controls.J s ^ 2 + ε) := by
      rw [henergyEq]
      exact hDrift.2
    have hgenEq' := hgenEq (cuspChartPhase geo.chart s y p₁ v) (by
      simpa [cuspChartPhase, Phase.mk, Phase.q, WithLp.ofLp_toLp] using hs)
    have hbar := hbar hΩp
    have henergyNonneg : 0 ≤ W y + ‖v‖ ^ 2 / 2 := add_nonneg hWnonneg (by positivity)
    have haNonpos : deriv a s ≤ 0 := haAnti.deriv_nonpos
    have hPderEq := hp hs
    have hbHas : HasDerivAt b (-(C / K) * jcut s) s := by
      have hPHas : HasDerivAt P (jcut s) s := by
        have h := hpD.hasDerivAt
        rw [hPderEq] at h
        exact h
      simpa [b] using (hPHas.const_sub (P δ)).const_mul (C / K)
    have hφHas : HasDerivAt (fun t => φ t (p₁ ^ 2 / 2 - geo.unstable s) y v)
        (deriv a s * (W y + ‖v‖ ^ 2 / 2) - (C / K) * jcut s) s := by
      have h := (ha.hasDerivAt.mul_const (W y + ‖v‖ ^ 2 / 2)).add hbHas
      have hfun : ((fun t : ℝ => a t * (W y + ‖v‖ ^ 2 / 2)) + b) =
          fun t => a t * (W y + ‖v‖ ^ 2 / 2) + b t := by
        funext t
        rfl
      rw [hfun] at h
      simpa [φ, sub_eq_add_neg, Prod.fst, Prod.snd] using h
    have hφder := hφHas.deriv
    have hω : 0 < ε + geo.unstable s := by
      have hf := geo.unstable_nonneg s
      linarith
    have hκ : 0 < ε + force.positive.controls.k s := by
      have hk := force.positive.controls.k_pos s ⟨hs.1, hsA₁⟩
      linarith
    have hroot : 0 < Real.sqrt (ε + geo.unstable s) := Real.sqrt_pos.2 hω
    have hspeedSqDiv : c₀ / 2 ≤ p₁ ^ 2 / (ε + geo.unstable s) :=
      (le_div_iff₀ hω).2 hspeedSq
    have hspeed : Real.sqrt (c₀ / 2) ≤ p₁ / Real.sqrt (ε + geo.unstable s) := by
      rw [Real.sqrt_le_iff]
      constructor
      · exact div_nonneg hp₁.le (Real.sqrt_nonneg _)
      · rw [div_pow, Real.sq_sqrt hω.le]
        exact hspeedSqDiv
    have hcoeff : Cγ ≤ C * (p₁ / Real.sqrt (ε + geo.unstable s)) := by
      exact hCabsorb.trans (mul_le_mul_of_nonneg_left hspeed hC.le)
    have hcoeff' : Cγ * Real.sqrt (ε + geo.unstable s) ≤ C * p₁ := by
      calc
        Cγ * Real.sqrt (ε + geo.unstable s) ≤
            (C * (p₁ / Real.sqrt (ε + geo.unstable s))) *
              Real.sqrt (ε + geo.unstable s) :=
          mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)
        _ = C * p₁ := by field_simp [ne_of_gt hroot]
    have hN : 0 ≤ ε + force.positive.controls.J s ^ 2 := by positivity
    have hnum := mul_le_mul_of_nonneg_right hcoeff' hN
    have hjcut : jcut s =
        (ε + force.positive.controls.J s ^ 2) /
          (Real.sqrt (ε + geo.unstable s) *
            (ε + force.positive.controls.k s)) := by
      apply hjcutEq s s hs
      rw [uIcc_of_le hs.2.le]
      exact ⟨le_rfl, hs.2.le⟩
    have hAbsorb : a s * (Cγ * (ε + force.positive.controls.J s ^ 2)) ≤
        p₁ * (C / K) * jcut s := by
      rw [hjcut]
      have haEq : a s = 1 / (K * (ε + force.positive.controls.k s)) := by
        simp [a, hkbarEqOn s hsIcc]
      have hnum' : Cγ * (ε + force.positive.controls.J s ^ 2) *
          Real.sqrt (ε + geo.unstable s) ≤
            C * p₁ * (ε + force.positive.controls.J s ^ 2) := by
        calc
          _ = Cγ * Real.sqrt (ε + geo.unstable s) *
              (ε + force.positive.controls.J s ^ 2) := by ring
          _ ≤ _ := hnum
      calc
        a s * (Cγ * (ε + force.positive.controls.J s ^ 2)) =
            (Cγ * (ε + force.positive.controls.J s ^ 2) *
              Real.sqrt (ε + geo.unstable s)) /
              (K * (ε + force.positive.controls.k s) *
                Real.sqrt (ε + geo.unstable s)) := by
                  rw [haEq]
                  field_simp [ne_of_gt hKpos, ne_of_gt hκ,
                    ne_of_gt hroot]
        _ ≤ (C * p₁ * (ε + force.positive.controls.J s ^ 2)) /
              (K * (ε + force.positive.controls.k s) *
                Real.sqrt (ε + geo.unstable s)) :=
          div_le_div_of_nonneg_right hnum' (by positivity)
        _ = p₁ * (C / K) *
              ((ε + force.positive.controls.J s ^ 2) /
                (Real.sqrt (ε + geo.unstable s) *
                  (ε + force.positive.controls.k s))) := by
          field_simp [ne_of_gt hKpos,
            ne_of_gt hκ, ne_of_gt hroot]
    have htrans :
        cuspTransverseGenerator γ ε W R φ s (p₁ ^ 2 / 2 - geo.unstable s) y v ≤
          a s * (Cγ * (force.positive.controls.J s ^ 2 + ε)) := by
      let e := p₁ ^ 2 / 2 - geo.unstable s
      let ψ := fun (_ _ : ℝ) (y' v' : E) => a s * (W y' + ‖v'‖ ^ 2 / 2) + b s
      have hprofile : ∀ y' v', φ s e y' v' = ψ s e y' v' := fun _ _ => rfl
      have hscaled := (cuspTransverseGenerator_congr γ ε W R φ ψ s e y v hprofile).trans
        (cuspBarrierTransverseGenerator_scaledEnergy γ ε (a s) (b s) W R s e y v)
      rw [hscaled]
      exact mul_le_mul_of_nonneg_left henergyBound
        (div_nonneg (by norm_num) (le_of_lt (hDpos s)))
    have hlong : p₁ *
        (deriv (fun t => φ t (p₁ ^ 2 / 2 - geo.unstable s) y v) s) ≤
        -(p₁ * (C / K) * jcut s) := by
      rw [hφder]
      have hfirst : p₁ * (deriv a s * (W y + ‖v‖ ^ 2 / 2)) ≤ 0 := by
        exact mul_nonpos_of_nonneg_of_nonpos hp₁.le
          (mul_nonpos_of_nonpos_of_nonneg haNonpos henergyNonneg)
      calc
        p₁ * (deriv a s * (W y + ‖v‖ ^ 2 / 2) - (C / K) * jcut s) =
            p₁ * (deriv a s * (W y + ‖v‖ ^ 2 / 2)) -
              p₁ * (C / K) * jcut s := by ring
        _ ≤ 0 - p₁ * (C / K) * jcut s := by linarith
        _ = -(p₁ * (C / K) * jcut s) := by ring
    have hdecomp :
        GKEK.generator U γ ε ψφ
          (0, cuspChartPhase geo.chart s y p₁ v) =
        p₁ * deriv (fun t => φ t (p₁ ^ 2 / 2 - geo.unstable s) y v) s +
          cuspTransverseGenerator γ ε W R φ s
            (p₁ ^ 2 / 2 - geo.unstable s) y v := by
      have hform := hbar
      have hpne : p₁ ≠ 0 := ne_of_gt hp₁
      change GKEK.generator U γ ε ψφ
          (0, cuspChartPhase geo.chart s y p₁ v) / p₁ = _ at hform
      calc
        GKEK.generator U γ ε ψφ (0, cuspChartPhase geo.chart s y p₁ v) =
            p₁ * (GKEK.generator U γ ε ψφ
              (0, cuspChartPhase geo.chart s y p₁ v) / p₁) := by
                rw [mul_comm, div_mul_cancel₀ _ hpne]
        _ = p₁ * (deriv (fun t => φ t
              (p₁ ^ 2 / 2 - geo.unstable s) y v) s +
              (1 / p₁) * cuspTransverseGenerator γ ε W R φ s
                (p₁ ^ 2 / 2 - geo.unstable s) y v) := by rw [hform]
        _ = p₁ * deriv (fun t => φ t
              (p₁ ^ 2 / 2 - geo.unstable s) y v) s +
              cuspTransverseGenerator γ ε W R φ s
                (p₁ ^ 2 / 2 - geo.unstable s) y v := by
                rw [mul_add]
                congr 1
                field_simp [hpne]
    have hresult : GKEK.generator U γ ε ψB
        (0, cuspChartPhase geo.chart s y p₁ v) ≤ 0 := by
      rw [hgenEq']
      rw [hdecomp]
      have htrans' := htrans
      have hCγnonneg : 0 ≤ Cγ := le_of_lt hCγ
      have hsum : p₁ * deriv (fun t => φ t
          (p₁ ^ 2 / 2 - geo.unstable s) y v) s +
          cuspTransverseGenerator γ ε W R φ s
            (p₁ ^ 2 / 2 - geo.unstable s) y v ≤ 0 := by
        calc
          _ ≤ -(p₁ * (C / K) * jcut s) +
              a s * (Cγ * (force.positive.controls.J s ^ 2 + ε)) :=
            add_le_add hlong htrans'
          _ ≤ 0 := by linarith [hAbsorb]
      exact hsum
    exact hresult
  have hchartToBase : MeasurePreserving chartToBase
      (volume : Measure (Chart (d - 1) × Chart (d - 1)))
      (volume : Measure (A × A)) := by
    have h := (WithLp.volume_preserving_ofLp ℝ E).prod
      (WithLp.volume_preserving_ofLp ℝ E)
    rw [Measure.volume_eq_prod (Chart (d - 1)) (Chart (d - 1)),
      Measure.volume_eq_prod A A]
    exact h
  have hchartAE := hchartToBase.quasiMeasurePreserving.ae hcoordTarget
  have hchartAE' : ∀ᵐ z : Chart (d - 1) × Chart (d - 1) ∂volume,
      z ∈ goodChart →
        GKEK.generator U γ ε
          (fun w : ℝ × Phase d => B (cuspPhaseCoordinates geo.chart w.2))
          (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
            (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ 0 := by
    filter_upwards [hchartAE] with z hz
    intro hgood
    have hz' := hz hgood
    simpa [chartToBase, cuspChartPoint, cuspPhaseCoordinates, ψB,
      WithLp.ofLp_toLp, B, cuspTransverseBarrier] using hz'
  have hTubeSubset : tube ⊆ goodChart := by
    intro z hz
    let q := WithLp.ofLp z.1
    let p := WithLp.ofLp z.2
    have hztube : 0 < q.1 ∧ q.1 < δ ∧ 0 < p.1 ∧
        |p.1 ^ 2 / 2 - geo.unstable q.1 - Ebar q.1| <
          θ * (ε + geo.unstable q.1) ∧ q.2 ∈ Y ∧
        Q q.2 p.2 < K * (ε + force.positive.controls.k q.1) := by
      simpa [tube, cuspTube, q, p] using hz
    rcases hztube with ⟨hs0, hsδ, hp₁, hwidth, hy, hQ⟩
    have hs : q.1 ∈ Ioo 0 δ := ⟨hs0, hsδ⟩
    have hyDomain : q.2 ∈ geo.transverseDomain := by
      have hycompact : q.2 ∈ {y : E | geo.transverse y < geo.compactRadius} := by
        change geo.transverse q.2 < geo.compactRadius
        exact lt_of_lt_of_le hy geo.saddleRadius_le
      exact geo.compactSublevel_subset (subset_closure hycompact)
    change chartToBase z ∈ goodBase
    dsimp [chartToBase, goodBase, q, p]
    exact ⟨hs, hyDomain, hWnonnegOnY q.2 hy, hp₁,
      hTubeSpeedLower q.1 p.1 hs hwidth⟩
  have hgoodAE : ∀ᵐ z ∂(volume.restrict goodChart),
      GKEK.generator U γ ε
        (fun w : ℝ × Phase d => B (cuspPhaseCoordinates geo.chart w.2))
        (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ 0 :=
    (ae_restrict_iff' hgoodChartMeas).2 hchartAE'
  have hrestrictMono : volume.restrict tube ≤ volume.restrict goodChart :=
    Measure.restrict_mono_set volume hTubeSubset
  exact hgoodAE.filter_mono (ae_mono hrestrictMono)

end GKEK.Internal.Cusp

end
