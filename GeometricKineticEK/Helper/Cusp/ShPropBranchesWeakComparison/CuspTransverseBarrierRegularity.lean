/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Frozen.Defs.gradP

/-!
# Regularity of the transverse barrier

The weak comparison step in the proof of Proposition (sh:prop:branches). -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open InnerProductSpace
open scoped ContDiff ENNReal

namespace GKEK.Internal.Cusp

private theorem cuspTransverseBarrier_boundedIntervalIntegrable {j : ℝ → ℝ} {M : ℝ}
    (hj : Measurable j) (hbound : ∀ t, ‖j t‖ ≤ M) :
    ∀ a b, IntervalIntegrable j volume a b := by
  have hjIcc (a b : ℝ) : IntegrableOn j (Icc (min a b) (max a b)) volume := by
    apply IntegrableOn.of_bound measure_Icc_lt_top hj.aestronglyMeasurable M
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hbound t
  intro a b
  rw [intervalIntegrable_iff]
  exact (hjIcc a b).mono_set (by simpa [uIcc] using uIoc_subset_uIcc (a := a) (b := b))

private theorem cuspTransverseBarrier_primitiveLipschitz {j : ℝ → ℝ} {M : ℝ}
    (hj : Measurable j) (hM : 0 ≤ M) (hbound : ∀ t, ‖j t‖ ≤ M) :
    LipschitzWith ⟨M, hM⟩ (fun s => ∫ t in (0 : ℝ)..s, j t ∂volume) := by
  have hjInt := cuspTransverseBarrier_boundedIntervalIntegrable hj hbound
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
      have hL : (L : ℝ) = M := by dsimp [L]; exact NNReal.coe_mk M hM
      rw [Real.dist_eq, abs_sub_comm, ← hL]

private theorem cuspTransverseBarrier_gradient_comp_isometry
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] [FiniteDimensional ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (g : F → ℝ) (x : E)
    (hg : DifferentiableAt ℝ g (L x)) :
    gradient (fun y => g (L y)) x = L.symm (gradient g (L x)) := by
  have hL : HasFDerivAt (fun y => L y) L.toContinuousLinearMap x :=
    L.toContinuousLinearMap.hasFDerivAt
  have hfd : fderiv ℝ (fun y : E => g (L y)) x =
      (fderiv ℝ g (L x)).comp L.toContinuousLinearMap := by
    rw [show (fun y : E => g (L y)) = g ∘ L by rfl]
    rw [fderiv_comp x hg hL.differentiableAt, hL.fderiv]
  apply (InnerProductSpace.toDual ℝ E).injective
  apply ContinuousLinearMap.ext
  intro v
  rw [toDual_gradient, InnerProductSpace.toDual_apply_apply]
  rw [hfd, ContinuousLinearMap.comp_apply, ← inner_gradient_left]
  exact L.symm.inner_map_eq_flip (gradient g (L x)) v |>.symm

private theorem cuspTransverseBarrier_gradient_affine {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (c b : ℝ) (g : E → ℝ) (x : E)
    (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => c * g y + b) x = c • gradient g x := by
  have hfd : fderiv ℝ (fun y => c * g y + b) x =
      c • fderiv ℝ g x := by
    rw [fderiv_add_const]
    exact fderiv_const_mul hg c
  apply (InnerProductSpace.toDual ℝ E).injective
  rw [toDual_gradient, hfd, map_smul, toDual_gradient]

private theorem cuspTransverseBarrier_normSqDifferentiableAt {N : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) :
    DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2) v :=
  DifferentiableAt.norm_sq ℝ differentiableAt_id

private theorem cuspTransverseBarrier_gradient_halfNormSq {N : ℕ}
    (v : EuclideanSpace ℝ (Fin N)) :
    gradient (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) v = v := by
  apply (toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
  rw [toDual_gradient]
  have hfun : (fun w : EuclideanSpace ℝ (Fin N) => ‖w‖ ^ 2 / 2) =
      fun w => ‖w‖ ^ 2 * (2 : ℝ)⁻¹ := by funext w; ring
  rw [hfun, fderiv_mul_const
    (cuspTransverseBarrier_normSqDifferentiableAt v) (2 : ℝ)⁻¹]
  rw [fderiv_norm_sq_apply]
  change (2⁻¹ : ℝ) • ((2 : ℕ) • innerSL ℝ v) =
    toDual ℝ (EuclideanSpace ℝ (Fin N)) v
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num
  rfl

private theorem gradient_comp_withLpProductCoordinates {N : ℕ}
    (F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin N))
    (hF : DifferentiableAt ℝ F (s, y)) :
    gradient (fun c : GKEK.Chart N => F (WithLp.ofLp c))
        (WithLp.toLp 2 (s, y)) =
      WithLp.toLp 2
        (deriv (fun t => F (t, y)) s, gradient (fun w => F (s, w)) y) := by
  have hlineS : fderiv ℝ (fun t : ℝ => F (t, y)) s =
      (fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inl ℝ ℝ
        (EuclideanSpace ℝ (Fin N))) := by
    have h := HasFDerivAt.comp (f := fun t : ℝ => (t, y)) (x := s)
      hF.hasFDerivAt (hasFDerivAt_prodMk_left s y)
    exact h.fderiv
  have hlineY : fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => F (s, w)) y =
      (fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ
        (EuclideanSpace ℝ (Fin N))) := by
    have h := HasFDerivAt.comp (f := fun w : EuclideanSpace ℝ (Fin N) => (s, w)) (x := y)
      hF.hasFDerivAt (hasFDerivAt_prodMk_right s y)
    exact h.fderiv
  have haxisS : fderiv ℝ F (s, y) (1, (0 : EuclideanSpace ℝ (Fin N))) =
      deriv (fun t => F (t, y)) s := by
    calc
      fderiv ℝ F (s, y) (1, (0 : EuclideanSpace ℝ (Fin N))) =
          ((fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inl ℝ ℝ
            (EuclideanSpace ℝ (Fin N))) 1) := by simp
      _ = fderiv ℝ (fun t : ℝ => F (t, y)) s 1 := by rw [← hlineS]
      _ = deriv (fun t => F (t, y)) s := rfl
  have haxisY (b : EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ F (s, y) (0, b) = inner ℝ (gradient (fun w => F (s, w)) y) b := by
    calc
      fderiv ℝ F (s, y) (0, b) =
          ((fderiv ℝ F (s, y)).comp (ContinuousLinearMap.inr ℝ ℝ
            (EuclideanSpace ℝ (Fin N))) b) := by simp
      _ = fderiv ℝ (fun w : EuclideanSpace ℝ (Fin N) => F (s, w)) y b := by rw [← hlineY]
      _ = inner ℝ (gradient (fun w => F (s, w)) y) b := by rw [inner_gradient_left]
  have hderiv (a : ℝ) (b : EuclideanSpace ℝ (Fin N)) :
      fderiv ℝ F (s, y) (a, b) =
        deriv (fun t => F (t, y)) s * a +
          inner ℝ (gradient (fun w => F (s, w)) y) b := by
    have hsplit : (a, b) = a • (1, (0 : EuclideanSpace ℝ (Fin N))) + (0, b) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, haxisS, haxisY]
    ring
  let c := WithLp.toLp 2 (s, y)
  have hC : HasFDerivAt (WithLp.ofLp : GKEK.Chart N →
      ℝ × EuclideanSpace ℝ (Fin N))
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap c :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
      (EuclideanSpace ℝ (Fin N))).toContinuousLinearMap).hasFDerivAt
  have hcomp := hF.hasFDerivAt.comp c hC
  apply (InnerProductSpace.toDual ℝ (GKEK.Chart N)).injective
  apply ContinuousLinearMap.ext
  intro h
  rw [toDual_gradient, InnerProductSpace.toDual_apply_apply]
  change fderiv ℝ (fun c : GKEK.Chart N => F (WithLp.ofLp c)) c h =
    inner ℝ (WithLp.toLp 2
      (deriv (fun t => F (t, y)) s, gradient (fun w => F (s, w)) y)) h
  rw [show (fun c : GKEK.Chart N => F (WithLp.ofLp c)) = F ∘ WithLp.ofLp by rfl]
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (s, y) ((WithLp.ofLp h).1, (WithLp.ofLp h).2) = _
  rw [hderiv]
  simp [WithLp.prod_inner_apply]
  ring

private theorem cuspTransverseBarrier_gradient_chartSecond {N : ℕ}
    (s : ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    gradient (fun z : GKEK.Chart N => ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
        (WithLp.toLp 2 (s, v)) = WithLp.toLp 2 (0, v) := by
  let F : ℝ × EuclideanSpace ℝ (Fin N) → ℝ := fun z => ‖z.2‖ ^ 2 / 2
  have hF : DifferentiableAt ℝ F (s, v) := by
    have hp : DifferentiableAt ℝ
        (fun z : ℝ × EuclideanSpace ℝ (Fin N) => z.2) (s, v) := differentiableAt_snd
    have hs : DifferentiableAt ℝ
        (fun z : ℝ × EuclideanSpace ℝ (Fin N) => ‖z.2‖ ^ 2) (s, v) :=
      DifferentiableAt.fun_comp' (s, v) (cuspTransverseBarrier_normSqDifferentiableAt v) hp
    simpa [F, div_eq_mul_inv] using hs.mul_const (2 : ℝ)⁻¹
  have hcoord := gradient_comp_withLpProductCoordinates F s v hF
  have hderiv : deriv (fun t => F (t, v)) s = 0 := by
    dsimp [F]
    simp
  have hgrad : gradient (fun w => F (s, w)) v = v := by
    simpa [F] using cuspTransverseBarrier_gradient_halfNormSq v
  simpa [F, hderiv, hgrad] using hcoord

private theorem cuspTransverseBarrier_gradP_formula {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (GKEK.Chart (d - 1)))
    (W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ) (f k J : ℝ → ℝ)
    (ε K δ C : ℝ) (x : GKEK.Phase d) :
    GKEK.gradP
      (fun w : ℝ × GKEK.Phase d =>
        cuspTransverseBarrier W f k J ε K δ C
          (WithLp.ofLp (Ψ w.2.q)).1 (WithLp.ofLp (Ψ w.2.q)).2
          (WithLp.ofLp (Ψ.linearIsometryEquiv w.2.p)).2)
      (0, x) =
        (1 / (K * (ε + k (WithLp.ofLp (Ψ x.q)).1))) •
          Ψ.linearIsometryEquiv.symm
            (WithLp.toLp 2 (0, (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2)) := by
  let q := WithLp.ofLp (Ψ x.q)
  let a := 1 / (K * (ε + k q.1))
  let b := C / K * ∫ t in q.1..δ,
    (ε + J t ^ 2) / (Real.sqrt (ε + f t) * (ε + k t))
  let g : GKEK.Chart (d - 1) → ℝ := fun z =>
    a * (W q.2 + ‖(WithLp.ofLp z).2‖ ^ 2 / 2) + b
  have hproj : DifferentiableAt ℝ
      (fun z : GKEK.Chart (d - 1) => (WithLp.ofLp z).2)
      (Ψ.linearIsometryEquiv x.p) := by
    let E := EuclideanSpace ℝ (Fin (d - 1))
    let H : GKEK.Chart (d - 1) →L[ℝ] E :=
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (d - 1)))).comp
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
    have hH : (fun z : GKEK.Chart (d - 1) => (WithLp.ofLp z).2) = H := by
      funext z
      rfl
    rw [hH]
    exact H.differentiableAt
  let v := (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2
  have hnorm : DifferentiableAt ℝ
      (fun z : GKEK.Chart (d - 1) => ‖(WithLp.ofLp z).2‖ ^ 2)
      (Ψ.linearIsometryEquiv x.p) := by
    exact DifferentiableAt.fun_comp' _ (cuspTransverseBarrier_normSqDifferentiableAt v) hproj
  have hhalf : DifferentiableAt ℝ
      (fun z : GKEK.Chart (d - 1) => ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
      (Ψ.linearIsometryEquiv x.p) := by
    simpa [div_eq_mul_inv] using hnorm.mul_const (2 : ℝ)⁻¹
  have hbase : DifferentiableAt ℝ
      (fun z : GKEK.Chart (d - 1) =>
        W q.2 + ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
      (Ψ.linearIsometryEquiv x.p) := by
    simpa using hhalf.const_add (W q.2)
  have hg : DifferentiableAt ℝ g (Ψ.linearIsometryEquiv x.p) := by
    simpa [g] using (hbase.const_mul a).add_const b
  have hbaseGrad : gradient
      (fun z : GKEK.Chart (d - 1) =>
        W q.2 + ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
      (Ψ.linearIsometryEquiv x.p) = WithLp.toLp 2 (0, v) := by
    have htmp := cuspTransverseBarrier_gradient_affine 1 (W q.2)
      (fun z : GKEK.Chart (d - 1) => ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
      (Ψ.linearIsometryEquiv x.p) hhalf
    have hnorm : gradient
        (fun z : GKEK.Chart (d - 1) => ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
        (Ψ.linearIsometryEquiv x.p) = WithLp.toLp 2 (0, v) := by
      rw [← WithLp.toLp_ofLp (2 : ℝ≥0∞) (Ψ.linearIsometryEquiv x.p)]
      exact cuspTransverseBarrier_gradient_chartSecond
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1 v
    rw [hnorm] at htmp
    simp only [one_mul] at htmp
    have hfun : (fun z : GKEK.Chart (d - 1) =>
        ‖(WithLp.ofLp z).2‖ ^ 2 / 2 + W q.2) =
        fun z => W q.2 + ‖(WithLp.ofLp z).2‖ ^ 2 / 2 := by
      funext z
      ring
    rw [hfun] at htmp
    simpa using htmp
  have hgGrad : gradient g (Ψ.linearIsometryEquiv x.p) =
      a • WithLp.toLp 2 (0, v) := by
    calc
      gradient g (Ψ.linearIsometryEquiv x.p) = a • gradient
          (fun z : GKEK.Chart (d - 1) =>
            W q.2 + ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
          (Ψ.linearIsometryEquiv x.p) := by
        simpa [g] using cuspTransverseBarrier_gradient_affine a b
          (fun z : GKEK.Chart (d - 1) =>
            W q.2 + ‖(WithLp.ofLp z).2‖ ^ 2 / 2)
          (Ψ.linearIsometryEquiv x.p) hbase
      _ = a • WithLp.toLp 2 (0, v) := by rw [hbaseGrad]
  have hslice : (fun p : Pos d =>
      cuspTransverseBarrier W f k J ε K δ C q.1 q.2
        (WithLp.ofLp (Ψ.linearIsometryEquiv p)).2) =
      fun p => g (Ψ.linearIsometryEquiv p) := by
    funext p
    simp only [g, a, b, q, cuspTransverseBarrier, cuspTransverseEnergy]
    ring
  rw [GKEK.gradP]
  change gradient (fun p : Pos d =>
      cuspTransverseBarrier W f k J ε K δ C q.1 q.2
        (WithLp.ofLp (Ψ.linearIsometryEquiv p)).2) x.p = _
  rw [hslice, cuspTransverseBarrier_gradient_comp_isometry
    Ψ.linearIsometryEquiv g x.p hg, hgGrad]
  simp [a, q, v, map_smul]

private def cuspTransverseBarrierCoordinates {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (GKEK.Chart (d - 1))) (x : GKEK.Phase d) :
    (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
      (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
  (WithLp.ofLp (Ψ x.q), WithLp.ofLp (Ψ.linearIsometryEquiv x.p))

private theorem cuspTransverseBarrierCoordinates_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (GKEK.Chart (d - 1))) :
    LocallyLipschitz (cuspTransverseBarrierCoordinates Ψ) := by
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hq : LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → Pos d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)
  have hp : LipschitzWith 1 (GKEK.Phase.p : GKEK.Phase d → Pos d) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := Pos d) (β := Pos d) (x - y)
  have hfirst : LipschitzWith 1
      (fun z : GKEK.Chart (d - 1) => (WithLp.ofLp z).1) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞)) (α := ℝ) (β := E) (x - y)
  have hsecond : LipschitzWith 1
      (fun z : GKEK.Chart (d - 1) => (WithLp.ofLp z).2) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change ‖(WithLp.ofLp x).2 - (WithLp.ofLp y).2‖ ≤ 1 * ‖x - y‖
    rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
    exact WithLp.norm_snd_le (p := (2 : ℝ≥0∞)) (α := ℝ) (β := E) (x - y)
  have hqChart : LocallyLipschitz (fun x : GKEK.Phase d => Ψ x.q) :=
    Ψ.lipschitzWith.comp hq |>.locallyLipschitz
  have hpChart : LocallyLipschitz
      (fun x : GKEK.Phase d => Ψ.linearIsometryEquiv x.p) :=
    Ψ.linearIsometryEquiv.lipschitzWith.comp hp |>.locallyLipschitz
  have hs : LocallyLipschitz (fun x : GKEK.Phase d =>
      (WithLp.ofLp (Ψ x.q)).1) :=
    hfirst.locallyLipschitz.comp hqChart
  have hy : LocallyLipschitz (fun x : GKEK.Phase d =>
      (WithLp.ofLp (Ψ x.q)).2) :=
    hsecond.locallyLipschitz.comp hqChart
  have hv : LocallyLipschitz (fun x : GKEK.Phase d =>
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2) :=
    hsecond.locallyLipschitz.comp hpChart
  have hp1 : LocallyLipschitz (fun x : GKEK.Phase d =>
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).1) :=
    hfirst.locallyLipschitz.comp hpChart
  exact (hs.prodMk hy).prodMk (hp1.prodMk hv)

private theorem cuspTransverseBarrier_coordinateModel_locallyLipschitz
    {N : ℕ} {a b : ℝ → ℝ} {W : EuclideanSpace ℝ (Fin N) → ℝ}
    (ha : LocallyLipschitz a) (hb : LocallyLipschitz b)
    (hW : LocallyLipschitz W) :
    LocallyLipschitz (fun z : (ℝ × EuclideanSpace ℝ (Fin N)) ×
        (ℝ × EuclideanSpace ℝ (Fin N)) =>
      a z.1.1 * (W z.1.2 + ‖z.2.2‖ ^ 2 / 2) + b z.1.1) := by
  let Z := (ℝ × EuclideanSpace ℝ (Fin N)) ×
    (ℝ × EuclideanSpace ℝ (Fin N))
  have hsLip : LipschitzWith 1 (fun z : Z => z.1.1) := by
    change LipschitzWith 1 (Prod.fst ∘ Prod.fst)
    simpa using LipschitzWith.prod_fst.comp LipschitzWith.prod_fst
  have hyLip : LipschitzWith 1 (fun z : Z => z.1.2) := by
    change LipschitzWith 1 (Prod.snd ∘ Prod.fst)
    simpa using LipschitzWith.prod_snd.comp LipschitzWith.prod_fst
  have hvLip : LipschitzWith 1 (fun z : Z => z.2.2) := by
    change LipschitzWith 1 (Prod.snd ∘ Prod.snd)
    simpa using LipschitzWith.prod_snd.comp LipschitzWith.prod_snd
  have hacomp : LocallyLipschitz (fun z : Z => a z.1.1) :=
    ha.comp hsLip.locallyLipschitz
  have hbcomp : LocallyLipschitz (fun z : Z => b z.1.1) :=
    hb.comp hsLip.locallyLipschitz
  have hWcomp : LocallyLipschitz (fun z : Z => W z.1.2) :=
    hW.comp hyLip.locallyLipschitz
  have hnormSq : ContDiff ℝ 1 (fun z : Z => ‖z.2.2‖ ^ 2 / 2) := by
    have hp : ContDiff ℝ 1 (fun z : Z => z.2.2) := by fun_prop
    exact ((contDiff_norm_sq ℝ).comp hp).div_const 2
  have hQ : LocallyLipschitz (fun z : Z => W z.1.2 + ‖z.2.2‖ ^ 2 / 2) :=
    hWcomp.add hnormSq.locallyLipschitz
  have hpair : LocallyLipschitz (fun z : Z =>
      (a z.1.1, W z.1.2 + ‖z.2.2‖ ^ 2 / 2)) := hacomp.prodMk hQ
  have hmul : LocallyLipschitz (fun p : ℝ × ℝ => p.1 * p.2) := by
    have hm : ContDiff ℝ 1 (fun p : ℝ × ℝ => p.1 * p.2) := by fun_prop
    exact hm.locallyLipschitz
  change LocallyLipschitz (fun z : Z =>
    (fun p : ℝ × ℝ => p.1 * p.2) (a z.1.1,
      W z.1.2 + ‖z.2.2‖ ^ 2 / 2) + b z.1.1)
  exact hmul.comp hpair |>.add hbcomp

private theorem cuspTransverseBarrier_gradientModel_locallyLipschitz {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (GKEK.Chart (d - 1)))
    {a : ℝ → ℝ} (ha : LocallyLipschitz a) :
    LocallyLipschitz (fun x : GKEK.Phase d =>
      a (cuspTransverseBarrierCoordinates Ψ x).1.1 •
        Ψ.linearIsometryEquiv.symm
          (WithLp.toLp 2 (0, (cuspTransverseBarrierCoordinates Ψ x).2.2))) := by
  have hcoords := cuspTransverseBarrierCoordinates_locallyLipschitz Ψ
  have hs : LocallyLipschitz (fun x : GKEK.Phase d =>
      (cuspTransverseBarrierCoordinates Ψ x).1.1) := by
    have hproj : LipschitzWith 1
        (fun z : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => z.1.1) := by
      change LipschitzWith 1 (Prod.fst ∘ Prod.fst)
      simpa using LipschitzWith.prod_fst.comp LipschitzWith.prod_fst
    exact hproj.locallyLipschitz.comp hcoords
  have hv : LocallyLipschitz (fun x : GKEK.Phase d =>
      (cuspTransverseBarrierCoordinates Ψ x).2.2) := by
    have hproj : LipschitzWith 1
        (fun z : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => z.2.2) := by
      change LipschitzWith 1 (Prod.snd ∘ Prod.snd)
      simpa using LipschitzWith.prod_snd.comp LipschitzWith.prod_snd
    exact hproj.locallyLipschitz.comp hcoords
  have hcoeff : LocallyLipschitz (fun x : GKEK.Phase d =>
      a (cuspTransverseBarrierCoordinates Ψ x).1.1) := ha.comp hs
  let E := EuclideanSpace ℝ (Fin (d - 1))
  have hvec : LocallyLipschitz (fun x : GKEK.Phase d =>
      Ψ.linearIsometryEquiv.symm
        (WithLp.toLp 2 (0, (cuspTransverseBarrierCoordinates Ψ x).2.2))) := by
    let EtoChart : E →L[ℝ] GKEK.Chart (d - 1) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.inr ℝ ℝ E)
    let T : E →L[ℝ] Pos d := Ψ.linearIsometryEquiv.symm.toContinuousLinearMap.comp EtoChart
    have hlin : LipschitzWith ‖T‖₊ (fun v : E => T v) := T.lipschitzWith
    have heq : (fun v : E => T v) =
        fun v => Ψ.linearIsometryEquiv.symm (WithLp.toLp 2 (0, v)) := by
      funext v
      change Ψ.linearIsometryEquiv.symm
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (0, v)) = _
      congr 1
    have hcomp := hlin.locallyLipschitz.comp hv
    convert hcomp using 1
    funext x
    exact congrFun heq (cuspTransverseBarrierCoordinates Ψ x).2.2
  have hsmul : LocallyLipschitz (fun z : ℝ × Pos d => z.1 • z.2) := by
    have hmap : ContDiff ℝ 1 (fun z : ℝ × Pos d => z.1 • z.2) := by fun_prop
    exact hmap.locallyLipschitz
  simpa only [Function.comp_def] using hsmul.comp (hcoeff.prodMk hvec)

private theorem cuspTransverseBarrier_regularModelsAt {d : ℕ}
    (Ψ : AffineIsometryEquiv ℝ (Pos d) (GKEK.Chart (d - 1)))
    {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl)
    (hf : ConvexOn ℝ Set.univ f) (hf₀ : ∀ s, 0 ≤ f s)
    {W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hW : LocallyLipschitz W)
    {ε K C δ R : ℝ} (hε : 0 < ε) (hK : 0 < K) (hδ : 0 < δ)
    (hδR : δ < R) (hRa : R ≤ control.a₁)
    (x₀ : GKEK.Phase d)
    (hx₀ : (cuspTransverseBarrierCoordinates Ψ x₀).1.1 ∈ Ioo 0 R) :
    ∃ M : GKEK.Phase d → ℝ, ∃ G : GKEK.Phase d → Pos d,
      LocallyLipschitz M ∧ LocallyLipschitz G ∧
        ∀ᶠ x in 𝓝 x₀,
          cuspTransverseBarrier W f control.k control.J ε K δ C
            (cuspTransverseBarrierCoordinates Ψ x).1.1
            (cuspTransverseBarrierCoordinates Ψ x).1.2
            (cuspTransverseBarrierCoordinates Ψ x).2.2 = M x ∧
          GKEK.gradP
            (fun w : ℝ × GKEK.Phase d =>
              cuspTransverseBarrier W f control.k control.J ε K δ C
                (WithLp.ofLp (Ψ w.2.q)).1 (WithLp.ofLp (Ψ w.2.q)).2
                (WithLp.ofLp (Ψ.linearIsometryEquiv w.2.p)).2)
            (0, x) = G x := by
  let s₀ := (cuspTransverseBarrierCoordinates Ψ x₀).1.1
  have hs₀a : s₀ < control.a₁ := lt_of_lt_of_le hx₀.2 hRa
  have hδa : δ < control.a₁ := lt_of_lt_of_le hδR hRa
  have hmax : max s₀ δ < control.a₁ := max_lt hs₀a hδa
  obtain ⟨b, hmaxb, hba⟩ := exists_between hmax
  have hbpos : 0 < b := lt_of_lt_of_le hδ (le_trans (le_max_right _ _) hmaxb.le)
  have hIccSub : Icc (0 : ℝ) b ⊆ Ico 0 control.a₁ := by
    intro t ht
    exact ⟨ht.1, lt_of_le_of_lt ht.2 hba⟩
  have hkLoc : LocallyLipschitzOn (Icc 0 b) control.k :=
    control.k_locally_lipschitz.mono hIccSub
  obtain ⟨Lk, hkLip⟩ :=
    LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc hkLoc
  obtain ⟨kExt, hkExtLip, hkExtEq⟩ := hkLip.extend_real
  let clamp : ℝ → ℝ := fun t => max 0 (min t b)
  have hminLip : LipschitzWith 1 (fun t : ℝ => min t b) := by
    have hp : LipschitzWith 1 (fun t : ℝ => (t, b)) := by
      simpa using LipschitzWith.id.prodMk (LipschitzWith.const b)
    simpa [Function.comp_def] using lipschitzWith_min.comp hp
  have hclampLip : LipschitzWith 1 clamp := by
    have hp : LipschitzWith 1 (fun t : ℝ => ((0 : ℝ), min t b)) := by
      simpa using (LipschitzWith.const (0 : ℝ)).prodMk hminLip
    simpa [clamp, Function.comp_def] using lipschitzWith_max.comp hp
  have hclampRange (t : ℝ) : clamp t ∈ Icc 0 b := by
    dsimp [clamp]
    exact ⟨le_max_left _ _, max_le_iff.mpr ⟨le_of_lt hbpos, min_le_right _ _⟩⟩
  have hclampEq (t : ℝ) (ht : t ∈ Icc 0 b) : clamp t = t := by
    simp [clamp, min_eq_left ht.2, max_eq_right ht.1]
  let kbar : ℝ → ℝ := fun t => kExt (clamp t)
  have hkbarLip : LipschitzWith Lk kbar := by
    simpa [kbar, Function.comp_def] using hkExtLip.comp hclampLip
  have hkbarEq (t : ℝ) (ht : t ∈ Icc 0 b) : kbar t = control.k t := by
    calc
      kbar t = kExt t := by change kExt (clamp t) = kExt t; rw [hclampEq t ht]
      _ = control.k t := (hkExtEq ht).symm
  have hkbarNonneg (t : ℝ) : 0 ≤ kbar t := by
    change 0 ≤ kExt (clamp t)
    rw [(hkExtEq (hclampRange t)).symm]
    have hzero : (0 : ℝ) ∈ Ico 0 control.a₁ := ⟨le_rfl, control.a₁_pos⟩
    have htco : clamp t ∈ Ico 0 control.a₁ := hIccSub (hclampRange t)
    have hmon := control.k_monotone hzero htco (hclampRange t).1
    simpa [control.k_zero] using hmon
  let jext : ℝ → ℝ := fun t => if t ∈ Ico 0 control.a₁ then control.J t else 0
  have hjextMeas : Measurable jext := by
    simpa [jext] using control.J_measurable.dite measurable_const measurableSet_Ico
  obtain ⟨MJ, hMJ⟩ := control.J_locally_bounded (Icc 0 b) isCompact_Icc hIccSub
  have hMJnonneg : 0 ≤ MJ := by
    have hJ0 := control.J_nonneg 0 (show (0 : ℝ) ∈ Ico 0 control.a₁ by
      exact ⟨le_rfl, control.a₁_pos⟩)
    have hM0 := hMJ 0 (by simp [hbpos.le])
    linarith
  have hJextEq (t : ℝ) (ht : t ∈ Icc 0 b) : jext t = control.J t := by
    have htco := hIccSub ht
    dsimp [jext]
    rw [ite_eq_left htco]
  have hJextBound (t : ℝ) (ht : t ∈ Icc 0 b) : ‖jext t‖ ≤ MJ := by
    rw [hJextEq t ht, Real.norm_eq_abs, abs_of_nonneg (control.J_nonneg t (hIccSub ht))]
    exact hMJ t ht
  have hfCont : Continuous f := by simpa using hf.continuousOn isOpen_univ
  have hjraw : Measurable (fun t : ℝ =>
      (ε + jext t ^ 2) / (Real.sqrt (ε + f t) * (ε + kbar t))) := by
    have hkcont : Continuous kbar := hkbarLip.continuous
    fun_prop
  let jcut : ℝ → ℝ := fun t =>
    if t ∈ Icc 0 b then
      (ε + jext t ^ 2) / (Real.sqrt (ε + f t) * (ε + kbar t)) else 0
  have hjcutMeas : Measurable jcut := by
    dsimp [jcut]
    exact hjraw.ite measurableSet_Icc measurable_const
  let Mj : ℝ := (ε + MJ ^ 2) / (Real.sqrt ε * ε)
  have hMjpos : 0 < Mj := by dsimp [Mj]; positivity
  have hjcutBound (t : ℝ) : ‖jcut t‖ ≤ Mj := by
    by_cases ht : t ∈ Icc 0 b
    · have hJbound := hJextBound t ht
      have hJabs : |jext t| ≤ MJ := by simpa [Real.norm_eq_abs] using hJbound
      have hnum : 0 ≤ ε + jext t ^ 2 := by positivity
      have hnumle : ε + jext t ^ 2 ≤ ε + MJ ^ 2 := by
        have habs : |jext t| ≤ |MJ| := by simpa [abs_of_nonneg hMJnonneg] using hJabs
        have hsq : jext t ^ 2 ≤ MJ ^ 2 := (sq_le_sq).2 habs
        linarith
      have hrootε : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
      have hrootle : Real.sqrt ε ≤ Real.sqrt (ε + f t) :=
        Real.sqrt_le_sqrt (by linarith [hf₀ t])
      have hkpos : 0 ≤ kbar t := hkbarNonneg t
      have hdenle : Real.sqrt ε * ε ≤
          Real.sqrt (ε + f t) * (ε + kbar t) :=
        mul_le_mul hrootle (by linarith) (by positivity) (by positivity)
      have hdenpos : 0 < Real.sqrt ε * ε := mul_pos hrootε hε
      have hdenactual : 0 < Real.sqrt (ε + f t) * (ε + kbar t) := by
        exact mul_pos (Real.sqrt_pos.2 (by linarith [hf₀ t])) (by linarith [hkbarNonneg t])
      have hratio := div_le_div₀ (by positivity) hnumle hdenpos hdenle
      have hcut : jcut t =
          (ε + jext t ^ 2) / (Real.sqrt (ε + f t) * (ε + kbar t)) := by
        dsimp [jcut]
        rw [ite_eq_left ht]
      rw [hcut, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnum hdenactual.le)]
      exact hratio
    · have hcut : jcut t = 0 := by
        dsimp [jcut]
        rw [ite_eq_right ht]
      rw [hcut]
      norm_num
      exact le_of_lt hMjpos
  have hjcutInt (a b : ℝ) : IntervalIntegrable jcut volume a b :=
    cuspTransverseBarrier_boundedIntervalIntegrable hjcutMeas hjcutBound a b
  let MjNN : NNReal := ⟨Mj, le_of_lt hMjpos⟩
  have hPll : LipschitzWith MjNN
      (fun s => ∫ t in (0 : ℝ)..s, jcut t ∂volume) :=
    cuspTransverseBarrier_primitiveLipschitz hjcutMeas (le_of_lt hMjpos) hjcutBound
  let P : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..s, jcut t ∂volume
  have hPdiff (s : ℝ) : P δ - P s = ∫ t in s..δ, jcut t ∂volume := by
    dsimp [P]
    exact intervalIntegral.integral_interval_sub_left (hjcutInt 0 δ) (hjcutInt 0 s)
  have hrawEq (s : ℝ) (hs : s ∈ Icc 0 b) :
      (∫ t in s..δ, (ε + control.J t ^ 2) /
        (Real.sqrt (ε + f t) * (ε + control.k t)) ∂volume) = P δ - P s := by
    calc
      (∫ t in s..δ, (ε + control.J t ^ 2) /
        (Real.sqrt (ε + f t) * (ε + control.k t)) ∂volume) =
          ∫ t in s..δ, jcut t ∂volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        have htK : t ∈ Icc 0 b := by
          exact ⟨le_trans (le_min hs.1 (show (0 : ℝ) ≤ δ by linarith [hδ])) ht.1,
            le_trans ht.2 (max_le hs.2 (le_trans (le_max_right _ _) hmaxb.le))⟩
        have htco := hIccSub htK
        have hcut : jcut t =
            (ε + jext t ^ 2) / (Real.sqrt (ε + f t) * (ε + kbar t)) := by
          dsimp [jcut]
          rw [ite_eq_left htK]
        rw [hcut, hJextEq t htK, hkbarEq t htK]
      _ = P δ - P s := (hPdiff s).symm
  let a : ℝ → ℝ := fun s => 1 / (K * (ε + kbar s))
  have hdenLow (s : ℝ) : K * ε ≤ K * (ε + kbar s) := by
    nlinarith [hK, hkbarNonneg s]
  have hdenPos (s : ℝ) : 0 < K * (ε + kbar s) := by
    exact mul_pos hK (by linarith [hkbarNonneg s])
  let La : ℝ := K * (Lk : ℝ) / (K * ε) ^ 2
  have hLa : 0 ≤ La := by dsimp [La]; positivity
  let LaNN : NNReal := ⟨La, hLa⟩
  have hDdist (s t : ℝ) :
      |K * (ε + kbar s) - K * (ε + kbar t)| ≤
        K * (Lk : ℝ) * |s - t| := by
    have hLip := hkbarLip.dist_le_mul s t
    have hLipsch : |kbar s - kbar t| ≤ (Lk : ℝ) * |s - t| := by
      simpa [Real.dist_eq] using hLip
    have heq : K * (ε + kbar s) - K * (ε + kbar t) = K * (kbar s - kbar t) := by ring
    rw [heq, abs_mul, abs_of_nonneg hK.le]
    calc
      K * |kbar s - kbar t| ≤ K * ((Lk : ℝ) * |s - t|) :=
        mul_le_mul_of_nonneg_left hLipsch hK.le
      _ = K * (Lk : ℝ) * |s - t| := by ring
  have haLip : LipschitzWith LaNN a := by
    apply LipschitzWith.of_dist_le_mul (K := LaNN)
    intro s t
    have hs := hdenPos s
    have ht := hdenPos t
    have hdiff : a s - a t =
        (K * (ε + kbar t) - K * (ε + kbar s)) /
          (K * (ε + kbar s) * (K * (ε + kbar t))) := by
      dsimp [a]
      simpa only [one_div] using inv_sub_inv (ne_of_gt hs) (ne_of_gt ht)
    have hden : (K * ε) ^ 2 ≤
        K * (ε + kbar s) * (K * (ε + kbar t)) := by
      calc
        (K * ε) ^ 2 = (K * ε) * (K * ε) := by ring
        _ ≤ K * (ε + kbar s) * (K * (ε + kbar t)) :=
          mul_le_mul (hdenLow s) (hdenLow t) (by positivity) (by positivity)
    have hratio := div_le_div₀ (by positivity) (hDdist t s)
      (by positivity) hden
    rw [Real.dist_eq]
    change |a s - a t| ≤ (LaNN : ℝ) * |s - t|
    rw [hdiff, abs_div, abs_of_pos (mul_pos hs ht)]
    calc
      |K * (ε + kbar t) - K * (ε + kbar s)| /
          (K * (ε + kbar s) * (K * (ε + kbar t))) ≤
        K * (Lk : ℝ) * |t - s| / (K * ε) ^ 2 := hratio
      _ = (LaNN : ℝ) * |s - t| := by
        have hcast : (LaNN : ℝ) = La := NNReal.coe_mk La hLa
        rw [hcast]
        dsimp [La]
        rw [abs_sub_comm]
        ring
  let bfun : ℝ → ℝ := fun s => C / K * (P δ - P s)
  let Lb : ℝ := |C / K| * Mj
  have hLb : 0 ≤ Lb := by dsimp [Lb]; positivity
  let LbNN : NNReal := ⟨Lb, hLb⟩
  have hbfunLip : LipschitzWith LbNN bfun := by
    apply LipschitzWith.of_dist_le_mul (K := LbNN)
    intro s t
    have hPdist : |P s - P t| ≤ Mj * |s - t| := by
      have h := hPll.dist_le_mul s t
      have hcast : (MjNN : ℝ) = Mj := NNReal.coe_mk Mj (le_of_lt hMjpos)
      rw [Real.dist_eq, Real.dist_eq] at h
      change |P s - P t| ≤ (MjNN : ℝ) * |s - t| at h
      rw [hcast] at h
      exact h
    have hdiff : bfun s - bfun t = (C / K) * (P t - P s) := by
      dsimp [bfun]
      ring
    rw [Real.dist_eq]
    change |bfun s - bfun t| ≤ (LbNN : ℝ) * |s - t|
    rw [hdiff, abs_mul]
    calc
      |C / K| * |P t - P s| ≤ |C / K| * (Mj * |s - t|) :=
        mul_le_mul_of_nonneg_left (by simpa [abs_sub_comm] using hPdist) (abs_nonneg _)
      _ = (LbNN : ℝ) * |s - t| := by
        have hcast : (LbNN : ℝ) = Lb := by exact NNReal.coe_mk Lb hLb
        rw [hcast]
        dsimp [Lb]
        ring
  let model : GKEK.Phase d → ℝ := fun x =>
    a (cuspTransverseBarrierCoordinates Ψ x).1.1 *
      (W (cuspTransverseBarrierCoordinates Ψ x).1.2 +
        ‖(cuspTransverseBarrierCoordinates Ψ x).2.2‖ ^ 2 / 2) +
      bfun (cuspTransverseBarrierCoordinates Ψ x).1.1
  let gradModel : GKEK.Phase d → Pos d := fun x =>
    a (cuspTransverseBarrierCoordinates Ψ x).1.1 •
      Ψ.linearIsometryEquiv.symm
        (WithLp.toLp 2 (0, (cuspTransverseBarrierCoordinates Ψ x).2.2))
  have hmodel : LocallyLipschitz model := by
    have hcoord := cuspTransverseBarrier_coordinateModel_locallyLipschitz
      haLip.locallyLipschitz hbfunLip.locallyLipschitz hW
    exact (hcoord.comp (cuspTransverseBarrierCoordinates_locallyLipschitz Ψ))
  have hgradModel : LocallyLipschitz gradModel := by
    simpa [gradModel] using cuspTransverseBarrier_gradientModel_locallyLipschitz Ψ
      haLip.locallyLipschitz
  have hsCont : Continuous (fun x : GKEK.Phase d =>
      (cuspTransverseBarrierCoordinates Ψ x).1.1) := by
    have hcoords := cuspTransverseBarrierCoordinates_locallyLipschitz Ψ
    have hproj : LipschitzWith 1
        (fun z : (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ×
          (ℝ × EuclideanSpace ℝ (Fin (d - 1))) => z.1.1) := by
      change LipschitzWith 1 (Prod.fst ∘ Prod.fst)
      simpa using LipschitzWith.prod_fst.comp LipschitzWith.prod_fst
    exact (hproj.locallyLipschitz.comp hcoords).continuous
  have hs₀b : s₀ < b := lt_of_le_of_lt (le_max_left s₀ δ) hmaxb
  have hsEvent : ∀ᶠ x in 𝓝 x₀,
      (cuspTransverseBarrierCoordinates Ψ x).1.1 ∈ Ioo 0 b :=
    hsCont.continuousAt.eventually (isOpen_Ioo.mem_nhds ⟨hx₀.1, hs₀b⟩)
  have hBarrierEq (x : GKEK.Phase d)
      (hx : (cuspTransverseBarrierCoordinates Ψ x).1.1 ∈ Ioo 0 b) :
      cuspTransverseBarrier W f control.k control.J ε K δ C
          (cuspTransverseBarrierCoordinates Ψ x).1.1
          (cuspTransverseBarrierCoordinates Ψ x).1.2
          (cuspTransverseBarrierCoordinates Ψ x).2.2 = model x := by
    let z := cuspTransverseBarrierCoordinates Ψ x
    have hs : z.1.1 ∈ Icc 0 b := ⟨hx.1.le, hx.2.le⟩
    have hk := hkbarEq z.1.1 hs
    have hr := hrawEq z.1.1 hs
    change cuspTransverseBarrier W f control.k control.J ε K δ C z.1.1 z.1.2 z.2.2 =
      a z.1.1 * (W z.1.2 + ‖z.2.2‖ ^ 2 / 2) + bfun z.1.1
    simp only [cuspTransverseBarrier, cuspTransverseEnergy]
    rw [← hk, hr]
    dsimp [a, bfun]
    simp only [div_eq_mul_inv]
    ring
  have hGradEq (x : GKEK.Phase d)
      (hx : (cuspTransverseBarrierCoordinates Ψ x).1.1 ∈ Ioo 0 b) :
      GKEK.gradP
          (fun w : ℝ × GKEK.Phase d =>
            cuspTransverseBarrier W f control.k control.J ε K δ C
              (WithLp.ofLp (Ψ w.2.q)).1 (WithLp.ofLp (Ψ w.2.q)).2
              (WithLp.ofLp (Ψ.linearIsometryEquiv w.2.p)).2)
          (0, x) = gradModel x := by
    have hk := hkbarEq (cuspTransverseBarrierCoordinates Ψ x).1.1
      ⟨hx.1.le, hx.2.le⟩
    rw [cuspTransverseBarrier_gradP_formula Ψ W f control.k control.J ε K δ C x]
    change (1 / (K * (ε + control.k
        (cuspTransverseBarrierCoordinates Ψ x).1.1))) •
          Ψ.linearIsometryEquiv.symm (WithLp.toLp 2
            (0, (cuspTransverseBarrierCoordinates Ψ x).2.2)) =
      a (cuspTransverseBarrierCoordinates Ψ x).1.1 •
          Ψ.linearIsometryEquiv.symm (WithLp.toLp 2
            (0, (cuspTransverseBarrierCoordinates Ψ x).2.2))
    dsimp [a]
    rw [hk]
  have hEq : ∀ᶠ x in 𝓝 x₀,
      cuspTransverseBarrier W f control.k control.J ε K δ C
          (cuspTransverseBarrierCoordinates Ψ x).1.1
          (cuspTransverseBarrierCoordinates Ψ x).1.2
          (cuspTransverseBarrierCoordinates Ψ x).2.2 = model x ∧
        GKEK.gradP
          (fun w : ℝ × GKEK.Phase d =>
            cuspTransverseBarrier W f control.k control.J ε K δ C
              (WithLp.ofLp (Ψ w.2.q)).1 (WithLp.ofLp (Ψ w.2.q)).2
              (WithLp.ofLp (Ψ.linearIsometryEquiv w.2.p)).2)
          (0, x) = gradModel x := by
    filter_upwards [hsEvent] with x hx
    exact ⟨hBarrierEq x hx, hGradEq x hx⟩
  exact ⟨model, gradModel, hmodel, hgradModel, hEq⟩

private theorem cuspTransverseBarrier_locallyLipschitzOn_of_eventually_eq
    {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    {s : Set α} {f : α → β}
    (hmodels : ∀ x ∈ s, ∃ g : α → β, LocallyLipschitz g ∧
      ∀ᶠ y in 𝓝 x, f y = g y) : LocallyLipschitzOn s f := by
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hmodels x hx
  obtain ⟨K, u, hu, hK⟩ := hg x
  have hEq : {y | f y = g y} ∈ 𝓝 x := hfg
  let u' := u ∩ {y | f y = g y}
  refine ⟨K, u' ∩ s, ?_, ?_⟩
  · rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
    exact ⟨u', Filter.inter_mem hu hEq, Subset.rfl⟩
  · intro y hy z hz
    have hy' : y ∈ u' := hy.1
    have hz' : z ∈ u' := hz.1
    rw [hy'.2, hz'.2]
    exact hK hy'.1 hz'.1

/-! The weak comparison step in the proof of Proposition (sh:prop:branches) is the transverse
counterpart of the longitudinal barrier regularity estimate. -/

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches): the transverse
barrier has the regularity required by weak comparison. -/
theorem cuspTransverseBarrierRegularity
    {d : ℕ} (Ψ : AffineIsometryEquiv ℝ (Pos d) (GKEK.Chart (d - 1)))
    {a₀ : ℝ} {f fctrl Dctrl : ℝ → ℝ}
    (control : CuspForceControls a₀ fctrl Dctrl)
    (hf : ConvexOn ℝ Set.univ f) (hf₀ : ∀ s, 0 ≤ f s)
    {W : EuclideanSpace ℝ (Fin (d - 1)) → ℝ} (hW : LocallyLipschitz W)
    {ε K C δ R : ℝ} (hε : 0 < ε) (hK : 0 < K)
    (hδ : 0 < δ) (hδR : δ < R) (hRa : R ≤ control.a₁) :
    let V : Set (GKEK.Phase d) :=
      {x | (WithLp.ofLp (Ψ x.q)).1 ∈ Ioo 0 R}
    let B : GKEK.Phase d → ℝ := fun x =>
      cuspTransverseBarrier W f control.k control.J ε K δ C
        (WithLp.ofLp (Ψ x.q)).1 (WithLp.ofLp (Ψ x.q)).2
        (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2
    LocallyLipschitzOn V B ∧
      (∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (GKEK.Phase.mk x.q p))) ∧
      LocallyLipschitzOn V
        (fun x => GKEK.gradP (fun w => B w.2) (0, x)) := by
  classical
  let V : Set (GKEK.Phase d) :=
    {x | (WithLp.ofLp (Ψ x.q)).1 ∈ Ioo 0 R}
  let B : GKEK.Phase d → ℝ := fun x =>
    cuspTransverseBarrier W f control.k control.J ε K δ C
      (WithLp.ofLp (Ψ x.q)).1 (WithLp.ofLp (Ψ x.q)).2
      (WithLp.ofLp (Ψ.linearIsometryEquiv x.p)).2
  change LocallyLipschitzOn V B ∧
    (∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (GKEK.Phase.mk x.q p))) ∧
    LocallyLipschitzOn V
      (fun x => GKEK.gradP (fun w => B w.2) (0, x))
  have hV : ∀ x ∈ V,
      (cuspTransverseBarrierCoordinates Ψ x).1.1 ∈ Ioo 0 R := fun _ hx => hx
  have hBLoc : LocallyLipschitzOn V B := by
    apply cuspTransverseBarrier_locallyLipschitzOn_of_eventually_eq
      (s := V) (f := B)
    intro x hx
    obtain ⟨M, G, hM, hG, hEq⟩ :=
      cuspTransverseBarrier_regularModelsAt Ψ control hf hf₀ hW
        hε hK hδ hδR hRa x (hV x hx)
    refine ⟨M, hM, ?_⟩
    filter_upwards [hEq] with y hy
    change cuspTransverseBarrier W f control.k control.J ε K δ C
        (cuspTransverseBarrierCoordinates Ψ y).1.1
        (cuspTransverseBarrierCoordinates Ψ y).1.2
        (cuspTransverseBarrierCoordinates Ψ y).2.2 = M y
    exact hy.1
  have hBslice (x : GKEK.Phase d) :
      (fun p : Pos d => B (GKEK.Phase.mk x.q p)) =
        (fun p : Pos d =>
          cuspTransverseBarrier W f control.k control.J ε K δ C
            (WithLp.ofLp (Ψ x.q)).1 (WithLp.ofLp (Ψ x.q)).2
            (WithLp.ofLp (Ψ.linearIsometryEquiv p)).2) := by
    funext p
    simp only [B, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
  have hC2 : ∀ x ∈ V,
      ContDiff ℝ 2 (fun p : Pos d => B (GKEK.Phase.mk x.q p)) := by
    intro x hx
    rw [hBslice x]
    simp only [cuspTransverseBarrier, cuspTransverseEnergy]
    let v : Pos d → EuclideanSpace ℝ (Fin (d - 1)) := fun p =>
      (WithLp.ofLp (Ψ.linearIsometryEquiv p)).2
    have hv : ContDiff ℝ 2 v := by
      let S : GKEK.Chart (d - 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (d - 1)) :=
        (ContinuousLinearMap.snd ℝ ℝ
          (EuclideanSpace ℝ (Fin (d - 1)))).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ
            (EuclideanSpace ℝ (Fin (d - 1)))).toContinuousLinearMap
      have hS : ContDiff ℝ 2 S := S.contDiff
      have hΨ : ContDiff ℝ 2 Ψ.linearIsometryEquiv :=
        Ψ.linearIsometryEquiv.contDiff
      simpa [v, S, Function.comp_def] using hS.comp hΨ
    have hnorm : ContDiff ℝ 2 (fun p : Pos d => ‖v p‖ ^ 2) :=
      (contDiff_norm_sq ℝ).comp hv
    have hkin : ContDiff ℝ 2 (fun p : Pos d => ‖v p‖ ^ 2 / 2) :=
      hnorm.div_const 2
    have henergy : ContDiff ℝ 2
        (fun p : Pos d => W (WithLp.ofLp (Ψ x.q)).2 + ‖v p‖ ^ 2 / 2) := by
      exact contDiff_const.add hkin
    have hconstant : ContDiff ℝ 2 (fun _ : Pos d =>
        C / K * ∫ t in (WithLp.ofLp (Ψ x.q)).1..δ,
          (ε + control.J t ^ 2) /
            (Real.sqrt (ε + f t) * (ε + control.k t))) := contDiff_const
    exact (henergy.div_const
      (K * (ε + control.k (WithLp.ofLp (Ψ x.q)).1))).add hconstant
  have hGLoc : LocallyLipschitzOn V
      (fun x => GKEK.gradP (fun w => B w.2) (0, x)) := by
    apply cuspTransverseBarrier_locallyLipschitzOn_of_eventually_eq
      (s := V) (f := fun x => GKEK.gradP (fun w => B w.2) (0, x))
    intro x hx
    obtain ⟨M, G, hM, hG, hEq⟩ :=
      cuspTransverseBarrier_regularModelsAt Ψ control hf hf₀ hW
        hε hK hδ hδR hRa x (hV x hx)
    refine ⟨G, hG, ?_⟩
    filter_upwards [hEq] with y hy
    change GKEK.gradP (fun w : ℝ × GKEK.Phase d =>
        cuspTransverseBarrier W f control.k control.J ε K δ C
          (WithLp.ofLp (Ψ w.2.q)).1 (WithLp.ofLp (Ψ w.2.q)).2
          (WithLp.ofLp (Ψ.linearIsometryEquiv w.2.p)).2)
        (0, y) = G y
    exact hy.2
  exact ⟨hBLoc, hC2, hGLoc⟩

end GKEK.Internal.Cusp
