/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
public import GeometricKineticEK.Helper.Regularity.KrLemFundAdjoint
public import GeometricKineticEK.Helper.Regularity.KrKPos
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integrating the differentiated fundamental-kernel pairing -/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Laplacian

namespace GKEK.Internal.Regularity

private instance instKrLemFundIntegratePhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le NormedSpace.norm_smul_le

private instance instKrLemFundIntegratePhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private noncomputable def fundSourceKernel {d : ℕ} (z y : ℝ × GKEK.Phase d) : ℝ :=
  retardedKernel (z.1 - y.1)
    (GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p) (z.2.p - y.2.p))

private theorem fundSourceKernel_contDiffAt {d : ℕ} (z y : ℝ × GKEK.Phase d)
    (hy : y.1 < z.1) : ContDiffAt ℝ 2 (fundSourceKernel z) y := by
  change ContDiffAt ℝ 2 (fun y' =>
    retardedKernel (z.1 - y'.1)
      (GKEK.Phase.mk (z.2.q - y'.2.q - (z.1 - y'.1) • y'.2.p)
        (z.2.p - y'.2.p))) y
  exact (fundamentalAdjointEquation z y hy).2.1

private theorem fundSourceKernel_contDiffOn {d : ℕ} (z : ℝ × GKEK.Phase d) :
    ContDiffOn ℝ 2 (fundSourceKernel z) {y | y.1 < z.1} := by
  apply (isOpen_lt continuous_fst continuous_const).contDiffOn_iff.mpr
  intro y hy
  exact fundSourceKernel_contDiffAt z y hy

private noncomputable def fundPair {d : ℕ} (z : ℝ × GKEK.Phase d)
    (φ : ℝ × GKEK.Phase d → ℝ) (s : ℝ) (w : GKEK.Phase d) : ℝ :=
  fundSourceKernel z (s, w) * φ (s, w)

private def fundTimeSupportProjection {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ) :
    Set (GKEK.Phase d) := Prod.snd '' tsupport φ

private theorem fundTimeSupportProjection_compact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    IsCompact (fundTimeSupportProjection φ) := by
  exact hφ.2.isCompact.image continuous_snd

private theorem fund_phi_eq_zero_off_projection {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (s : ℝ) (w : GKEK.Phase d)
    (hw : w ∉ fundTimeSupportProjection φ) : φ (s, w) = 0 := by
  by_contra hne
  apply hw
  refine ⟨(s, w), ?_, rfl⟩
  change (s, w) ∈ closure (Function.support φ)
  apply subset_closure
  change φ (s, w) ≠ 0
  exact hne

private theorem fundPair_contDiffOn {d : ℕ} (z : ℝ × GKEK.Phase d)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    ContDiffOn ℝ 1 (Function.uncurry (fundPair z φ))
      (Set.Iio z.1 ×ˢ fundTimeSupportProjection φ) := by
  have hk' : ContDiffOn ℝ 1 (fundSourceKernel z) {y | y.1 < z.1} :=
    (fundSourceKernel_contDiffOn z).of_le (by norm_num)
  have hk : ContDiffOn ℝ 1 (fundSourceKernel z)
      (Set.Iio z.1 ×ˢ fundTimeSupportProjection φ) :=
    hk'.mono (by intro y hy; exact hy.1)
  have hφc : ContDiffOn ℝ 1 φ (Set.Iio z.1 ×ˢ fundTimeSupportProjection φ) :=
    (hφ.1.contDiffOn.of_le (by norm_num)).mono (by intro y hy; trivial)
  change ContDiffOn ℝ 1 (fun y : ℝ × GKEK.Phase d =>
    fundSourceKernel z y * φ y) _
  exact hk.mul hφc

private theorem fundIntegralOn_eq_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    (K : Set E) [MeasurableSpace E] (μ : Measure E) [TopologicalSpace E]
    (f : E → ℝ) (hK : MeasurableSet K) (hzero : ∀ x, x ∉ K → f x = 0) :
    ∫ x in K, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hK]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ K
  · simp [hx]
  · simp [hx, hzero x hx]

private theorem fundFDeriv_affine_comp_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v : E)
    (hg : DifferentiableAt ℝ g (L x + a)) :
    fderiv ℝ (fun u => g (L u + a)) x v = fderiv ℝ g (L x + a) (L v) := by
  have hA : HasFDerivAt (fun u : E => L u + a) L x :=
    (L.hasFDerivAt (x := x)).add_const a
  rw [show (fun u : E => g (L u + a)) = g ∘ (fun u => L u + a) by rfl,
    fderiv_comp x hg hA.differentiableAt, hA.fderiv]
  rfl

private theorem fundFDerivReal_apply_one_eq_deriv {f : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) : fderiv ℝ f x 1 = deriv f x := by
  have h₁ : HasFDerivAt f (fderiv ℝ f x) x := hf.hasFDerivAt
  have h₂ : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ (deriv f x)) x :=
    hf.hasDerivAt.hasFDerivAt
  have hEq := h₁.unique h₂
  have hEq' := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hEq
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at hEq'
  exact hEq'

private theorem fundPhaseMkZero {d : ℕ} :
    GKEK.Phase.mk (0 : GKEK.Pos d) 0 = 0 := by
  apply WithLp.toLp_injective 2
  simp [GKEK.Phase.mk]

private theorem fundPair_fderiv_time {d : ℕ} (z : ℝ × GKEK.Phase d)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) (hs : s < z.1) (w : GKEK.Phase d) :
    fderiv ℝ (fun u => fundPair z φ u w) s 1 =
      fundSourceKernel z (s, w) * GKEK.dT φ (s, w) +
        fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0) * φ (s, w) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, w)
  have hpoint : L s + a = (s, w) := by simp [L, a]
  have hkernelAt : ContDiffAt ℝ 2 (fundSourceKernel z) (s, w) :=
    fundSourceKernel_contDiffAt z (s, w) hs
  have hphiAt : ContDiffAt ℝ ∞ φ (s, w) := hφ.1.contDiffAt
  have hkernel : DifferentiableAt ℝ (fundSourceKernel z) (s, w) :=
    hkernelAt.differentiableAt (by norm_num)
  have hphi : DifferentiableAt ℝ φ (s, w) := hphiAt.differentiableAt (by norm_num)
  have hlineMap : ContDiffAt ℝ 2 (fun u : ℝ => (u, w)) s := by fun_prop
  have hkernelLineAt :
      ContDiffAt ℝ 2 (fun u : ℝ => fundSourceKernel z (u, w)) s := by
    change ContDiffAt ℝ 2 (fundSourceKernel z ∘ fun u : ℝ => (u, w)) s
    exact ContDiffAt.comp s hkernelAt hlineMap
  have hkernelLine : DifferentiableAt ℝ (fun u : ℝ => fundSourceKernel z (u, w)) s :=
    hkernelLineAt.differentiableAt (by norm_num)
  have hkernelEq :
      fderiv ℝ (fun u : ℝ => fundSourceKernel z (u, w)) s 1 =
        fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0) := by
    have hcomp := fundFDeriv_affine_comp_apply (fundSourceKernel z) L a s 1
      (by simpa [hpoint] using hkernel)
    calc
      fderiv ℝ (fun u : ℝ => fundSourceKernel z (u, w)) s 1 =
          deriv (fun u : ℝ => fundSourceKernel z (u, w)) s :=
        fundFDerivReal_apply_one_eq_deriv hkernelLine
      _ = fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0) := by
        simpa [L, a, fundPhaseMkZero] using hcomp
  have hphiAt2 : ContDiffAt ℝ 2 φ (s, w) := hphiAt.of_le (by norm_num)
  have hphiLineAt : ContDiffAt ℝ 2 (fun u : ℝ => φ (u, w)) s := by
    change ContDiffAt ℝ 2 (φ ∘ fun u : ℝ => (u, w)) s
    exact ContDiffAt.comp s hphiAt2 hlineMap
  have hphiLine : DifferentiableAt ℝ (fun u : ℝ => φ (u, w)) s :=
    hphiLineAt.differentiableAt (by norm_num)
  have hphiEq :
      fderiv ℝ (fun u : ℝ => φ (u, w)) s 1 = GKEK.dT φ (s, w) := by
    change fderiv ℝ (fun u : ℝ => φ (u, w)) s 1 =
      deriv (fun u => φ (u, w)) s
    exact fundFDerivReal_apply_one_eq_deriv hphiLine
  have hphiLineFull :
      fderiv ℝ (fun u : ℝ => φ (u, w)) s 1 =
        fderiv ℝ φ (s, w) (1, GKEK.Phase.mk 0 0) := by
    have hcomp := fundFDeriv_affine_comp_apply φ L a s 1
      (by simpa [hpoint] using hphi)
    simpa [L, a, fundPhaseMkZero] using hcomp
  have hphiFullEq : fderiv ℝ φ (s, w) (1, GKEK.Phase.mk 0 0) =
      GKEK.dT φ (s, w) := hphiLineFull.symm.trans hphiEq
  have hprod : DifferentiableAt ℝ
      (fun y : ℝ × GKEK.Phase d => fundSourceKernel z y * φ y) (s, w) := by
    change DifferentiableAt ℝ (fundSourceKernel z * φ) (s, w)
    exact hkernel.mul hphi
  have hpairLine : (fun u : ℝ => fundPair z φ u w) =
      fun u => (fundSourceKernel z * φ) (L u + a) := by
    funext u
    simp [fundPair, L, a]
  have hmul := fderiv_mul hkernel hphi
  change fderiv ℝ (fun y : ℝ × GKEK.Phase d => fundSourceKernel z y * φ y)
      (s, w) = _ at hmul
  have hmulApply := congrArg (fun D : (ℝ × GKEK.Phase d) →L[ℝ] ℝ =>
      D (1, GKEK.Phase.mk 0 0)) hmul
  calc
    fderiv ℝ (fun u : ℝ => fundPair z φ u w) s 1 =
        fderiv ℝ (fun y => fundSourceKernel z y * φ y) (s, w)
          (1, GKEK.Phase.mk 0 0) := by
      rw [hpairLine]
      have hcomp := fundFDeriv_affine_comp_apply
        (fun y : ℝ × GKEK.Phase d => fundSourceKernel z y * φ y)
        L a s 1 (by simpa [hpoint] using hprod)
      simpa [hpoint, L, a, fundPhaseMkZero] using hcomp
    _ = fundSourceKernel z (s, w) * GKEK.dT φ (s, w) +
          fderiv ℝ (fundSourceKernel z) (s, w)
            (1, GKEK.Phase.mk 0 0) * φ (s, w) := by
      rw [hmulApply]
      simp only [add_apply, smul_apply]
      rw [hphiFullEq]
      ring

private theorem fundPhaseMkAdd {d : ℕ} (x₁ x₂ y₁ y₂ : GKEK.Pos d) :
    GKEK.Phase.mk (x₁ + x₂) (y₁ + y₂) =
      GKEK.Phase.mk x₁ y₁ + GKEK.Phase.mk x₂ y₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem fundPhaseMk_contDiff {d : ℕ} :
    ContDiff ℝ ∞ (fun v : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk v.1 v.2) := by
  change ContDiff ℝ ∞ (WithLp.toLp 2 : GKEK.Pos d × GKEK.Pos d → GKEK.Phase d)
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff

private theorem fundPhaseMkQP {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem fundPhaseMkRight_contDiff {d : ℕ} (q : GKEK.Pos d) :
    ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk q p) := by
  let f : GKEK.Pos d → GKEK.Pos d × GKEK.Pos d := fun p => (q, p)
  have hf : ContDiff ℝ ∞ f := by fun_prop
  have h := fundPhaseMk_contDiff.comp hf
  have heq : (fun p : GKEK.Pos d × GKEK.Pos d => GKEK.Phase.mk p.1 p.2) ∘ f =
      fun p => GKEK.Phase.mk q p := by
    funext p
    rfl
  rw [← heq]
  exact h

private def fundPhasePairLinear {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem fundPhasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    fundPhasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := rfl

private def fundPhaseIntoSpaceTime {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem fundQSlice_fderiv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hf : DifferentiableAt ℝ f (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (t, GKEK.Phase.mk x p)) q e =
      fderiv ℝ f (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk e 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    fundPhasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := fundPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk 0 p)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk x p) := by
    apply Prod.ext
    · simp [L, fundPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk 0 p = GKEK.Phase.mk x p
      rw [fundPhasePairLinear_apply, ← fundPhaseMkAdd]
      simp
  have hpoint : L q + a = (t, GKEK.Phase.mk q p) := hmap q
  have hcomp := fundFDeriv_affine_comp_apply f L a q e
    (by simpa [hpoint] using hf)
  have hfun : (fun x : GKEK.Pos d => f (t, GKEK.Phase.mk x p)) =
      fun x => f (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  simp [L, fundPhaseIntoSpaceTime, A, fundPhasePairLinear_apply]

private theorem fundPSlice_fderiv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (q p e : GKEK.Pos d)
    (hf : DifferentiableAt ℝ f (t, GKEK.Phase.mk q p)) :
    fderiv ℝ (fun x : GKEK.Pos d => f (t, GKEK.Phase.mk q x)) p e =
      fderiv ℝ f (t, GKEK.Phase.mk q p) (0, GKEK.Phase.mk 0 e) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    fundPhasePairLinear 0 (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := fundPhaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (t, GKEK.Phase.mk q 0)
  have hmap (x : GKEK.Pos d) : L x + a = (t, GKEK.Phase.mk q x) := by
    apply Prod.ext
    · simp [L, fundPhaseIntoSpaceTime, a]
    · change A x + GKEK.Phase.mk q 0 = GKEK.Phase.mk q x
      rw [fundPhasePairLinear_apply, ← fundPhaseMkAdd]
      simp
  have hpoint : L p + a = (t, GKEK.Phase.mk q p) := hmap p
  have hcomp := fundFDeriv_affine_comp_apply f L a p e
    (by simpa [hpoint] using hf)
  have hfun : (fun x : GKEK.Pos d => f (t, GKEK.Phase.mk q x)) =
      fun x => f (L x + a) := by
    funext x
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  simp [L, fundPhaseIntoSpaceTime, A, fundPhasePairLinear_apply]

private theorem fundGradient_coordinate {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem fundGradQ_coordinate {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hf : DifferentiableAt ℝ f z) :
    GKEK.gradQ f z i = fderiv ℝ f z (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
  unfold GKEK.gradQ
  rw [fundGradient_coordinate]
  exact fundQSlice_fderiv f z.1 z.2.q z.2.p (EuclideanSpace.single i 1) hf

private theorem fundInner_eq_sum {d : ℕ} (x y : GKEK.Pos d) :
    inner ℝ x y = ∑ i : Fin d, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

private theorem fundDirectionalSecond_eq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have hfdDiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    hfd.differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply hfdDiff (differentiableAt_const v)]
  simp

private theorem fundLapP_eq_sum {d : ℕ} (f : ℝ × GKEK.Phase d → ℝ)
    (s : ℝ) (x : GKEK.Phase d)
    (hf : ∀ y : GKEK.Phase d, ContDiffAt ℝ 2 f (s, y)) :
    GKEK.lapP f (s, x) =
      ∑ i : Fin d,
        fderiv ℝ (fun y => fderiv ℝ f y (0, GKEK.Phase.mk 0
          (EuclideanSpace.single i 1))) (s, x)
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  let fP : GKEK.Pos d → ℝ := fun p => f (s, GKEK.Phase.mk x.q p)
  have hmap : ContDiffAt ℝ 2
      (fun p : GKEK.Pos d => (s, GKEK.Phase.mk x.q p)) x.p := by
    have hphase := fundPhaseMkRight_contDiff x.q
    have hfull : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (s, GKEK.Phase.mk x.q p)) := by
      exact contDiff_const.prodMk hphase
    exact hfull.contDiffAt.of_le (by norm_num)
  have hfP : ContDiffAt ℝ 2 fP x.p := by
    change ContDiffAt ℝ 2 (f ∘ fun p : GKEK.Pos d => (s, GKEK.Phase.mk x.q p)) x.p
    exact ContDiffAt.comp x.p (hf x) hmap
  let b : OrthonormalBasis (Fin d) ℝ (GKEK.Pos d) := EuclideanSpace.basisFun (Fin d) ℝ
  have hb (i : Fin d) : b i = EuclideanSpace.single i 1 := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hsum :
      Δ fP x.p =
        ∑ i : Fin d,
          fderiv ℝ (fun p => fderiv ℝ fP p (EuclideanSpace.single i 1)) x.p
            (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis fP b]
    change (∑ i : Fin d, iteratedFDeriv ℝ 2 fP x.p ![b i, b i]) = _
    apply Finset.sum_congr rfl
    intro i hi
    rw [hb i]
    exact (fundDirectionalSecond_eq fP x.p (EuclideanSpace.single i 1) hfP).symm
  have hFderiv : ∀ i : Fin d,
      fderiv ℝ (fun p => fderiv ℝ fP p (EuclideanSpace.single i 1)) x.p
          (EuclideanSpace.single i 1) =
        fderiv ℝ (fun y => fderiv ℝ f y (0, GKEK.Phase.mk 0
          (EuclideanSpace.single i 1))) (s, x)
          (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    intro i
    let e : GKEK.Pos d := EuclideanSpace.single i 1
    let v : ℝ × GKEK.Phase d := (0, GKEK.Phase.mk 0 e)
    let fp : ℝ × GKEK.Phase d → ℝ := fun y => fderiv ℝ f y v
    have heq : (fun p : GKEK.Pos d => fderiv ℝ fP p e) =
        fun p => fp (s, GKEK.Phase.mk x.q p) := by
      funext p
      exact fundPSlice_fderiv f s x.q p e
        ((hf (GKEK.Phase.mk x.q p)).differentiableAt (by norm_num))
    have hfpAt : DifferentiableAt ℝ fp (s, x) := by
      have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (s, x) :=
        (hf x).fderiv_right (by norm_num)
      have heval : ContDiffAt ℝ 1
          (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L v) (fderiv ℝ f (s, x)) := by
        fun_prop
      have hcomp : ContDiffAt ℝ 1 fp (s, x) := by
        change ContDiffAt ℝ 1
          ((fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L v) ∘ fderiv ℝ f) (s, x)
        exact ContDiffAt.comp (s, x) heval hfd
      exact hcomp.differentiableAt (by norm_num)
    have hcomp := fundPSlice_fderiv fp s x.q x.p e hfpAt
    rw [heq]
    simpa [fp, v, e, fundPhaseMkQP] using hcomp
  unfold GKEK.lapP
  change Δ fP x.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact hFderiv i

private noncomputable def fundSlice {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (s : ℝ) : GKEK.Phase d → ℝ := fun w => φ (s, w)

private theorem fundSlice_contDiff {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (s : ℝ) :
    ContDiff ℝ ∞ (fundSlice φ s) := by
  change ContDiff ℝ ∞ (φ ∘ fun w : GKEK.Phase d => (s, w))
  exact hφ.1.comp (contDiff_const.prodMk contDiff_id)

private theorem fundSlice_hasCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) : HasCompactSupport (fundSlice φ s) := by
  let K := fundTimeSupportProjection φ
  have hK : IsCompact K := fundTimeSupportProjection_compact φ hφ
  have hsub : Function.support (fundSlice φ s) ⊆ K := by
    intro w hw
    by_contra hnot
    exact hw (by simpa [fundSlice] using fund_phi_eq_zero_off_projection φ s w hnot)
  apply hK.of_isClosed_subset (isClosed_tsupport _) ?_
  exact closure_minimal hsub hK.isClosed

private theorem fundMomentumCoordinate_contDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun w : GKEK.Phase d => w.p i) := by
  let P : GKEK.Phase d →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
  change ContDiff ℝ ∞ P
  exact P.contDiff

private theorem fundSourceKernelPhase_contDiff {d : ℕ}
    (z : ℝ × GKEK.Phase d) (s : ℝ) (hs : s < z.1) :
    ContDiff ℝ ∞ (fun w : GKEK.Phase d => fundSourceKernel z (s, w)) := by
  let τ := z.1 - s
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hq : ContDiff ℝ ∞ (fun w : GKEK.Phase d => w.q) := by
    change ContDiff ℝ ∞ (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hp : ContDiff ℝ ∞ (fun w : GKEK.Phase d => w.p) := by
    change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hcoords : ContDiff ℝ ∞
      (fun w : GKEK.Phase d =>
        (z.2.q - w.q - τ • w.p, z.2.p - w.p)) := by
    fun_prop
  have hphase : ContDiff ℝ ∞
      (fun w : GKEK.Phase d =>
        GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p)) :=
    fundPhaseMk_contDiff.comp hcoords
  have hmap : ContDiff ℝ ∞ (fun w : GKEK.Phase d =>
      (τ, GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p))) :=
    contDiff_const.prodMk hphase
  have hk := (GKEK.Internal.Regularity.kernelSmooth hτ).comp hphase
  have hk2 : ContDiff ℝ ∞ (fun w : GKEK.Phase d =>
      retardedKernel τ
        (GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p))) :=
    hk
  have heq : (fun w : GKEK.Phase d => fundSourceKernel z (s, w)) =
      fun w => retardedKernel τ
        (GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p)) := by
    funext w
    simp [fundSourceKernel, τ]
  rw [heq]
  exact hk2

private def fundPhaseQEmbedding (d : ℕ) : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d where
  toFun q := GKEK.Phase.mk q 0
  map_add' q r := (WithLp.ext_iff 2).2 (by simp [GKEK.Phase.mk])
  map_smul' c q := (WithLp.ext_iff 2).2 (by simp [GKEK.Phase.mk])

private def fundPhaseQAxis (d : ℕ) : Submodule ℝ (GKEK.Phase d) :=
  LinearMap.range (fundPhaseQEmbedding d)

private def fundPhaseShear {d : ℕ} (c : ℝ) : GKEK.Phase d →ₗ[ℝ] GKEK.Phase d where
  toFun z := GKEK.Phase.mk (z.q + c • z.p) z.p
  map_add' z w := by
    apply (WithLp.ext_iff 2).2
    simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    module
  map_smul' a z := by
    apply (WithLp.ext_iff 2).2
    simp [GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    module

private theorem fundPhaseShear_det {d : ℕ} (c : ℝ) :
    LinearMap.det (fundPhaseShear (d := d) c) = 1 := by
  let W := fundPhaseQAxis d
  have hW : W ≤ W.comap (fundPhaseShear (d := d) c) := by
    intro z hz
    rcases hz with ⟨q, hq⟩
    rw [← hq]
    refine ⟨q, ?_⟩
    exact (WithLp.ext_iff 2).2 (by simp [fundPhaseShear, fundPhaseQEmbedding,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk])
  have hres : (fundPhaseShear (d := d) c).restrict hW = LinearMap.id := by
    ext z
    change fundPhaseShear (d := d) c z.1 = z.1
    have hz : z.1 ∈ W := z.2
    rcases hz with ⟨q, hq⟩
    rw [← hq]
    exact (WithLp.ext_iff 2).2 (by simp [fundPhaseShear, fundPhaseQEmbedding,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk])
  have hquot : W.mapQ W (fundPhaseShear (d := d) c) hW = LinearMap.id := by
    ext z
    apply (Submodule.Quotient.eq W).2
    change fundPhaseShear (d := d) c z - z ∈ W
    refine ⟨c • z.p, ?_⟩
    apply (WithLp.ext_iff 2).2
    change (c • z.p, 0) = (z.q + c • z.p - z.q, z.p - z.p)
    apply Prod.ext <;> abel_nf
  calc
    LinearMap.det (fundPhaseShear (d := d) c) =
        LinearMap.det ((fundPhaseShear (d := d) c).restrict hW) *
          LinearMap.det (W.mapQ W (fundPhaseShear (d := d) c) hW) :=
      LinearMap.det_eq_det_mul_det W (fundPhaseShear (d := d) c) hW
    _ = 1 := by rw [hres, hquot]; simp

private def fundPhaseShearEquiv {d : ℕ} (c : ℝ) :
    GKEK.Phase d ≃ₗ[ℝ] GKEK.Phase d where
  toFun := fundPhaseShear c
  invFun := fundPhaseShear (-c)
  left_inv z := by
    apply (WithLp.ext_iff 2).2
    simpa [fundPhaseShear, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using
      (Prod.eta z.ofLp)
  right_inv z := by
    apply (WithLp.ext_iff 2).2
    simpa [fundPhaseShear, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk] using
      (Prod.eta z.ofLp)
  map_add' z w := (fundPhaseShear c).map_add z w
  map_smul' a z := (fundPhaseShear c).map_smul a z

private theorem fundPhaseShearMeasurePreserving {d : ℕ} (c : ℝ) :
    MeasurePreserving (fundPhaseShear (d := d) c) volume volume := by
  have hdet : LinearMap.det (fundPhaseShear (d := d) c) ≠ 0 := by
    rw [fundPhaseShear_det]
    norm_num
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (GKEK.Phase d))) hdet
  have hmap' : Measure.map (fundPhaseShear (d := d) c) volume = volume := by
    rw [fundPhaseShear_det] at hmap
    simpa using hmap
  exact ⟨(fundPhaseShear (d := d) c).continuous_of_finiteDimensional.measurable, hmap'⟩

private theorem fundIntegral_center_sub_shear {d : ℕ} (c₀ : GKEK.Phase d) (c : ℝ)
    (g : GKEK.Phase d → ℝ) :
    ∫ w, g (c₀ - fundPhaseShear c w) ∂volume = ∫ y, g y ∂volume := by
  calc
    ∫ w, g (c₀ - fundPhaseShear c w) ∂volume =
        ∫ w, (fun y => g (c₀ - y)) (fundPhaseShear c w) ∂volume := rfl
    _ = ∫ y, g (c₀ - y) ∂volume :=
      (fundPhaseShearMeasurePreserving (d := d) c).integral_comp
        ((fundPhaseShear c).continuous_of_finiteDimensional.measurableEmbedding
          (fundPhaseShearEquiv (d := d) c).injective)
        (fun y => g (c₀ - y))
    _ = ∫ y, g (c₀ + y) ∂volume := by
      simpa [sub_eq_add_neg] using
        ((LinearIsometryEquiv.measurePreserving
          (LinearIsometryEquiv.neg ℝ : GKEK.Phase d ≃ₗᵢ[ℝ] GKEK.Phase d)).integral_comp
          (LinearIsometryEquiv.neg ℝ).toHomeomorph.measurableEmbedding
          (fun y => g (c₀ + y)))
    _ = ∫ y, g y ∂volume := integral_add_left_eq_self c₀ (μ := volume) (f := g)

private theorem fundSourceKernelPhaseMass {d : ℕ}
    (z : ℝ × GKEK.Phase d) (s : ℝ) (hs : s < z.1) :
    ∫ w : GKEK.Phase d, fundSourceKernel z (s, w) ∂volume = 1 := by
  let τ := z.1 - s
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hcoord (w : GKEK.Phase d) :
      GKEK.Phase.mk (z.2.q - w.q - τ • w.p) (z.2.p - w.p) =
        z.2 - fundPhaseShear τ w := by
    apply (WithLp.ext_iff 2).2
    change (z.2.q - w.q - τ • w.p, z.2.p - w.p) =
      (z.2.q - (w.q + τ • w.p), z.2.p - w.p)
    apply Prod.ext <;> module
  calc
    ∫ w, fundSourceKernel z (s, w) ∂volume =
        ∫ w, retardedKernel τ (z.2 - fundPhaseShear τ w) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with w
      simp [fundSourceKernel, τ, hcoord]
    _ = ∫ y, retardedKernel τ y ∂volume :=
      fundIntegral_center_sub_shear z.2 τ (fun y => retardedKernel τ y)
    _ = 1 := (kernelPos (d := d) hτ).2.2.2

private theorem fundIntegralByParts {d : ℕ}
    (f g : GKEK.Phase d → ℝ) (v : GKEK.Phase d)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) :
    ∫ x, f x * fderiv ℝ g x v ∂volume =
      -∫ x, fderiv ℝ f x v * g x ∂volume := by
  have hfc : Continuous f := hf.continuous
  have hgc : Continuous g := hg.continuous
  have hfdc : Continuous (fun x => fderiv ℝ f x v) := by
    exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgdc : Continuous (fun x => fderiv ℝ g x v) := by
    exact (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfg : Integrable (fun x : GKEK.Phase d => f x * g x) volume := by
    exact (hfc.mul hgc).integrable_of_hasCompactSupport hcg.mul_left
  have hfdg : Integrable (fun x => fderiv ℝ f x v * g x) volume := by
    exact (hfdc.mul hgc).integrable_of_hasCompactSupport
      hcg.mul_left
  have hfgd : Integrable (fun x => f x * fderiv ℝ g x v) volume := by
    exact (hfc.mul hgdc).integrable_of_hasCompactSupport
      (hcg.fderiv_apply (𝕜 := ℝ) v).mul_left
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hfdg hfgd hfg
  · intro x hx
    exact hf.contDiffAt.differentiableAt (by norm_num)
  · intro x hx
    exact hg.contDiffAt.differentiableAt (by norm_num)

private theorem fundDoubleIntegralByParts {d : ℕ}
    (f g : GKEK.Phase d → ℝ) (v : GKEK.Phase d)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hcg : HasCompactSupport g) :
    ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y v) x v ∂volume =
      ∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x v * g x ∂volume := by
  have hDg : ContDiff ℝ ∞ (fun x => fderiv ℝ g x v) := by
    exact (hg.fderiv_right (by simp)).clm_apply contDiff_const
  have hDf : ContDiff ℝ ∞ (fun x => fderiv ℝ f x v) := by
    exact (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hcg' : HasCompactSupport (fun x => fderiv ℝ g x v) :=
    hcg.fderiv_apply (𝕜 := ℝ) v
  have h₁ := fundIntegralByParts f (fun x => fderiv ℝ g x v) v hf hDg hcg'
  have h₂ := fundIntegralByParts (fun x => fderiv ℝ f x v) g v hDf hg hcg
  calc
    ∫ x, f x * fderiv ℝ (fun y => fderiv ℝ g y v) x v ∂volume =
        -∫ x, fderiv ℝ f x v * fderiv ℝ g x v ∂volume := h₁
    _ = ∫ x, fderiv ℝ (fun y => fderiv ℝ f y v) x v * g x ∂volume := by
      rw [h₂]
      simp

private theorem fundTimeDerivative_as_fderiv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) :
    GKEK.dT φ z = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, z.2)
  have hpoint : L z.1 + a = z := by simp [L, a]
  have hφAt : ContDiffAt ℝ ∞ φ z := hφ.contDiffAt
  have hdiff : DifferentiableAt ℝ φ z :=
    hφAt.differentiableAt (by norm_num)
  have hcomp := fundFDeriv_affine_comp_apply φ L a z.1 1
    (by simpa [hpoint] using hdiff)
  have hline : (fun t : ℝ => φ (t, z.2)) = fun t => φ (L t + a) := by
    funext t
    simp [L, a]
  have hlineSmooth : ContDiffAt ℝ ∞ (fun t : ℝ => φ (t, z.2)) z.1 := by
    exact hφ.contDiffAt.comp z.1 (by fun_prop)
  rw [GKEK.dT, hline]
  change deriv (fun t : ℝ => φ (L t + a)) z.1 = _
  calc
    deriv (fun t : ℝ => φ (L t + a)) z.1 =
        fderiv ℝ (fun t : ℝ => φ (L t + a)) z.1 1 := by
      apply (fundFDerivReal_apply_one_eq_deriv ?_).symm
      simpa [hline] using hlineSmooth.differentiableAt (by norm_num)
    _ = fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
      simpa [hpoint, L, a, fundPhaseMkZero] using hcomp

private theorem fundTimeDerivativeSlice_hasCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) : HasCompactSupport (fun w => GKEK.dT φ (s, w)) := by
  let K := fundTimeSupportProjection φ
  have hK : IsCompact K := fundTimeSupportProjection_compact φ hφ
  have hsub : Function.support (fun w => GKEK.dT φ (s, w)) ⊆ K := by
    intro w hw
    by_contra hnot
    have hnot' : (s, w) ∉ tsupport φ := by
      intro hmem
      exact hnot ⟨(s, w), hmem, rfl⟩
    have hzero := fundTimeDerivative_as_fderiv φ hφ.1 (s, w)
    have hfdzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hnot'
    have hzero' : GKEK.dT φ (s, w) = 0 := by
      rw [hzero]
      simp [hfdzero]
    exact hw hzero'
  apply hK.of_isClosed_subset (isClosed_tsupport _) ?_
  exact closure_minimal hsub hK.isClosed

private theorem fundPair_timeDerivative_continuous {d : ℕ}
    (z : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (s : ℝ) (hs : s < z.1) :
    Continuous (fun w =>
      fderiv ℝ (fun u => fundPair z φ u w) s 1) := by
  let k : GKEK.Phase d → ℝ := fun w => fundSourceKernel z (s, w)
  let ψ : GKEK.Phase d → ℝ := fun w => φ (s, w)
  have hk : ContDiff ℝ ∞ k := fundSourceKernelPhase_contDiff z s hs
  have hψ : ContDiff ℝ ∞ ψ := fundSlice_contDiff φ hφ s
  have hmap : Continuous (fun w : GKEK.Phase d => (s, w)) := by fun_prop
  have hfdφ : Continuous (fun w => fderiv ℝ φ (s, w)) :=
    (hφ.1.continuous_fderiv (by norm_num)).comp hmap
  have hdt : Continuous (fun w => GKEK.dT φ (s, w)) := by
    have hEq : (fun w => GKEK.dT φ (s, w)) =
        fun w => fderiv ℝ φ (s, w) (1, GKEK.Phase.mk 0 0) := by
      funext w
      exact fundTimeDerivative_as_fderiv φ hφ.1 (s, w)
    rw [hEq]
    exact hfdφ.clm_apply continuous_const
  have hopen : IsOpen {y : ℝ × GKEK.Phase d | y.1 < z.1} :=
    isOpen_lt continuous_fst continuous_const
  have hfdSourceOn := (fundSourceKernel_contDiffOn z).continuousOn_fderiv_of_isOpen
    hopen (by norm_num)
  have hfdSource : ContinuousOn
      (fun w : GKEK.Phase d => fderiv ℝ (fundSourceKernel z) (s, w)) Set.univ := by
    exact hfdSourceOn.comp hmap.continuousOn (by intro w hw; exact hs)
  have hfdSourceScalarOn : ContinuousOn
      (fun w => fderiv ℝ (fundSourceKernel z) (s, w)
        (1, GKEK.Phase.mk 0 0)) Set.univ :=
    hfdSource.clm_apply continuousOn_const
  have hfdSourceScalar : Continuous (fun w =>
      fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0)) :=
    continuousOn_univ.mp hfdSourceScalarOn
  have hEq : (fun w => fderiv ℝ (fun u => fundPair z φ u w) s 1) =
      fun w => k w * GKEK.dT φ (s, w) +
        fderiv ℝ (fundSourceKernel z) (s, w)
          (1, GKEK.Phase.mk 0 0) * ψ w := by
    funext w
    simpa [k, ψ, fundPair] using fundPair_fderiv_time z φ hφ s hs w
  rw [hEq]
  exact (hk.continuous.mul hdt).add (hfdSourceScalar.mul hψ.continuous)

private theorem fundPair_hasDerivAt {d : ℕ} (z : ℝ × GKEK.Phase d)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) (hs : s < z.1) :
    HasDerivAt (fun u => ∫ w : GKEK.Phase d, fundPair z φ u w ∂volume)
      (∫ w in fundTimeSupportProjection φ,
        (fderiv ℝ (fun u => fundPair z φ u w) s) 1 ∂volume) s := by
  let K := fundTimeSupportProjection φ
  have hK : IsCompact K := fundTimeSupportProjection_compact φ hφ
  have hparam := hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (f := fundPair z φ) (x₀ := s) (u := Set.Iio z.1)
    (Iio_mem_nhds hs) hK hK.measure_ne_top (by intro w hw; exact hw)
    (fundPair_contDiffOn z φ hφ)
  have hderivInt : Integrable
      (fun w : GKEK.Phase d => fderiv ℝ (fun u => fundPair z φ u w) s)
      (volume.restrict K) := by
    have hscalar : Continuous (fun w : GKEK.Phase d =>
        fderiv ℝ (fun u => fundPair z φ u w) s 1) :=
      fundPair_timeDerivative_continuous z φ hφ s hs
    have hcontinuous : Continuous (fun w : GKEK.Phase d =>
        (fderiv ℝ (fun u => fundPair z φ u w) s 1) •
          (ContinuousLinearMap.id ℝ ℝ)) := hscalar.smul continuous_const
    have hEq : (fun w : GKEK.Phase d => fderiv ℝ (fun u => fundPair z φ u w) s) =
        fun w => (fderiv ℝ (fun u => fundPair z φ u w) s 1) •
          (ContinuousLinearMap.id ℝ ℝ) := by
      funext w
      apply ContinuousLinearMap.ext
      intro r
      calc
        fderiv ℝ (fun u => fundPair z φ u w) s r =
            fderiv ℝ (fun u => fundPair z φ u w) s (r • (1 : ℝ)) := by simp
        _ = r • fderiv ℝ (fun u => fundPair z φ u w) s 1 := map_smul _ _ _
        _ = (fderiv ℝ (fun u => fundPair z φ u w) s 1) * r := by ring
    rw [hEq]
    exact hcontinuous.continuousOn.integrableOn_compact hK
  have hEq (u : ℝ) :
      (∫ w : GKEK.Phase d, fundPair z φ u w ∂volume) =
        ∫ w in K, fundPair z φ u w ∂volume := by
    rw [← integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ K
    · simp [hw]
    · simp [hw, fundPair, fund_phi_eq_zero_off_projection φ u w hw]
  have hevent :
      (fun u => ∫ w : GKEK.Phase d, fundPair z φ u w ∂volume) =ᶠ[nhds s]
        (fun u => ∫ w in K, fundPair z φ u w ∂volume) :=
    Filter.Eventually.of_forall hEq
  have hderiv := hparam.hasDerivAt.congr_of_eventuallyEq hevent
  apply hderiv.congr_deriv
  simpa using ContinuousLinearMap.integral_apply hderivInt (1 : ℝ)

private theorem fundTimePhaseSlice_fderiv {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (s : ℝ) (w v : GKEK.Phase d)
    (hf : DifferentiableAt ℝ f (s, w)) :
    fderiv ℝ (fun y : GKEK.Phase d => f (s, y)) w v =
      fderiv ℝ f (s, w) (0, v) := by
  let L : GKEK.Phase d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (GKEK.Phase d))
  let a : ℝ × GKEK.Phase d := (s, 0)
  have hpoint : L w + a = (s, w) := by simp [L, a]
  have hcomp := fundFDeriv_affine_comp_apply f L a w v
    (by simpa [hpoint] using hf)
  have hfun : (fun y : GKEK.Phase d => f (s, y)) = fun y => f (L y + a) := by
    funext y
    simp [L, a]
  simpa [hfun, hpoint, L, a] using hcomp

private theorem fundLapP_phase_sum {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (s : ℝ) (w : GKEK.Phase d)
    (hf : ∀ y : GKEK.Phase d, ContDiffAt ℝ 2 f (s, y)) :
    GKEK.lapP f (s, w) =
      ∑ i : Fin d, fderiv ℝ
        (fun y : GKEK.Phase d => fderiv ℝ (fun u => f (s, u)) y
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have hlap := fundLapP_eq_sum f s w hf
  change GKEK.lapP f (s, w) = _
  rw [hlap]
  apply Finset.sum_congr rfl
  intro i hi
  let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
  let V : ℝ × GKEK.Phase d := (0, v)
  let F : ℝ × GKEK.Phase d → ℝ := fun y => fderiv ℝ f y V
  have hFAt : ContDiffAt ℝ 1 F (s, w) := by
    have hfd : ContDiffAt ℝ 1 (fderiv ℝ f) (s, w) := (hf w).fderiv_right (by norm_num)
    have heval : ContDiffAt ℝ 1
        (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L V)
        (fderiv ℝ f (s, w)) := by fun_prop
    change ContDiffAt ℝ 1
      ((fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L V) ∘ fderiv ℝ f) (s, w)
    exact ContDiffAt.comp (s, w) heval hfd
  have hFdiff : DifferentiableAt ℝ F (s, w) :=
    hFAt.differentiableAt (by norm_num)
  have hfun : (fun y : GKEK.Phase d => F (s, y)) =
      fun y => fderiv ℝ (fun u => f (s, u)) y v := by
    funext y
    have hdiff : DifferentiableAt ℝ f (s, y) :=
      (hf y).differentiableAt (by norm_num)
    exact (fundTimePhaseSlice_fderiv f s y v hdiff).symm
  have hslice := fundTimePhaseSlice_fderiv F s w v hFdiff
  simpa [F, V, v, hfun] using hslice.symm

private theorem fundMomentumCoordinate_qderiv_zero {d : ℕ}
    (w : GKEK.Phase d) (i : Fin d) :
    fderiv ℝ (fun y : GKEK.Phase d => y.p i) w
      (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) = 0 := by
  let P : GKEK.Phase d →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
  let f : ℝ × GKEK.Phase d → ℝ := fun z => P z.2
  have hfcont : ContDiff ℝ ∞ f := by
    change ContDiff ℝ ∞ (P ∘ Prod.snd)
    exact P.contDiff.comp contDiff_snd
  have hf : DifferentiableAt ℝ f (0, w) := by
    exact hfcont.contDiffAt.differentiableAt (by norm_num)
  have hgrad := fundGradQ_coordinate f (0, w) i hf
  have hconst : (fun q : GKEK.Pos d => f (0, GKEK.Phase.mk q w.p)) =
      fun _ => w.p i := by
    funext q
    simp [f, P, GKEK.Phase.p, GKEK.Phase.mk, EuclideanSpace.proj]
  have hzero : GKEK.gradQ f (0, w) i = 0 := by
    unfold GKEK.gradQ
    rw [hconst]
    simp
  have hfull : fderiv ℝ f (0, w)
      (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) = 0 := by
    rw [← hgrad]
    exact hzero
  let L : GKEK.Phase d →L[ℝ] (ℝ × GKEK.Phase d) :=
    (0 : GKEK.Phase d →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (GKEK.Phase d))
  have hcomp := fundFDeriv_affine_comp_apply f L (0 : ℝ × GKEK.Phase d)
    w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) (by simpa [L] using hf)
  have hfun : (fun y : GKEK.Phase d => f (0, y)) = fun y => y.p i := by
    funext y
    simp [f, P, GKEK.Phase.p, EuclideanSpace.proj]
  have hcomp' : fderiv ℝ (fun y : GKEK.Phase d => f (0, y)) w
      (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) =
        fderiv ℝ f (0, w) (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    simpa [L] using hcomp
  simpa [hfun] using hcomp'.trans hfull

private theorem fundQCoordinateByParts {d : ℕ}
    (k ψ : GKEK.Phase d → ℝ) (i : Fin d)
    (hk : ContDiff ℝ ∞ k) (hψ : ContDiff ℝ ∞ ψ)
    (hψc : HasCompactSupport ψ) :
    ∫ w, k w *
        (fderiv ℝ ψ w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) * w.p i)
          ∂volume =
      -∫ w, fderiv ℝ k w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) *
        (ψ w * w.p i) ∂volume := by
  let v : GKEK.Phase d := GKEK.Phase.mk (EuclideanSpace.single i 1) 0
  let g : GKEK.Phase d → ℝ := fun w => ψ w * w.p i
  have hcoord : ContDiff ℝ ∞ (fun w : GKEK.Phase d => w.p i) :=
    fundMomentumCoordinate_contDiff i
  have hg : ContDiff ℝ ∞ g := by
    exact hψ.mul hcoord
  have hgc : HasCompactSupport g := by
    exact hψc.mul_right
  have hDg (w : GKEK.Phase d) :
      fderiv ℝ g w v = fderiv ℝ ψ w v * w.p i := by
    have hψdiff : DifferentiableAt ℝ ψ w :=
      (hψ.contDiffAt (x := w)).differentiableAt (by norm_num)
    have hcoordDiff : DifferentiableAt ℝ (fun y : GKEK.Phase d => y.p i) w :=
      (hcoord.contDiffAt (x := w)).differentiableAt (by norm_num)
    have hmul := fderiv_mul hψdiff hcoordDiff
    change (fderiv ℝ (ψ * fun y : GKEK.Phase d => y.p i) w) v = _
    rw [hmul]
    simp [v, fundMomentumCoordinate_qderiv_zero]
    ring
  have hparts := fundIntegralByParts k g v hk hg hgc
  calc
    ∫ w, k w *
        (fderiv ℝ ψ w v * w.p i) ∂volume =
        ∫ w, k w * fderiv ℝ g w v ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with w
      rw [hDg]
    _ = -∫ w, fderiv ℝ k w v * g w ∂volume := hparts
    _ = -∫ w, fderiv ℝ k w v * (ψ w * w.p i) ∂volume := rfl

private theorem fundQPairingByParts {d : ℕ}
    (z : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (s : ℝ) (hs : s < z.1) :
    -∫ w, fundSlice φ s w *
        inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w)) ∂volume =
      ∫ w, fundSourceKernel z (s, w) *
        inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume := by
  let k : GKEK.Phase d → ℝ := fun w => fundSourceKernel z (s, w)
  let ψ := fundSlice φ s
  have hk : ContDiff ℝ ∞ k := fundSourceKernelPhase_contDiff z s hs
  have hψ : ContDiff ℝ ∞ ψ := fundSlice_contDiff φ hφ s
  have hψc : HasCompactSupport ψ := fundSlice_hasCompactSupport φ hφ s
  have hkernelAt (w : GKEK.Phase d) :
      ContDiffAt ℝ 2 (fundSourceKernel z) (s, w) :=
    fundSourceKernel_contDiffAt z (s, w) hs
  have hphiAt (w : GKEK.Phase d) : ContDiffAt ℝ ∞ φ (s, w) :=
    hφ.1.contDiffAt
  have hgradCoordK (w : GKEK.Phase d) (i : Fin d) :
      GKEK.gradQ (fundSourceKernel z) (s, w) i =
        fderiv ℝ k w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [fundGradQ_coordinate _ _ _ ((hkernelAt w).differentiableAt (by norm_num))]
    exact (fundTimePhaseSlice_fderiv (fundSourceKernel z) s w
      (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
      ((hkernelAt w).differentiableAt (by norm_num))).symm
  have hgradCoordφ (w : GKEK.Phase d) (i : Fin d) :
      GKEK.gradQ φ (s, w) i =
        fderiv ℝ ψ w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [fundGradQ_coordinate _ _ _ ((hphiAt w).differentiableAt (by norm_num))]
    exact (fundTimePhaseSlice_fderiv φ s w
      (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
      ((hphiAt w).differentiableAt (by norm_num))).symm
  have hInnerK (w : GKEK.Phase d) :
      inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w)) =
        ∑ i : Fin d, w.p i * fderiv ℝ k w
          (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [fundInner_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hgradCoordK]
  have hInnerφ (w : GKEK.Phase d) :
      inner ℝ w.p (GKEK.gradQ φ (s, w)) =
        ∑ i : Fin d, w.p i * fderiv ℝ ψ w
          (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) := by
    rw [fundInner_eq_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hgradCoordφ]
  have hAint (i : Fin d) : Integrable
      (fun w => k w *
        (fderiv ℝ ψ w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) * w.p i))
      volume := by
    let v := GKEK.Phase.mk (EuclideanSpace.single i 1) 0
    have hvcont : Continuous (fun w : GKEK.Phase d => w.p i) :=
      (fundMomentumCoordinate_contDiff i).continuous
    have hDψcont : Continuous (fun w => fderiv ℝ ψ w v) :=
      (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hDψc : HasCompactSupport (fun w => fderiv ℝ ψ w v) :=
      hψc.fderiv_apply (𝕜 := ℝ) v
    have hprod : HasCompactSupport
        (fun w => fderiv ℝ ψ w v * w.p i) := hDψc.mul_right
    have hfinal : HasCompactSupport
        (fun w => k w * (fderiv ℝ ψ w v * w.p i)) := hprod.mul_left
    exact (hk.continuous.mul (hDψcont.mul hvcont)).integrable_of_hasCompactSupport hfinal
  have hBint (i : Fin d) : Integrable
      (fun w => fderiv ℝ k w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) *
        (ψ w * w.p i)) volume := by
    let v := GKEK.Phase.mk (EuclideanSpace.single i 1) 0
    have hvcont : Continuous (fun w : GKEK.Phase d => w.p i) :=
      (fundMomentumCoordinate_contDiff i).continuous
    have hDkcont : Continuous (fun w => fderiv ℝ k w v) :=
      (hk.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hprod : HasCompactSupport (fun w => ψ w * w.p i) := hψc.mul_right
    have hfinal : HasCompactSupport
        (fun w => fderiv ℝ k w v * (ψ w * w.p i)) := hprod.mul_left
    exact (hDkcont.mul (hψ.continuous.mul hvcont)).integrable_of_hasCompactSupport hfinal
  calc
    -∫ w, ψ w * inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w)) ∂volume =
        -∫ w, ∑ i : Fin d,
          ψ w * (w.p i * fderiv ℝ k w
            (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)) ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with w
      rw [hInnerK w]
      rw [Finset.mul_sum]
    _ = -∫ w, ∑ i : Fin d,
          fderiv ℝ k w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) *
            (ψ w * w.p i) ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with w
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ∑ i : Fin d, ∫ w,
          k w * (fderiv ℝ ψ w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) * w.p i)
            ∂volume := by
      calc
        -∫ w, ∑ i : Fin d,
            fderiv ℝ k w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) *
              (ψ w * w.p i) ∂volume =
            -∑ i : Fin d, ∫ w,
              fderiv ℝ k w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) *
                (ψ w * w.p i) ∂volume := by
          rw [integral_finsetSum Finset.univ (fun i hi => hBint i)]
        _ = ∑ i : Fin d, -∫ w,
              fderiv ℝ k w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) *
                (ψ w * w.p i) ∂volume := by
          rw [← Finset.sum_neg_distrib]
        _ = ∑ i : Fin d, ∫ w,
              k w * (fderiv ℝ ψ w
                (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) * w.p i) ∂volume := by
          apply Finset.sum_congr rfl
          intro i hi
          symm
          exact fundQCoordinateByParts k ψ i hk hψ hψc
    _ = ∫ w, ∑ i : Fin d, k w *
          (fderiv ℝ ψ w (GKEK.Phase.mk (EuclideanSpace.single i 1) 0) * w.p i)
            ∂volume := by
      symm
      exact integral_finsetSum Finset.univ (fun i hi => hAint i)
    _ = ∫ w, k w * inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with w
      rw [hInnerφ w]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

private theorem fundLaplacianPairingByParts {d : ℕ}
    (z : ℝ × GKEK.Phase d) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) (s : ℝ) (hs : s < z.1) :
    -∫ w, fundSlice φ s w * GKEK.lapP (fundSourceKernel z) (s, w) ∂volume =
      -∫ w, fundSourceKernel z (s, w) * GKEK.lapP φ (s, w) ∂volume := by
  let k : GKEK.Phase d → ℝ := fun w => fundSourceKernel z (s, w)
  let ψ := fundSlice φ s
  have hk : ContDiff ℝ ∞ k := fundSourceKernelPhase_contDiff z s hs
  have hψ : ContDiff ℝ ∞ ψ := fundSlice_contDiff φ hφ s
  have hψc : HasCompactSupport ψ := fundSlice_hasCompactSupport φ hφ s
  have hkernelAt (w : GKEK.Phase d) :
      ContDiffAt ℝ 2 (fundSourceKernel z) (s, w) :=
    fundSourceKernel_contDiffAt z (s, w) hs
  have hphiAt (w : GKEK.Phase d) : ContDiffAt ℝ 2 φ (s, w) := by
    have hAt : ContDiffAt ℝ ∞ φ (s, w) := hφ.1.contDiffAt
    exact hAt.of_le (by norm_num)
  have hAint (i : Fin d) : Integrable
      (fun w => ψ w * fderiv ℝ (fun y => fderiv ℝ k y
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) volume := by
    let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
    have hDk : ContDiff ℝ ∞ (fun y => fderiv ℝ k y v) :=
      (hk.fderiv_right (by simp)).clm_apply contDiff_const
    have hDkcont : Continuous (fun y => fderiv ℝ (fun x => fderiv ℝ k x v) y v) :=
      (hDk.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hfinal : HasCompactSupport
        (fun w => ψ w * fderiv ℝ (fun y => fderiv ℝ k y v) w v) :=
      hψc.mul_right
    exact (hψ.continuous.mul hDkcont).integrable_of_hasCompactSupport hfinal
  have hBint (i : Fin d) : Integrable
      (fun w => k w * fderiv ℝ (fun y => fderiv ℝ ψ y
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) volume := by
    let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
    have hDψc : HasCompactSupport (fun y => fderiv ℝ ψ y v) :=
      hψc.fderiv_apply (𝕜 := ℝ) v
    have hDψ : ContDiff ℝ ∞ (fun y => fderiv ℝ ψ y v) :=
      (hψ.fderiv_right (by simp)).clm_apply contDiff_const
    have hDψ2c : HasCompactSupport
        (fun y => fderiv ℝ (fun x => fderiv ℝ ψ x v) y v) :=
      hDψc.fderiv_apply (𝕜 := ℝ) v
    have hDψ2 : Continuous
        (fun y => fderiv ℝ (fun x => fderiv ℝ ψ x v) y v) :=
      (hDψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have hfinal : HasCompactSupport
        (fun w => k w * fderiv ℝ (fun y => fderiv ℝ ψ y v) w v) :=
      hDψ2c.mul_left
    exact (hk.continuous.mul hDψ2).integrable_of_hasCompactSupport hfinal
  have hsumB (w : GKEK.Phase d) := fundLapP_phase_sum φ s w hphiAt
  have hsliceEq : (fun u : GKEK.Phase d => φ (s, u)) = ψ := rfl
  have hsumB' (w : GKEK.Phase d) : GKEK.lapP φ (s, w) =
      ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ ψ y
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    simpa only [hsliceEq] using hsumB w
  have hfinalInt :
      ∫ w, k w * GKEK.lapP φ (s, w) ∂volume =
        ∫ w, ∑ i : Fin d, k w * fderiv ℝ (fun y => fderiv ℝ ψ y
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with w
    rw [hsumB' w, Finset.mul_sum]
  calc
    -∫ w, ψ w * GKEK.lapP (fundSourceKernel z) (s, w) ∂volume =
        -∫ w, ∑ i : Fin d, ψ w * fderiv ℝ
          (fun y => fderiv ℝ k y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with w
      rw [fundLapP_phase_sum (fundSourceKernel z) s w (by intro y; exact hkernelAt y)]
      simp only [k]
      rw [Finset.mul_sum]
    _ = ∑ i : Fin d, -∫ w, ψ w * fderiv ℝ
          (fun y => fderiv ℝ k y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
      calc
        -∫ w, ∑ i : Fin d, ψ w * fderiv ℝ
            (fun y => fderiv ℝ k y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
            (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume =
            -∑ i : Fin d, ∫ w, ψ w * fderiv ℝ
              (fun y => fderiv ℝ k y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
              (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
          rw [integral_finsetSum Finset.univ (fun i hi => hAint i)]
        _ = ∑ i : Fin d, -∫ w, ψ w * fderiv ℝ
              (fun y => fderiv ℝ k y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
              (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
          rw [← Finset.sum_neg_distrib]
    _ = ∑ i : Fin d, -∫ w, k w * fderiv ℝ
          (fun y => fderiv ℝ ψ y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
          (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      have hparts := fundDoubleIntegralByParts k ψ
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) hk hψ hψc
      calc
        ∫ w, ψ w * fderiv ℝ (fun y => fderiv ℝ k y
            (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
            (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume =
            ∫ w, fderiv ℝ (fun y => fderiv ℝ k y
              (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
              (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) * ψ w ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with w
          ring
        _ = _ := hparts.symm
    _ = -∫ w, k w * GKEK.lapP φ (s, w) ∂volume := by
      calc
        ∑ i : Fin d, -∫ w, k w * fderiv ℝ
            (fun y => fderiv ℝ ψ y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
            (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume =
            -∑ i : Fin d, ∫ w, k w * fderiv ℝ
              (fun y => fderiv ℝ ψ y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
              (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
          rw [← Finset.sum_neg_distrib]
        _ = -∫ w, ∑ i : Fin d, k w * fderiv ℝ
              (fun y => fderiv ℝ ψ y (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
              (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) ∂volume := by
          rw [integral_finsetSum Finset.univ (fun i hi => hBint i)]
        _ = -∫ w, k w * GKEK.lapP φ (s, w) ∂volume := by
          exact congrArg (fun r : ℝ => -r) hfinalInt.symm

private theorem fundAdjointTest_zero_off_support {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) :
    GKEK.kineticTransport φ z - GKEK.lapP φ z = 0 := by
  have hdiff : DifferentiableAt ℝ φ z :=
    hφ.1.contDiffAt.differentiableAt (by norm_num)
  have htime : GKEK.dT φ z = 0 := by
    rw [fundTimeDerivative_as_fderiv φ hφ.1 z]
    have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hz
    simp [hzero]
  have hgrad : GKEK.gradQ φ z = 0 := by
    ext i
    rw [fundGradQ_coordinate φ z i hdiff]
    have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hz
    simp [hzero]
  have hsecond (i : Fin d) :
      fderiv ℝ (fun y => fderiv ℝ φ y
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = 0 := by
    let v : ℝ × GKEK.Phase d :=
      (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
    have hfirst : tsupport (fun y => fderiv ℝ φ y v) ⊆ tsupport φ :=
      tsupport_fderiv_apply_subset ℝ v
    have hnot : z ∉ tsupport (fun y => fderiv ℝ φ y v) :=
      fun h => hz (hfirst h)
    have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ)
      (f := fun y => fderiv ℝ φ y v) hnot
    simpa [v] using congrArg (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ => L v) hzero
  have hlap : GKEK.lapP φ z = 0 := by
    rw [fundLapP_eq_sum φ z.1 z.2 (by
      intro w
      have hAt : ContDiffAt ℝ ∞ φ (z.1, w) := hφ.1.contDiffAt
      exact hAt.of_le (by norm_num))]
    simp [hsecond]
  rw [GKEK.kineticTransport, htime, hgrad, hlap]
  simp

private theorem fundAdjointTest_hasCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    HasCompactSupport (fun z => GKEK.kineticTransport φ z - GKEK.lapP φ z) := by
  have hsub : Function.support
      (fun z => GKEK.kineticTransport φ z - GKEK.lapP φ z) ⊆ tsupport φ := by
    intro z hz
    by_contra hnot
    exact hz (fundAdjointTest_zero_off_support φ hφ z hnot)
  exact hφ.2.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal hsub (isClosed_tsupport _)

private noncomputable def fundSecondTerm {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    ℝ × GKEK.Phase d → ℝ := fun z =>
      fderiv ℝ (fun y => fderiv ℝ φ y
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) z
        (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))

private theorem fundSecondTerm_continuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    Continuous (fundSecondTerm φ i) := by
  let v : ℝ × GKEK.Phase d :=
    (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))
  have hfirst : ContDiff ℝ ∞ (fun z => fderiv ℝ φ z v) := by
    exact (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  change Continuous (fun z => fderiv ℝ (fun y => fderiv ℝ φ y v) z v)
  exact (hfirst.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem fundAdjointTest_continuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ) :
    Continuous (fun z => GKEK.kineticTransport φ z - GKEK.lapP φ z) := by
  have htimeEq : (fun z => GKEK.dT φ z) =
      fun z => fderiv ℝ φ z (1, GKEK.Phase.mk 0 0) := by
    funext z
    exact fundTimeDerivative_as_fderiv φ hφ.1 z
  have htime : Continuous (fun z => GKEK.dT φ z) := by
    rw [htimeEq]
    exact (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hgradEq : (fun z => GKEK.gradQ φ z) =
      fun z => WithLp.toLp 2 (fun i : Fin d => fderiv ℝ φ z
        (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)) := by
    funext z
    ext i
    exact fundGradQ_coordinate φ z i
      (hφ.1.contDiffAt.differentiableAt (by norm_num))
  have hgrad : Continuous (fun z => GKEK.gradQ φ z) := by
    rw [hgradEq]
    have hcoords : Continuous (fun z : ℝ × GKEK.Phase d =>
        fun i : Fin d => fderiv ℝ φ z
          (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0)) :=
      continuous_pi fun i =>
      (hφ.1.continuous_fderiv (by norm_num)).clm_apply continuous_const
    have htoLp : Continuous
        (WithLp.toLp 2 : (Fin d → ℝ) → GKEK.Pos d) := by
      change Continuous ((EuclideanSpace.equiv (Fin d) ℝ).symm)
      exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
    exact htoLp.comp hcoords
  have hlapEq : (fun z => GKEK.lapP φ z) =
      fun z => ∑ i : Fin d, fundSecondTerm φ i z := by
    funext z
    rw [fundLapP_eq_sum φ z.1 z.2 (by
      intro w
      have hAt : ContDiffAt ℝ ∞ φ (z.1, w) := hφ.1.contDiffAt
      exact hAt.of_le (by norm_num))]
    rfl
  have hlap : Continuous (fun z => GKEK.lapP φ z) := by
    rw [hlapEq]
    exact continuous_finsetSum Finset.univ fun i hi => fundSecondTerm_continuous φ hφ.1 i
  have hp : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    change Continuous ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_snd
  have htransport : Continuous (fun z => GKEK.kineticTransport φ z) := by
    change Continuous (fun z => GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z))
    exact htime.add (continuous_inner.comp (hp.prodMk hgrad))
  exact htransport.sub hlap

private theorem fundSliceAdjointTest_hasCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) : HasCompactSupport
      (fun w => GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) := by
  let K := fundTimeSupportProjection φ
  have hK : IsCompact K := fundTimeSupportProjection_compact φ hφ
  have hsub : Function.support
      (fun w => GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) ⊆ K := by
    intro w hw
    by_contra hwK
    have hnot : (s, w) ∉ tsupport φ := by
      intro hmem
      exact hwK ⟨(s, w), hmem, rfl⟩
    exact hw (fundAdjointTest_zero_off_support φ hφ (s, w) hnot)
  exact hK.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal hsub hK.isClosed

private theorem fundSliceAdjointTest_continuous {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) : Continuous
      (fun w => GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) := by
  exact (fundAdjointTest_continuous φ hφ).comp
    (continuous_const.prodMk continuous_id)

private theorem fundSliceGradQ_hasCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) : HasCompactSupport (fun w => GKEK.gradQ φ (s, w)) := by
  let K := fundTimeSupportProjection φ
  have hK : IsCompact K := fundTimeSupportProjection_compact φ hφ
  have hsub : Function.support (fun w => GKEK.gradQ φ (s, w)) ⊆ K := by
    intro w hw
    by_contra hwK
    have hnot : (s, w) ∉ tsupport φ := by
      intro hmem
      exact hwK ⟨(s, w), hmem, rfl⟩
    have hzero : GKEK.gradQ φ (s, w) = 0 := by
      ext i
      rw [fundGradQ_coordinate φ (s, w) i
        (hφ.1.contDiffAt.differentiableAt (by norm_num))]
      exact congrArg (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ =>
        L (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0))
        (fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hnot)
    exact hw hzero
  exact hK.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal hsub hK.isClosed

private theorem fundSliceLapP_hasCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (s : ℝ) : HasCompactSupport (fun w => GKEK.lapP φ (s, w)) := by
  let K := fundTimeSupportProjection φ
  have hK : IsCompact K := fundTimeSupportProjection_compact φ hφ
  have hsub : Function.support (fun w => GKEK.lapP φ (s, w)) ⊆ K := by
    intro w hw
    by_contra hwK
    have hnot : (s, w) ∉ tsupport φ := by
      intro hmem
      exact hwK ⟨(s, w), hmem, rfl⟩
    have hzero : GKEK.lapP φ (s, w) = 0 := by
      rw [fundLapP_eq_sum φ s w (fun _ => hφ.1.contDiffAt.of_le (by norm_num))]
      have hsecond (i : Fin d) :
          fderiv ℝ (fun y => fderiv ℝ φ y
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) (s, w)
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) = 0 := by
        have hfirst : tsupport (fun y => fderiv ℝ φ y
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) ⊆ tsupport φ :=
          tsupport_fderiv_apply_subset ℝ _
        have hnot' : (s, w) ∉ tsupport (fun y => fderiv ℝ φ y
            (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) :=
          fun h => hnot (hfirst h)
        exact congrArg (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ =>
          L (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1)))
          (fderiv_of_notMem_tsupport (𝕜 := ℝ)
            (f := fun y => fderiv ℝ φ y
              (0, GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) hnot')
      simp [hsecond]
    exact hw hzero
  exact hK.of_isClosed_subset (isClosed_tsupport _) <|
    closure_minimal hsub hK.isClosed

private theorem fundSliceKernelGradQ_continuous {d : ℕ}
    (z : ℝ × GKEK.Phase d) (s : ℝ) (hs : s < z.1) :
    Continuous (fun w => GKEK.gradQ (fundSourceKernel z) (s, w)) := by
  have hk : ContDiff ℝ ∞ (fun w : GKEK.Phase d => fundSourceKernel z (s, w)) :=
    fundSourceKernelPhase_contDiff z s hs
  have hcoords : Continuous (fun w : GKEK.Phase d =>
      fun i : Fin d => fderiv ℝ (fun y => fundSourceKernel z (s, y)) w
        (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)) :=
    continuous_pi fun i =>
      (hk.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have htoLp : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → GKEK.Pos d) := by
    change Continuous ((EuclideanSpace.equiv (Fin d) ℝ).symm)
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hEq : (fun w => GKEK.gradQ (fundSourceKernel z) (s, w)) =
      fun w => WithLp.toLp 2 (fun i : Fin d =>
        fderiv ℝ (fun y => fundSourceKernel z (s, y)) w
          (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)) := by
    funext w
    ext i
    rw [fundGradQ_coordinate _ _ _
      ((fundSourceKernel_contDiffAt z (s, w) hs).differentiableAt (by norm_num))]
    exact (fundTimePhaseSlice_fderiv (fundSourceKernel z) s w
      (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
      ((fundSourceKernel_contDiffAt z (s, w) hs).differentiableAt (by norm_num))).symm
  rw [hEq]
  exact htoLp.comp hcoords

private theorem fundSliceKernelLapP_continuous {d : ℕ}
    (z : ℝ × GKEK.Phase d) (s : ℝ) (hs : s < z.1) :
    Continuous (fun w => GKEK.lapP (fundSourceKernel z) (s, w)) := by
  let k : GKEK.Phase d → ℝ := fun w => fundSourceKernel z (s, w)
  have hk : ContDiff ℝ ∞ k := fundSourceKernelPhase_contDiff z s hs
  have hEq : (fun w => GKEK.lapP (fundSourceKernel z) (s, w)) = fun w =>
      ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ k y
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1))) w
        (GKEK.Phase.mk 0 (EuclideanSpace.single i 1)) := by
    funext w
    simpa only [k] using fundLapP_phase_sum (fundSourceKernel z) s w
      (fun y => fundSourceKernel_contDiffAt z (s, y) hs)
  rw [hEq]
  exact continuous_finsetSum Finset.univ fun i hi => by
    let v : GKEK.Phase d := GKEK.Phase.mk 0 (EuclideanSpace.single i 1)
    have hDk : ContDiff ℝ ∞ (fun y => fderiv ℝ k y v) :=
      (hk.fderiv_right (by simp)).clm_apply contDiff_const
    exact (hDk.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem fundSliceGradQ_continuous {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    Continuous (fun w => GKEK.gradQ f (s, w)) := by
  have hψ : ContDiff ℝ ∞ (fun w : GKEK.Phase d => f (s, w)) := by
    exact hf.comp (contDiff_const.prodMk contDiff_id)
  have hcoords : Continuous (fun w : GKEK.Phase d =>
      fun i : Fin d => fderiv ℝ (fun y => f (s, y)) w
        (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)) :=
    continuous_pi fun i =>
      (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have htoLp : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → GKEK.Pos d) := by
    change Continuous ((EuclideanSpace.equiv (Fin d) ℝ).symm)
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous
  have hEq : (fun w => GKEK.gradQ f (s, w)) =
      fun w => WithLp.toLp 2 (fun i : Fin d =>
        fderiv ℝ (fun y => f (s, y)) w
          (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)) := by
    funext w
    ext i
    rw [fundGradQ_coordinate f (s, w) i
      (hf.contDiffAt.differentiableAt (by norm_num))]
    exact (fundTimePhaseSlice_fderiv f s w
      (GKEK.Phase.mk (EuclideanSpace.single i 1) 0)
      (hf.contDiffAt.differentiableAt (by norm_num))).symm
  rw [hEq]
  exact htoLp.comp hcoords

private theorem fundSliceOperatorPairing_hasDerivAt {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (z : ℝ × GKEK.Phase d) (s : ℝ) (hs : s < z.1) :
    HasDerivAt (fun u => ∫ w : GKEK.Phase d,
      fundPair z φ u w ∂volume)
      (∫ w : GKEK.Phase d, fundSourceKernel z (s, w) *
        (GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) ∂volume) s := by
  let K := fundTimeSupportProjection φ
  let k : GKEK.Phase d → ℝ := fun w => fundSourceKernel z (s, w)
  let ψ := fundSlice φ s
  have hK : IsCompact K := fundTimeSupportProjection_compact φ hφ
  have hdtSupport : HasCompactSupport (fun w => GKEK.dT φ (s, w)) :=
    fundTimeDerivativeSlice_hasCompactSupport φ hφ s
  have hψc : HasCompactSupport ψ := fundSlice_hasCompactSupport φ hφ s
  have hgradSupport : HasCompactSupport (fun w => GKEK.gradQ φ (s, w)) :=
    fundSliceGradQ_hasCompactSupport φ hφ s
  have hlapSupport : HasCompactSupport (fun w => GKEK.lapP φ (s, w)) :=
    fundSliceLapP_hasCompactSupport φ hφ s
  have hKopSupport : HasCompactSupport
      (fun w => GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) :=
    fundSliceAdjointTest_hasCompactSupport φ hφ s
  have hk : ContDiff ℝ ∞ k := fundSourceKernelPhase_contDiff z s hs
  have hψ : ContDiff ℝ ∞ ψ := fundSlice_contDiff φ hφ s
  have hdtc : Continuous (fun w => GKEK.dT φ (s, w)) := by
    have hEq : (fun w => GKEK.dT φ (s, w)) =
        fun w => fderiv ℝ φ (s, w) (1, GKEK.Phase.mk 0 0) := by
      funext w
      exact fundTimeDerivative_as_fderiv φ hφ.1 (s, w)
    rw [hEq]
    have hmap : Continuous (fun w : GKEK.Phase d => (s, w)) := by fun_prop
    have hfd : Continuous (fun w : GKEK.Phase d => fderiv ℝ φ (s, w)) :=
      (hφ.1.continuous_fderiv (by norm_num)).comp hmap
    exact hfd.clm_apply continuous_const
  have htargetCont : Continuous
      (fun w => GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) :=
    fundSliceAdjointTest_continuous φ hφ s
  have hgradφCont : Continuous (fun w => GKEK.gradQ φ (s, w)) :=
    fundSliceGradQ_continuous φ hφ.1 s
  have hgradkCont : Continuous (fun w => GKEK.gradQ (fundSourceKernel z) (s, w)) :=
    fundSliceKernelGradQ_continuous z s hs
  have hlapkCont : Continuous (fun w => GKEK.lapP (fundSourceKernel z) (s, w)) :=
    fundSliceKernelLapP_continuous z s hs
  have hlapphiCont : Continuous (fun w => GKEK.lapP φ (s, w)) := by
    have hp : Continuous (fun w : GKEK.Phase d => w.p) := by
      change Continuous ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ id)
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_id
    have htransport : Continuous (fun w => GKEK.kineticTransport φ (s, w)) := by
      change Continuous (fun w => GKEK.dT φ (s, w) + inner ℝ w.p (GKEK.gradQ φ (s, w)))
      exact hdtc.add (continuous_inner.comp (hp.prodMk hgradφCont))
    have hEq : (fun w => GKEK.lapP φ (s, w)) =
        fun w => GKEK.kineticTransport φ (s, w) -
          (GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) := by
      funext w
      ring
    rw [hEq]
    exact htransport.sub htargetCont
  have hdtInt : Integrable (fun w => k w * GKEK.dT φ (s, w)) volume :=
    (hk.continuous.mul hdtc).integrable_of_hasCompactSupport hdtSupport.mul_left
  have hderivCont : Continuous (fun w =>
      fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0)) := by
    have hopen : IsOpen {y : ℝ × GKEK.Phase d | y.1 < z.1} :=
      isOpen_lt continuous_fst continuous_const
    have hcont := (fundSourceKernel_contDiffOn z).continuousOn_fderiv_of_isOpen
      hopen (show 1 ≤ 2 from by norm_num)
    have hmap : Continuous (fun w : GKEK.Phase d => (s, w)) :=
      by fun_prop
    have hcont' : ContinuousOn (fun w => fderiv ℝ (fundSourceKernel z) (s, w))
        Set.univ := by
      exact hcont.comp hmap.continuousOn (by intro w hw; exact hs)
    have hscalar : ContinuousOn (fun w =>
        fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0)) Set.univ :=
      hcont'.clm_apply continuousOn_const
    exact continuousOn_univ.mp hscalar
  have hcrossInt : Integrable (fun w =>
      fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0) * ψ w) volume :=
    (hderivCont.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hkernelGradCont : Continuous
      (fun w => inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w))) := by
    have hp : Continuous (fun w : GKEK.Phase d => w.p) := by
      change Continuous ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ id)
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_id
    exact continuous_inner.comp (hp.prodMk hgradkCont)
  have hkernelGradInt : Integrable (fun w =>
      inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w)) * ψ w) volume :=
    (hkernelGradCont.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hkernelLapInt : Integrable (fun w =>
      GKEK.lapP (fundSourceKernel z) (s, w) * ψ w) volume :=
    (hlapkCont.mul hψ.continuous).integrable_of_hasCompactSupport hψc.mul_left
  have hgradφMulInt : Integrable (fun w => k w *
      inner ℝ w.p (GKEK.gradQ φ (s, w))) volume := by
    have hp : Continuous (fun w : GKEK.Phase d => w.p) := by
      change Continuous ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ id)
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.comp continuous_id
    have hsupp : HasCompactSupport
        (fun w => inner ℝ w.p (GKEK.gradQ φ (s, w))) := by
      have hsub : Function.support
          (fun w => inner ℝ w.p (GKEK.gradQ φ (s, w))) ⊆ K := by
        intro w hw
        by_contra hwK
        have hnot : (s, w) ∉ tsupport φ := by
          intro hmem
          exact hwK ⟨(s, w), hmem, rfl⟩
        have hzero : GKEK.gradQ φ (s, w) = 0 := by
          ext i
          rw [fundGradQ_coordinate φ (s, w) i
            (hφ.1.contDiffAt.differentiableAt (by norm_num))]
          exact congrArg (fun L : (ℝ × GKEK.Phase d) →L[ℝ] ℝ =>
            L (0, GKEK.Phase.mk (EuclideanSpace.single i 1) 0))
            (fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hnot)
        exact hw (by simp [hzero])
      exact hK.of_isClosed_subset (isClosed_tsupport _) <|
        closure_minimal hsub hK.isClosed
    exact ((hk.continuous.mul
      (continuous_inner.comp (hp.prodMk hgradφCont))).integrable_of_hasCompactSupport
        hsupp.mul_left)
  have hlapφMulInt : Integrable (fun w => k w * GKEK.lapP φ (s, w)) volume :=
    (hk.continuous.mul hlapphiCont).integrable_of_hasCompactSupport hlapSupport.mul_left
  have htargetInt : Integrable (fun w => k w *
      (GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w))) volume :=
    (hk.continuous.mul htargetCont).integrable_of_hasCompactSupport hKopSupport.mul_left
  have htimeKernel (w : GKEK.Phase d) :
      fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0) =
        -inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w)) -
          GKEK.lapP (fundSourceKernel z) (s, w) := by
    let kk : ℝ × GKEK.Phase d → ℝ := fun y' => retardedKernel (z.1 - y'.1)
      (GKEK.Phase.mk (z.2.q - y'.2.q - (z.1 - y'.1) • y'.2.p)
        (z.2.p - y'.2.p))
    have h := (fundamentalAdjointEquation z (s, w) hs).2.2.2.2.2
    change -fderiv ℝ kk (s, w) (1, GKEK.Phase.mk 0 0) -
      inner ℝ w.p (GKEK.gradQ kk (s, w)) - GKEK.lapP kk (s, w) = 0 at h
    change fderiv ℝ kk (s, w) (1, GKEK.Phase.mk 0 0) =
      -inner ℝ w.p (GKEK.gradQ kk (s, w)) - GKEK.lapP kk (s, w)
    linarith
  have hDpair (w : GKEK.Phase d) :
      fderiv ℝ (fun u => fundPair z φ u w) s 1 =
        k w * GKEK.dT φ (s, w) +
          fderiv ℝ (fundSourceKernel z) (s, w)
            (1, GKEK.Phase.mk 0 0) * φ (s, w) := by
    simpa [k, fundPair] using fundPair_fderiv_time z φ hφ s hs w
  have hzeroφ (w : GKEK.Phase d) (hw : w ∉ K) : φ (s, w) = 0 := by
    exact fund_phi_eq_zero_off_projection φ s w hw
  have hzerodt (w : GKEK.Phase d) (hw : w ∉ K) : GKEK.dT φ (s, w) = 0 := by
    have hnot : (s, w) ∉ tsupport φ := by
      intro hmem
      exact hw ⟨(s, w), hmem, rfl⟩
    rw [fundTimeDerivative_as_fderiv φ hφ.1 (s, w)]
    simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) (f := φ) hnot]
  have hderivZero (w : GKEK.Phase d) (hw : w ∉ K) :
      fderiv ℝ (fun u => fundPair z φ u w) s 1 = 0 := by
    rw [hDpair w, hzerodt w hw, hzeroφ w hw]
    ring
  have htargetZero (w : GKEK.Phase d) (hw : w ∉ K) :
      k w * (GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) = 0 := by
    rw [fundAdjointTest_zero_off_support φ hφ (s, w)]
    · simp
    · intro hmem
      exact hw ⟨(s, w), hmem, rfl⟩
  have hKmeas : MeasurableSet K := hK.measurableSet
  have hcrossInt' : Integrable (fun w =>
      fderiv ℝ (fundSourceKernel z) (s, w) (1, GKEK.Phase.mk 0 0) * φ (s, w)) volume := by
    simpa [ψ, fundSlice] using hcrossInt
  have hkernelGradInt' : Integrable (fun w =>
      inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w)) * φ (s, w)) volume := by
    simpa [ψ, fundSlice] using hkernelGradInt
  have hkernelLapInt' : Integrable (fun w =>
      GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w)) volume := by
    simpa [ψ, fundSlice] using hkernelLapInt
  have hQ : -(∫ w, inner ℝ w.p
        (GKEK.gradQ (fundSourceKernel z) (s, w)) * φ (s, w) ∂volume) =
      ∫ w, k w * inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume := by
    simpa [ψ, fundSlice, mul_comm] using fundQPairingByParts z φ hφ s hs
  have hLap : -(∫ w, GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w) ∂volume) =
      -(∫ w, k w * GKEK.lapP φ (s, w) ∂volume) := by
    simpa [ψ, fundSlice, mul_comm] using fundLaplacianPairingByParts z φ hφ s hs
  have hLapPos :
      (∫ w, GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w) ∂volume) =
        (∫ w, k w * GKEK.lapP φ (s, w) ∂volume) := neg_inj.mp hLap
  have hKernelTerm :
      (∫ w, fderiv ℝ (fundSourceKernel z) (s, w)
        (1, GKEK.Phase.mk 0 0) * φ (s, w) ∂volume) =
        (∫ w, k w * inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume) -
          ∫ w, k w * GKEK.lapP φ (s, w) ∂volume := by
    calc
      _ = (-(∫ w, inner ℝ w.p (GKEK.gradQ (fundSourceKernel z) (s, w)) *
            φ (s, w) ∂volume)) -
          ∫ w, GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w) ∂volume := by
        calc
          _ = ∫ w, (-inner ℝ w.p
                (GKEK.gradQ (fundSourceKernel z) (s, w)) * φ (s, w) -
                GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w)) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with w
            rw [htimeKernel w]
            ring
          _ = ∫ w, (-(inner ℝ w.p
                (GKEK.gradQ (fundSourceKernel z) (s, w)) * φ (s, w)) -
              GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w)) ∂volume := by
            apply integral_congr_ae
            filter_upwards [] with w
            ring
          _ = (∫ w, -(inner ℝ w.p
                (GKEK.gradQ (fundSourceKernel z) (s, w)) * φ (s, w)) ∂volume) -
              ∫ w, GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w) ∂volume :=
            integral_sub (hkernelGradInt'.neg) hkernelLapInt'
          _ = (-(∫ w, inner ℝ w.p
                (GKEK.gradQ (fundSourceKernel z) (s, w)) * φ (s, w) ∂volume)) -
              ∫ w, GKEK.lapP (fundSourceKernel z) (s, w) * φ (s, w) ∂volume := by
            rw [integral_neg]
      _ = (∫ w, k w * inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume) -
          ∫ w, k w * GKEK.lapP φ (s, w) ∂volume := by rw [hQ, hLapPos]
  have hParam := fundPair_hasDerivAt z φ hφ s hs
  apply hParam.congr_deriv
  calc
    (∫ w in K, (fderiv ℝ (fun u => fundPair z φ u w) s) 1 ∂volume) =
        ∫ w, (fderiv ℝ (fun u => fundPair z φ u w) s) 1 ∂volume := by
      exact fundIntegralOn_eq_of_eq_zero K volume
        (fun w => fderiv ℝ (fun u => fundPair z φ u w) s 1) hKmeas hderivZero
    _ = ∫ w, k w * GKEK.dT φ (s, w) +
          fderiv ℝ (fundSourceKernel z) (s, w)
            (1, GKEK.Phase.mk 0 0) * φ (s, w) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with w
      exact hDpair w
    _ = ∫ w, k w * GKEK.dT φ (s, w) ∂volume +
          ∫ w, fderiv ℝ (fundSourceKernel z) (s, w)
            (1, GKEK.Phase.mk 0 0) * φ (s, w) ∂volume := by
      rw [integral_add hdtInt hcrossInt']
    _ = ∫ w, k w * GKEK.dT φ (s, w) ∂volume +
          (∫ w, k w * inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume -
            ∫ w, k w * GKEK.lapP φ (s, w) ∂volume) := by
      rw [hKernelTerm]
    _ = ∫ w, k w * (GKEK.kineticTransport φ (s, w) -
          GKEK.lapP φ (s, w)) ∂volume := by
      calc
        _ = (∫ w, k w * GKEK.dT φ (s, w) ∂volume +
              ∫ w, k w * inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume) -
            ∫ w, k w * GKEK.lapP φ (s, w) ∂volume := by ring
        _ = (∫ w, k w * GKEK.kineticTransport φ (s, w) ∂volume) -
            ∫ w, k w * GKEK.lapP φ (s, w) ∂volume := by
          congr 1
          calc
            _ = ∫ w, k w * GKEK.dT φ (s, w) +
                  k w * inner ℝ w.p (GKEK.gradQ φ (s, w)) ∂volume := by
              rw [integral_add hdtInt hgradφMulInt]
            _ = ∫ w, k w * GKEK.kineticTransport φ (s, w) ∂volume := by
              apply integral_congr_ae
              filter_upwards [] with w
              simp [GKEK.kineticTransport]
              ring
        _ = _ := by
          have htransportInt : Integrable
              (fun w => k w * GKEK.kineticTransport φ (s, w)) volume := by
            have hsum := hdtInt.add hgradφMulInt
            have heq : (fun w => k w * GKEK.kineticTransport φ (s, w)) =
                (fun w => k w * GKEK.dT φ (s, w)) +
                  (fun w => k w * inner ℝ w.p (GKEK.gradQ φ (s, w))) := by
              funext w
              simp [GKEK.kineticTransport, mul_add]
            rw [heq]
            exact hsum
          calc
            (∫ w, k w * GKEK.kineticTransport φ (s, w) ∂volume) -
                ∫ w, k w * GKEK.lapP φ (s, w) ∂volume =
              ∫ w, (k w * GKEK.kineticTransport φ (s, w) -
                k w * GKEK.lapP φ (s, w)) ∂volume := by
                  rw [← integral_sub htransportInt hlapφMulInt]
            _ = ∫ w, k w * (GKEK.kineticTransport φ (s, w) -
                GKEK.lapP φ (s, w)) ∂volume := by
                  apply integral_congr_ae
                  filter_upwards [] with w
                  ring

private theorem fundKernel_mul_smoothCompact_integrable {d : ℕ}
    (z : ℝ × GKEK.Phase d) (H : ℝ × GKEK.Phase d → ℝ)
    (hHcont : Continuous H) (hHsupport : HasCompactSupport H) :
    Integrable (fun y => fundSourceKernel z y * H y) volume := by
  classical
  let T : Set ℝ := Prod.fst '' tsupport H
  have hT : IsCompact T := hHsupport.isCompact.image continuous_fst
  have hTm : MeasurableSet T := hT.isClosed.measurableSet
  obtain ⟨B, hB⟩ := hHcont.bounded_above_of_compact_support hHsupport
  let C := max B 0
  have hC : 0 ≤ C := le_max_right _ _
  have hHbound (y : ℝ × GKEK.Phase d) : |H y| ≤ C := by
    rw [← Real.norm_eq_abs]
    exact (hB y).trans (le_max_left _ _)
  have hHzero (y : ℝ × GKEK.Phase d) (hy : y.1 ∉ T) : H y = 0 := by
    by_contra hn
    have hys : y ∈ tsupport H := subset_closure (by change H y ≠ 0; exact hn)
    exact hy ⟨y, hys, rfl⟩
  have hkmeas : Measurable (fun y : ℝ × GKEK.Phase d => fundSourceKernel z y) := by
    change Measurable (fun y : ℝ × GKEK.Phase d => retardedKernel (z.1 - y.1)
      (GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p)
        (z.2.p - y.2.p)))
    have hq : Measurable (fun y : ℝ × GKEK.Phase d => y.2.q) := by
      change Measurable ((WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
      exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
        measurable_snd
    have hp : Measurable (fun y : ℝ × GKEK.Phase d => y.2.p) := by
      change Measurable ((WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) ∘ Prod.snd)
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).continuous.measurable.comp
        measurable_snd
    have hqcoord (y : ℝ × GKEK.Phase d) :
        (GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p)
          (z.2.p - y.2.p)).q = z.2.q - y.2.q - (z.1 - y.1) • y.2.p := by
      simp [GKEK.Phase.q, GKEK.Phase.mk]
    have hpcoord (y : ℝ × GKEK.Phase d) :
        (GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p)
          (z.2.p - y.2.p)).p = z.2.p - y.2.p := by
      simp [GKEK.Phase.p, GKEK.Phase.mk]
    have hEq : (fun y : ℝ × GKEK.Phase d => retardedKernel (z.1 - y.1)
        (GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p)
          (z.2.p - y.2.p))) = fun y =>
        if 0 < z.1 - y.1 then
          Real.exp (Real.log (3 / (4 * Real.pi ^ 2 * (z.1 - y.1) ^ 4)) *
            ((d : ℝ) / 2)) *
            Real.exp (-(3 * ‖z.2.q - y.2.q - (z.1 - y.1) • y.2.p -
              ((z.1 - y.1) / 2) • (z.2.p - y.2.p)‖ ^ 2 / (z.1 - y.1) ^ 3 +
              ‖z.2.p - y.2.p‖ ^ 2 / (4 * (z.1 - y.1)))) else 0 := by
      funext y
      by_cases ht : 0 < z.1 - y.1
      · simp [retardedKernel, ht, hqcoord y, hpcoord y,
          Real.rpow_def_of_pos (by positivity :
          0 < 3 / (4 * Real.pi ^ 2 * (z.1 - y.1) ^ 4))]
      · simp [retardedKernel, ht]
    rw [hEq]
    refine Measurable.ite
      (measurableSet_lt measurable_const (measurable_const.sub measurable_fst)) ?_
      measurable_const
    fun_prop
  have hk_nonneg (s : ℝ) (w : GKEK.Phase d) : 0 ≤ fundSourceKernel z (s, w) := by
    by_cases hs : s < z.1
    · have hpos := (kernelPos (d := d)
        (show 0 < z.1 - s by linarith)).1
      have hpos' := hpos
        (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p))
      exact le_of_lt (by simpa [fundSourceKernel] using hpos')
    · have hle : z.1 - s ≤ 0 := by linarith
      simp [fundSourceKernel, retardedKernel, not_lt.mpr hle]
  have hk_integrable (s : ℝ) :
      Integrable (fun w : GKEK.Phase d => fundSourceKernel z (s, w)) volume := by
    by_cases hs : s < z.1
    · apply Integrable.of_integral_ne_zero
      rw [fundSourceKernelPhaseMass z s hs]
      norm_num
    · have hzero : (fun w : GKEK.Phase d => fundSourceKernel z (s, w)) = fun _ => 0 := by
        funext w
        have hle : z.1 - s ≤ 0 := by linarith
        simp [fundSourceKernel, retardedKernel, not_lt.mpr hle]
      rw [hzero]
      exact integrable_zero (α := GKEK.Phase d) (ε' := ℝ) (μ := volume)
  let major : ℝ × GKEK.Phase d → ℝ := fun y =>
    C * if y.1 ∈ T then fundSourceKernel z y else 0
  have hmajorMeas : Measurable major := by
    dsimp [major]
    exact measurable_const.mul <| Measurable.ite (hTm.preimage measurable_fst)
      hkmeas measurable_const
  have hmajorInt : Integrable major (volume.prod volume) := by
    apply (integrable_prod_iff hmajorMeas.aestronglyMeasurable).2
    constructor
    · filter_upwards [] with s
      by_cases hs : s ∈ T
      · simpa [major, hs] using (hk_integrable s).const_mul C
      · simp [major, hs]
    · have houterSM : AEStronglyMeasurable
        (fun s : ℝ => ∫ w : GKEK.Phase d, ‖major (s, w)‖ ∂volume) volume :=
          hmajorMeas.aestronglyMeasurable.norm.integral_prod_right'
      have htime : Integrable (Set.indicator T (fun _ : ℝ => C)) volume := by
        rw [integrable_indicator_iff hTm]
        exact integrableOn_const hT.measure_ne_top
      apply Integrable.mono' htime houterSM
      filter_upwards [] with s
      by_cases hsT : s ∈ T
      · by_cases hs : s < z.1
        · have hmass := fundSourceKernelPhaseMass z s hs
          have hkpos (w : GKEK.Phase d) :
              0 ≤ fundSourceKernel z (s, w) := hk_nonneg s w
          have hval : (∫ w : GKEK.Phase d, ‖major (s, w)‖ ∂volume) = C := by
            calc
              (∫ w, ‖major (s, w)‖ ∂volume) =
                  ∫ w, C * fundSourceKernel z (s, w) ∂volume := by
                    apply integral_congr_ae
                    filter_upwards [] with w
                    simp [major, hsT, abs_of_nonneg hC, abs_of_nonneg (hkpos w)]
              _ = C := by rw [integral_const_mul, hmass]; ring
          rw [hval]
          simp [hsT, abs_of_nonneg hC]
        · have hzero : (fun w : GKEK.Phase d => fundSourceKernel z (s, w)) = fun _ => 0 := by
            funext w
            have hle : z.1 - s ≤ 0 := by linarith
            simp [fundSourceKernel, retardedKernel, not_lt.mpr hle]
          have hval : (∫ w : GKEK.Phase d, ‖major (s, w)‖ ∂volume) = 0 := by
            calc
              _ = ∫ w : GKEK.Phase d, (0 : ℝ) ∂volume := by
                apply integral_congr_ae
                filter_upwards [] with w
                have hz := congrFun hzero w
                simp [major, hsT, hz]
              _ = 0 := by simp
          rw [hval]
          simp [hsT, hC]
      · have hval : (∫ w : GKEK.Phase d, ‖major (s, w)‖ ∂volume) = 0 := by
          simp [major, hsT]
        rw [hval]
        simp [hsT]
  rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
  apply Integrable.mono' hmajorInt
    (hkmeas.mul hHcont.measurable).aestronglyMeasurable
  filter_upwards [] with y
  by_cases hy : y.1 ∈ T
  · have hkpos := hk_nonneg y.1 y.2
    have hm := mul_le_mul_of_nonneg_left (hHbound y) hkpos
    have hbound : ‖fundSourceKernel z y * H y‖ ≤ C * fundSourceKernel z y := by
      calc
        ‖fundSourceKernel z y * H y‖ =
            fundSourceKernel z y * |H y| := by
          simp [Real.norm_eq_abs, abs_of_nonneg hkpos]
        _ ≤ fundSourceKernel z y * C := hm
        _ = C * fundSourceKernel z y := by ring
    simpa [major, hy] using hbound
  · have hzero := hHzero y hy
    simp [major, hy, hzero]

private theorem fundSourceKernel_groupFormula {d : ℕ}
    (z y : ℝ × GKEK.Phase d) :
    fundSourceKernel z y =
      retardedKernel (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).2 := by
  have hmul : GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z =
      (z.1 - y.1, GKEK.Phase.mk
        (z.2.q - y.2.q - (z.1 - y.1) • y.2.p) (z.2.p - y.2.p)) := by
    rcases y with ⟨s, w⟩
    apply Prod.ext
    · simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv]
      ring
    · apply (WithLp.ext_iff 2).2
      simp [GKEK.kolmogorovMul, GKEK.kolmogorovInv, GKEK.Phase.mk]
      constructor <;> simp [GKEK.Phase.q, GKEK.Phase.p] <;> module
  rw [hmul]
  rfl

/-- Integrates the differentiated fundamental pairing in time (the integrate step in the proof of
the fundamental identity). -/
theorem fundamentalIntegralIdentity {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsSmoothCompactTimePhaseTest φ)
    (z : ℝ × GKEK.Phase d) :
    let Kφ : ℝ × GKEK.Phase d → ℝ :=
      fun y => GKEK.kineticTransport φ y - GKEK.lapP φ y
    let Ψ : ℝ → ℝ := fun s =>
      ∫ w : GKEK.Phase d,
        retardedKernel (z.1 - s)
          (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
          φ (s, w) ∂volume
    (∀ s < z.1, HasDerivAt Ψ
      (∫ w : GKEK.Phase d,
        retardedKernel (z.1 - s)
          (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
        Kφ (s, w) ∂volume) s) ∧
    Integrable (fun s =>
      ∫ w : GKEK.Phase d,
        retardedKernel (z.1 - s)
          (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
        Kφ (s, w) ∂volume) (volume.restrict (Set.Iio z.1)) ∧
    ∃ hInt : Integrable (fun y =>
      retardedKernel
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1
        (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).2 * Kφ y) volume,
    (∫ s in Set.Iio z.1, ∫ w : GKEK.Phase d,
      retardedKernel (z.1 - s)
        (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p) (z.2.p - w.p)) *
      Kφ (s, w) ∂volume ∂volume) =
    groupConvolution (fun y => retardedKernel y.1 y.2) Kφ z hInt := by
  dsimp only
  have hHcont := fundAdjointTest_continuous φ hφ
  have hHsupport := fundAdjointTest_hasCompactSupport φ hφ
  have hJoint : Integrable
      (fun y => fundSourceKernel z y *
        (GKEK.kineticTransport φ y - GKEK.lapP φ y)) volume :=
    fundKernel_mul_smoothCompact_integrable z
      (fun y => GKEK.kineticTransport φ y - GKEK.lapP φ y) hHcont hHsupport
  have hJointProd : Integrable
      (fun y => fundSourceKernel z y *
        (GKEK.kineticTransport φ y - GKEK.lapP φ y))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    exact hJoint
  let F : ℝ → ℝ := fun s =>
    ∫ w : GKEK.Phase d, fundSourceKernel z (s, w) *
      (GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) ∂volume
  have hFInt : Integrable F volume := hJointProd.integral_prod_left
  have hFzero (s : ℝ) (hs : s ∉ Set.Iio z.1) : F s = 0 := by
    dsimp [F]
    have hle : z.1 - s ≤ 0 := by dsimp [Set.Iio] at hs; linarith
    calc
      (∫ w : GKEK.Phase d, fundSourceKernel z (s, w) *
          (GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) ∂volume) =
        ∫ w, (0 : ℝ) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with w
          simp [fundSourceKernel, retardedKernel, not_lt.mpr hle]
      _ = 0 := by simp
  have hFrestrict : (∫ s in Set.Iio z.1, F s ∂volume) = ∫ s, F s ∂volume :=
    fundIntegralOn_eq_of_eq_zero (Set.Iio z.1) volume F measurableSet_Iio hFzero
  have hFubini :
      (∫ y, fundSourceKernel z y *
        (GKEK.kineticTransport φ y - GKEK.lapP φ y) ∂volume) = ∫ s, F s ∂volume := by
    rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)]
    simpa [F] using integral_prod _ hJointProd
  constructor
  · intro s hs
    simpa [fundSourceKernel, fundPair] using
      fundSliceOperatorPairing_hasDerivAt φ hφ z s hs
  constructor
  · exact hFInt.mono_measure (Measure.restrict_le_self)
  · have hInt : Integrable (fun y =>
        retardedKernel
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).1
          (GKEK.kolmogorovMul (GKEK.kolmogorovInv y) z).2 *
          (GKEK.kineticTransport φ y - GKEK.lapP φ y)) volume := by
      apply hJoint.congr
      filter_upwards [] with y
      rw [fundSourceKernel_groupFormula]
    refine ⟨hInt, ?_⟩
    have hconv :
        groupConvolution (fun y => retardedKernel y.1 y.2)
          (fun y => GKEK.kineticTransport φ y - GKEK.lapP φ y) z hInt =
        ∫ y, fundSourceKernel z y *
          (GKEK.kineticTransport φ y - GKEK.lapP φ y) ∂volume := by
      rw [groupConvolution]
      apply integral_congr_ae
      filter_upwards [] with y
      rw [← fundSourceKernel_groupFormula]
    calc
      (∫ s in Set.Iio z.1, ∫ w : GKEK.Phase d,
          retardedKernel (z.1 - s)
            (GKEK.Phase.mk (z.2.q - w.q - (z.1 - s) • w.p)
              (z.2.p - w.p)) *
            (GKEK.kineticTransport φ (s, w) - GKEK.lapP φ (s, w)) ∂volume ∂volume) =
        ∫ s in Set.Iio z.1, F s ∂volume := by
          apply setIntegral_congr_fun measurableSet_Iio
          intro s hs
          apply integral_congr_ae
          filter_upwards [] with w
          rfl
      _ = ∫ s, F s ∂volume := hFrestrict
      _ = ∫ y, fundSourceKernel z y *
          (GKEK.kineticTransport φ y - GKEK.lapP φ y) ∂volume := hFubini.symm
      _ = groupConvolution (fun y => retardedKernel y.1 y.2)
          (fun y => GKEK.kineticTransport φ y - GKEK.lapP φ y) z hInt := hconv.symm

end GKEK.Internal.Regularity
