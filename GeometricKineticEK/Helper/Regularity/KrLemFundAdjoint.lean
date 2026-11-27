/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Regularity.Defs
import GeometricKineticEK.Helper.Regularity.KrLemKernelDifferentialIdentities

/-! # The fundamental adjoint equation

The time-space chain rule and the formal adjoint identity for the kernel reflected
through a fixed later point.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff Laplacian RealInnerProductSpace

namespace GKEK.Internal.Regularity

private instance instKrLemFundAdjointPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instKrLemFundAdjointPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (GKEK.Phase d) := IsBoundedSMul.continuousSMul

private instance instKrLemFundAdjointSpaceTimeBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (ℝ × GKEK.Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

private instance instKrLemFundAdjointSpaceTimeContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (ℝ × GKEK.Phase d) := IsBoundedSMul.continuousSMul

private def sourceMap {d : ℕ} (z : ℝ × GKEK.Phase d) :
    ℝ × GKEK.Phase d → ℝ × GKEK.Phase d := fun u =>
  (z.1 - u.1,
    GKEK.Phase.mk (z.2.q - u.2.q - (z.1 - u.1) • u.2.p) (z.2.p - u.2.p))

private theorem sourceMap_contDiffAt {d : ℕ} (z y : ℝ × GKEK.Phase d) :
    ContDiffAt ℝ 2 (sourceMap z) y := by
  have hq : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
    change ContDiff ℝ ∞ (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hpp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
    change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
    exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hqY : ContDiffAt ℝ ∞ (fun u : ℝ × GKEK.Phase d => u.2.q) y := by
    exact hq.contDiffAt.comp y (by fun_prop)
  have hpY : ContDiffAt ℝ ∞ (fun u : ℝ × GKEK.Phase d => u.2.p) y := by
    exact hpp.contDiffAt.comp y (by fun_prop)
  have hmk : ContDiff ℝ ∞ (fun p : GKEK.Pos d × GKEK.Pos d =>
      GKEK.Phase.mk p.1 p.2) := by
    change ContDiff ℝ ∞ (WithLp.toLp 2 : GKEK.Pos d × GKEK.Pos d → _)
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.contDiff
  have hs : ContDiffAt ℝ 2 (fun u : ℝ × GKEK.Phase d => z.1 - u.1) y := by
    fun_prop
  have hc : ContDiffAt ℝ 2 (fun u : ℝ × GKEK.Phase d =>
      (z.2.q - u.2.q - (z.1 - u.1) • u.2.p, z.2.p - u.2.p)) y := by
    have hqY2 : ContDiffAt ℝ 2 (fun u : ℝ × GKEK.Phase d => u.2.q) y :=
      hqY.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hpY2 : ContDiffAt ℝ 2 (fun u : ℝ × GKEK.Phase d => u.2.p) y :=
      hpY.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    have hqsub : ContDiffAt ℝ 2 (fun u : ℝ × GKEK.Phase d => z.2.q - u.2.q) y := by
      simpa using (contDiffAt_const.sub hqY2)
    have hshear : ContDiffAt ℝ 2
        (fun u : ℝ × GKEK.Phase d => (z.1 - u.1) • u.2.p) y := by
      exact ContDiffAt.smul (𝕜' := ℝ) hs hpY2
    have hX : ContDiffAt ℝ 2
        (fun u : ℝ × GKEK.Phase d => z.2.q - u.2.q - (z.1 - u.1) • u.2.p) y := by
      exact hqsub.sub hshear
    have hV : ContDiffAt ℝ 2
        (fun u : ℝ × GKEK.Phase d => z.2.p - u.2.p) y := by
      simpa using (contDiffAt_const.sub hpY2)
    exact hX.prodMk hV
  have hp : ContDiffAt ℝ 2 (fun u : ℝ × GKEK.Phase d =>
      GKEK.Phase.mk (z.2.q - u.2.q - (z.1 - u.1) • u.2.p) (z.2.p - u.2.p)) y := by
    have hmk2 : ContDiffAt ℝ 2 (fun p : GKEK.Pos d × GKEK.Pos d =>
        GKEK.Phase.mk p.1 p.2)
        (z.2.q - y.2.q - (z.1 - y.1) • y.2.p, z.2.p - y.2.p) :=
      hmk.contDiffAt.of_le (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤))
    change ContDiffAt ℝ 2 (fun u => WithLp.toLp 2
      (z.2.q - u.2.q - (z.1 - u.1) • u.2.p, z.2.p - u.2.p)) y
    exact hmk2.comp y hc
  change ContDiffAt ℝ 2 (fun u => (z.1 - u.1,
    GKEK.Phase.mk (z.2.q - u.2.q - (z.1 - u.1) • u.2.p) (z.2.p - u.2.p))) y
  exact hs.prodMk hp

private theorem fderiv_affine_comp_apply {E F : Type*}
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

private theorem iteratedFDeriv_affine_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v₁ v₂ : E)
    (hg : ContDiff ℝ 2 g) :
    iteratedFDeriv ℝ 2 (fun u => g (L u + a)) x ![v₁, v₂] =
      iteratedFDeriv ℝ 2 g (L x + a) ![L v₁, L v₂] := by
  let gA : F → ℝ := fun u => g (u + a)
  have hshift : ContDiff ℝ 2 (fun u : F => u + a) := by fun_prop
  have hgA : ContDiff ℝ 2 gA := by
    change ContDiff ℝ 2 (g ∘ fun u : F => u + a)
    exact hg.comp hshift
  have hcomp := L.iteratedFDeriv_comp_right hgA x (i := 2) (by norm_num)
  calc
    iteratedFDeriv ℝ 2 (fun u => g (L u + a)) x ![v₁, v₂] =
        iteratedFDeriv ℝ 2 (gA ∘ L) x ![v₁, v₂] := by rfl
    _ = iteratedFDeriv ℝ 2 gA (L x) ![L v₁, L v₂] := by
      rw [hcomp]
      change iteratedFDeriv ℝ 2 gA (L x) (fun i => L (![v₁, v₂] i) : Fin 2 → F) = _
      congr 1
      funext i
      fin_cases i <;> simp
    _ = iteratedFDeriv ℝ 2 g (L x + a) ![L v₁, L v₂] := by
      exact congrArg (fun H : (Fin 2 → F) → ℝ => H ![L v₁, L v₂])
        (by simpa [gA] using
          (iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := g) 2 a (L x)))

private theorem iteratedFDeriv_affine_apply_at {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : F → ℝ) (L : E →L[ℝ] F) (a : F) (x v₁ v₂ : E)
    (hg : ContDiffAt ℝ 2 g (L x + a)) :
    iteratedFDeriv ℝ 2 (fun u => g (L u + a)) x ![v₁, v₂] =
      iteratedFDeriv ℝ 2 g (L x + a) ![L v₁, L v₂] := by
  let A : E → F := fun u => L u + a
  have hA (u : E) : HasFDerivAt A L u := by
    change HasFDerivAt (fun v : E => L v + a) L u
    exact (L.hasFDerivAt (x := u)).add_const a
  have hfdCont : ContDiffAt ℝ 1 (fun u : F => fderiv ℝ g u) (L x + a) := by
    let Ffam : F → F → ℝ := fun _ u => g u
    have hunc : ContDiffAt ℝ 2 (Function.uncurry Ffam) (L x + a, L x + a) := by
      change ContDiffAt ℝ 2 (g ∘ fun u : F × F => u.2) (L x + a, L x + a)
      exact hg.comp (L x + a, L x + a) (by fun_prop)
    have hid : ContDiffAt ℝ 1 (fun u : F => u) (L x + a) := contDiff_id.contDiffAt
    have h := ContDiffAt.fderiv hunc hid (by norm_num)
    change ContDiffAt ℝ 1 (fun u : F => fderiv ℝ g u) (L x + a) at h
    exact h
  have hfdDiff : DifferentiableAt ℝ (fun u : F => fderiv ℝ g u) (L x + a) :=
    hfdCont.differentiableAt (by norm_num)
  let C : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E F ℝ).flip L
  have hnear : ∀ᶠ u in 𝓝 x, ContDiffAt ℝ 2 g (A u) :=
    (hA x).continuousAt.eventually (hg.eventually (by norm_num))
  have hEq : (fun u : E => fderiv ℝ (fun v => g (A v)) u) =ᶠ[𝓝 x]
      fun u => C (fderiv ℝ g (A u)) := by
    filter_upwards [hnear] with u hu
    change fderiv ℝ (g ∘ A) u = C (fderiv ℝ g (A u))
    rw [fderiv_comp u (hu.differentiableAt (by norm_num)) (hA u).differentiableAt]
    rw [(hA u).fderiv]
    simp [C, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  have houter : HasFDerivAt
      (fun u : E => C (fderiv ℝ g (A u)))
      (C.comp ((fderiv ℝ (fun u : F => fderiv ℝ g u) (L x + a)).comp L)) x := by
    have hQ : HasFDerivAt (fun u : E => fderiv ℝ g (A u))
        ((fderiv ℝ (fun u : F => fderiv ℝ g u) (L x + a)).comp L) x :=
      hfdDiff.hasFDerivAt.comp x (hA x)
    exact C.hasFDerivAt.comp x hQ
  have hsecond :
      fderiv ℝ (fun u : E => fderiv ℝ (fun v => g (A v)) u) x =
        fderiv ℝ (fun u : E => C (fderiv ℝ g (A u))) x := hEq.fderiv_eq
  rw [iteratedFDeriv_two_apply]
  have hcalc := congrArg (fun T : E →L[ℝ] E →L[ℝ] ℝ => T v₁ v₂) hsecond
  rw [houter.fderiv] at hcalc
  simpa [C, ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.comp_apply,
    iteratedFDeriv_two_apply] using hcalc

private def phasePairLinear {d : ℕ} (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) :
    GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm :
    GKEK.Pos d × GKEK.Pos d →L[ℝ] GKEK.Phase d).comp (A.prod B)

private theorem phasePairLinear_apply {d : ℕ}
    (A B : GKEK.Pos d →L[ℝ] GKEK.Pos d) (v : GKEK.Pos d) :
    phasePairLinear A B v = GKEK.Phase.mk (A v) (B v) := by
  rfl

private def phaseIntoSpaceTime {d : ℕ} (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) :
    GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
  (0 : GKEK.Pos d →L[ℝ] ℝ).prod A

private theorem phaseIntoSpaceTime_apply {d : ℕ}
    (A : GKEK.Pos d →L[ℝ] GKEK.Phase d) (v : GKEK.Pos d) :
    phaseIntoSpaceTime A v = (0, A v) := rfl

private theorem phase_mk_add {d : ℕ} (x₁ x₂ y₁ y₂ : GKEK.Pos d) :
    GKEK.Phase.mk (x₁ + x₂) (y₁ + y₂) =
      GKEK.Phase.mk x₁ y₁ + GKEK.Phase.mk x₂ y₂ := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_add]

private theorem phase_mk_smul {d : ℕ} (c : ℝ) (x y : GKEK.Pos d) :
    GKEK.Phase.mk (c • x) (c • y) = c • GKEK.Phase.mk x y := by
  apply WithLp.ofLp_injective
  simp [GKEK.Phase.mk, WithLp.ofLp_smul]

private theorem phase_mk_neg {d : ℕ} (x y : GKEK.Pos d) :
    GKEK.Phase.mk (-x) (-y) = -GKEK.Phase.mk x y := by
  simpa using (phase_mk_smul (-1 : ℝ) x y)

private theorem phase_mk_zero {d : ℕ} :
    GKEK.Phase.mk (0 : GKEK.Pos d) 0 = 0 := by
  apply WithLp.toLp_injective 2
  simp [GKEK.Phase.mk]

private theorem phase_mk_qp {d : ℕ} (x : GKEK.Phase d) :
    GKEK.Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  change (x.q, x.p) = WithLp.ofLp x
  rfl

private theorem dT_eq_fderiv_time {d : ℕ}
    (f : ℝ × GKEK.Phase d → ℝ) (x : ℝ × GKEK.Phase d)
    (hf : DifferentiableAt ℝ f x) :
    GKEK.dT f x = fderiv ℝ f x (1, GKEK.Phase.mk 0 0) := by
  let L : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let a : ℝ × GKEK.Phase d := (0, x.2)
  have hfun : (fun t : ℝ => f (t, x.2)) = fun t => f (L t + a) := by
    funext t
    simp [L, a]
  have hAx : L x.1 + a = x := by simp [L, a]
  have hfA : DifferentiableAt ℝ f (L x.1 + a) := by simpa [hAx] using hf
  change fderiv ℝ (fun t : ℝ => f (t, x.2)) x.1 1 = _
  rw [hfun, fderiv_affine_comp_apply f L a x.1 1 hfA, hAx]
  simp [L, phase_mk_zero]

private theorem qSlice_fderiv_eq {d : ℕ}
    (G : ℝ × GKEK.Phase d → ℝ) (w : ℝ × GKEK.Phase d)
    (v : GKEK.Pos d) (hG : DifferentiableAt ℝ G w) :
    fderiv ℝ (fun q : GKEK.Pos d => G (w.1, GKEK.Phase.mk q w.2.p)) w.2.q v =
      fderiv ℝ G w (0, GKEK.Phase.mk v 0) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    phasePairLinear (ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := phaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (w.1, GKEK.Phase.mk 0 w.2.p)
  have hmap (q : GKEK.Pos d) : L q + a = (w.1, GKEK.Phase.mk q w.2.p) := by
    apply Prod.ext
    · simp [L, phaseIntoSpaceTime, a]
    · change A q + GKEK.Phase.mk 0 w.2.p = GKEK.Phase.mk q w.2.p
      rw [phasePairLinear_apply, ← phase_mk_add]
      simp
  have hpoint : L w.2.q + a = w := by
    calc
      L w.2.q + a = (w.1, GKEK.Phase.mk w.2.q w.2.p) := hmap w.2.q
      _ = w := by rw [phase_mk_qp]
  have hA : DifferentiableAt ℝ G (L w.2.q + a) := by simpa [hpoint] using hG
  have hcomp := fderiv_affine_comp_apply G L a w.2.q v hA
  have hfun : (fun q : GKEK.Pos d => G (w.1, GKEK.Phase.mk q w.2.p)) =
      fun q => G (L q + a) := by
    funext q
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  simp [L, phaseIntoSpaceTime, A, phasePairLinear_apply]

private theorem pSlice_fderiv_eq {d : ℕ}
    (G : ℝ × GKEK.Phase d → ℝ) (w : ℝ × GKEK.Phase d)
    (v : GKEK.Pos d) (hG : DifferentiableAt ℝ G w) :
    fderiv ℝ (fun p : GKEK.Pos d => G (w.1, GKEK.Phase.mk w.2.q p)) w.2.p v =
      fderiv ℝ G w (0, GKEK.Phase.mk 0 v) := by
  let A : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
    phasePairLinear 0 (ContinuousLinearMap.id ℝ (GKEK.Pos d))
  let L : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) := phaseIntoSpaceTime A
  let a : ℝ × GKEK.Phase d := (w.1, GKEK.Phase.mk w.2.q 0)
  have hmap (p : GKEK.Pos d) : L p + a = (w.1, GKEK.Phase.mk w.2.q p) := by
    apply Prod.ext
    · simp [L, phaseIntoSpaceTime, a]
    · change A p + GKEK.Phase.mk w.2.q 0 = GKEK.Phase.mk w.2.q p
      rw [phasePairLinear_apply, ← phase_mk_add]
      simp
  have hpoint : L w.2.p + a = w := by
    calc
      L w.2.p + a = (w.1, GKEK.Phase.mk w.2.q w.2.p) := hmap w.2.p
      _ = w := by rw [phase_mk_qp]
  have hA : DifferentiableAt ℝ G (L w.2.p + a) := by simpa [hpoint] using hG
  have hcomp := fderiv_affine_comp_apply G L a w.2.p v hA
  have hfun : (fun p : GKEK.Pos d => G (w.1, GKEK.Phase.mk w.2.q p)) =
      fun p => G (L p + a) := by
    funext p
    rw [hmap]
  rw [hfun, hcomp, hpoint]
  simp [L, phaseIntoSpaceTime, A, phasePairLinear_apply]

private theorem iteratedFDeriv_neg_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) :
    iteratedFDeriv ℝ 2 f x ![-v, -v] = iteratedFDeriv ℝ 2 f x ![v, v] := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp

private theorem gradient_coordinate_eq_fderiv {d : ℕ}
    (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d) (i : Fin d) :
    gradient f x i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  calc
    gradient f x i = inner ℝ (gradient f x) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f x (EuclideanSpace.single i 1) := inner_gradient_left

private theorem directional_second_as_iterated_at {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x v : E) (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v =
      iteratedFDeriv ℝ 2 f x ![v, v] := by
  have hfd : DifferentiableAt ℝ (fun y => fderiv ℝ f y) x := by
    have hcont : ContDiffAt ℝ 1 (fun y => fderiv ℝ f y) x := by
      let Ffam : E → E → ℝ := fun _ y => f y
      have hunc : ContDiffAt ℝ 2 (Function.uncurry Ffam) (x, x) := by
        change ContDiffAt ℝ 2 (f ∘ fun y : E × E => y.2) (x, x)
        exact hf.comp (x, x) (by fun_prop)
      have hid : ContDiffAt ℝ 1 (fun y : E => y) x := contDiff_id.contDiffAt
      have h := ContDiffAt.fderiv hunc hid (by norm_num)
      change ContDiffAt ℝ 1 (fun y : E => fderiv ℝ f y) x at h
      exact h
    exact hcont.differentiableAt (by norm_num)
  rw [iteratedFDeriv_two_apply]
  rw [fderiv_clm_apply hfd (differentiableAt_const v)]
  simp

private theorem sourceMap_q_affine {d : ℕ} (z y : ℝ × GKEK.Phase d)
    (q : GKEK.Pos d) :
    sourceMap z (y.1, GKEK.Phase.mk q y.2.p) =
      (phaseIntoSpaceTime
        (phasePairLinear (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0)) q +
        (z.1 - y.1,
          GKEK.Phase.mk (z.2.q - (z.1 - y.1) • y.2.p) (z.2.p - y.2.p)) := by
  apply Prod.ext
  · simp [sourceMap, phaseIntoSpaceTime]
  · apply WithLp.ofLp_injective
    simp [sourceMap, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      phaseIntoSpaceTime_apply, phasePairLinear_apply, WithLp.ofLp_add]
    module

private theorem sourceMap_p_affine {d : ℕ} (z y : ℝ × GKEK.Phase d)
    (τ : ℝ) (hτ : τ = z.1 - y.1) (p : GKEK.Pos d) :
    sourceMap z (y.1, GKEK.Phase.mk y.2.q p) =
      (phaseIntoSpaceTime
        (phasePairLinear (-(τ • ContinuousLinearMap.id ℝ (GKEK.Pos d)))
          (-ContinuousLinearMap.id ℝ (GKEK.Pos d)))) p +
        (τ, GKEK.Phase.mk (z.2.q - y.2.q) z.2.p) := by
  subst τ
  apply Prod.ext
  · simp [sourceMap, phaseIntoSpaceTime]
  · apply WithLp.ofLp_injective
    simp [sourceMap, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      phaseIntoSpaceTime_apply, phasePairLinear_apply, WithLp.ofLp_add]
    constructor <;> module

private theorem sourceMap_time_affine {d : ℕ} (z y : ℝ × GKEK.Phase d)
    (τ : ℝ) (hτ : τ = z.1 - y.1) (s : ℝ) :
    sourceMap z (y.1 + s, y.2) =
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (-1, GKEK.Phase.mk y.2.p 0) s +
        (τ, GKEK.Phase.mk (z.2.q - y.2.q - τ • y.2.p) (z.2.p - y.2.p)) := by
  subst τ
  apply Prod.ext
  · simp [sourceMap]
    ring
  · apply WithLp.ofLp_injective
    simp [sourceMap, GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk,
      WithLp.ofLp_add, WithLp.ofLp_smul]
    module

/-- Source-coordinate chain rule and annihilation by the formal adjoint kernel (the adjoint step in
the proof of the fundamental identity). -/
theorem fundamentalAdjointEquation {d : ℕ} (z y : ℝ × GKEK.Phase d)
    (hy : y.1 < z.1) :
    let g : ℝ × GKEK.Phase d → ℝ := fun w => retardedKernel w.1 w.2
    let k : ℝ × GKEK.Phase d → ℝ := fun y' =>
      retardedKernel (z.1 - y'.1)
        (GKEK.Phase.mk (z.2.q - y'.2.q - (z.1 - y'.1) • y'.2.p)
          (z.2.p - y'.2.p))
    let w : ℝ × GKEK.Phase d :=
      (z.1 - y.1,
        GKEK.Phase.mk (z.2.q - y.2.q - (z.1 - y.1) • y.2.p)
          (z.2.p - y.2.p))
    ContDiffAt ℝ 2 g w ∧ ContDiffAt ℝ 2 k y ∧
      fderiv ℝ k y (1, GKEK.Phase.mk 0 0) =
        -fderiv ℝ g w (1, GKEK.Phase.mk 0 0) + inner ℝ y.2.p (GKEK.gradQ g w) ∧
      GKEK.gradQ k y = -GKEK.gradQ g w ∧
      GKEK.gradP k y = -((z.1 - y.1) • GKEK.gradQ g w + GKEK.gradP g w) ∧
      -fderiv ℝ k y (1, GKEK.Phase.mk 0 0) - inner ℝ y.2.p (GKEK.gradQ k y) -
        GKEK.lapP k y = 0 := by
  let τ : ℝ := z.1 - y.1
  have hτ : 0 < τ := by dsimp [τ]; linarith
  let W : ℝ × GKEK.Phase d :=
    (τ, GKEK.Phase.mk (z.2.q - y.2.q - τ • y.2.p) (z.2.p - y.2.p))
  let G : ℝ × GKEK.Phase d → ℝ := fun u => retardedKernel u.1 u.2
  let K : ℝ × GKEK.Phase d → ℝ := fun u => G (sourceMap z u)
  have hker := kernelDifferentialIdentities τ hτ W.2.q W.2.p
  have hG' : ContDiffAt ℝ 2 G (τ, GKEK.Phase.mk W.2.q W.2.p) := by
    simpa [G] using hker.1
  have hG : ContDiffAt ℝ 2 G W := by
    simpa [phase_mk_qp] using hG'
  have hGdiff : DifferentiableAt ℝ G W := hG.differentiableAt (by norm_num)
  have hW : sourceMap z y = W := by
    simp [sourceMap, W, τ]
  have hK : ContDiffAt ℝ 2 K y := by
    change ContDiffAt ℝ 2 (G ∘ sourceMap z) y
    have hG' : ContDiffAt ℝ 2 G (sourceMap z y) := by simpa [hW] using hG
    exact hG'.comp y (sourceMap_contDiffAt z y)
  have hKfun : K = fun u => G (sourceMap z u) := rfl
  let eT : ℝ × GKEK.Phase d := (1, GKEK.Phase.mk 0 0)
  let vT : ℝ × GKEK.Phase d := (-1, GKEK.Phase.mk y.2.p 0)
  let LT : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) vT
  have hsourceTime (s : ℝ) : sourceMap z (y.1 + s, y.2) = LT s + W := by
    calc
      sourceMap z (y.1 + s, y.2) =
          ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) vT s +
            (τ, GKEK.Phase.mk (z.2.q - y.2.q - τ • y.2.p) (z.2.p - y.2.p)) := by
        simpa [vT] using sourceMap_time_affine z y τ rfl s
      _ = LT s + W := by simp [LT, W]
  have hKline : (fun s : ℝ => K (y.1 + s, y.2)) = fun s => G (LT s + W) := by
    funext s
    change G (sourceMap z (y.1 + s, y.2)) = G (LT s + W)
    rw [hsourceTime]
  let B : ℝ →L[ℝ] (ℝ × GKEK.Phase d) :=
    (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] GKEK.Phase d)
  let aY : ℝ × GKEK.Phase d := (y.1, y.2)
  have hlineY : HasFDerivAt (fun s : ℝ => (y.1 + s, y.2)) B 0 := by
    have h := (B.hasFDerivAt (x := 0)).add_const aY
    convert h using 1
    ext s
    · simp [B, aY]
      ring
    · simp [B, aY]
  have hlineK : HasDerivAt (fun s : ℝ => K (y.1 + s, y.2))
      (fderiv ℝ K y eT) 0 := by
    have h := (hK.differentiableAt (by norm_num)).hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hlineY.hasDerivAt (by simp)
    simpa [Function.comp_def, B, eT, phase_mk_zero] using h
  have hLT : HasFDerivAt (fun s : ℝ => LT s + W) LT 0 :=
    (LT.hasFDerivAt (x := 0)).add_const W
  have hlineG : HasDerivAt (fun s : ℝ => G (LT s + W))
      (fderiv ℝ G W vT) 0 := by
    have h := hGdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLT.hasDerivAt (by simp [LT])
    simpa [Function.comp_def, LT, vT] using h
  have htimeDeriv : fderiv ℝ K y eT = fderiv ℝ G W vT := by
    calc
      fderiv ℝ K y eT = deriv (fun s : ℝ => K (y.1 + s, y.2)) 0 := hlineK.deriv.symm
      _ = deriv (fun s : ℝ => G (LT s + W)) 0 := by rw [hKline]
      _ = fderiv ℝ G W vT := hlineG.deriv
  have hqGrad : inner ℝ y.2.p (GKEK.gradQ G W) =
      fderiv ℝ G W (0, GKEK.Phase.mk y.2.p 0) := by
    rw [real_inner_comm]
    change inner ℝ (gradient (fun q => G (W.1, GKEK.Phase.mk q W.2.p)) W.2.q) y.2.p = _
    rw [inner_gradient_left, qSlice_fderiv_eq G W y.2.p hGdiff]
  have htime : fderiv ℝ K y eT =
      -fderiv ℝ G W eT + inner ℝ y.2.p (GKEK.gradQ G W) := by
    have hvT : vT = -eT + (0, GKEK.Phase.mk y.2.p 0) := by
      simp [vT, eT, phase_mk_zero]
    calc
      fderiv ℝ K y eT = fderiv ℝ G W vT := htimeDeriv
      _ = -fderiv ℝ G W eT + inner ℝ y.2.p (GKEK.gradQ G W) := by
        rw [hvT, map_add, map_neg, hqGrad]
  let Lq : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    phaseIntoSpaceTime
      (phasePairLinear (-ContinuousLinearMap.id ℝ (GKEK.Pos d)) 0)
  let aq : ℝ × GKEK.Phase d :=
    (τ, GKEK.Phase.mk (z.2.q - τ • y.2.p) (z.2.p - y.2.p))
  have hqMap (q : GKEK.Pos d) :
      sourceMap z (y.1, GKEK.Phase.mk q y.2.p) = Lq q + aq := by
    simpa [Lq, aq, τ] using sourceMap_q_affine z y q
  have hqPoint : Lq y.2.q + aq = W := by
    rw [← hqMap]
    simp [sourceMap, W, τ, phase_mk_qp]
  have hLq (v : GKEK.Pos d) : Lq v = (0, GKEK.Phase.mk (-v) 0) := by
    simp [Lq, phaseIntoSpaceTime_apply, phasePairLinear_apply]
  let qK : GKEK.Pos d → ℝ := fun q => K (y.1, GKEK.Phase.mk q y.2.p)
  let qG : GKEK.Pos d → ℝ := fun q => G (W.1, GKEK.Phase.mk q W.2.p)
  have hqfun : qK = fun q => G (Lq q + aq) := by
    funext q
    change G (sourceMap z (y.1, GKEK.Phase.mk q y.2.p)) = G (Lq q + aq)
    rw [hqMap]
  have hGq : DifferentiableAt ℝ G (Lq y.2.q + aq) := by
    simpa [hqPoint] using hGdiff
  have hqderiv (v : GKEK.Pos d) : fderiv ℝ qK y.2.q v =
      -fderiv ℝ qG W.2.q v := by
    have hdir : ((0 : ℝ), GKEK.Phase.mk (-v) 0) =
        -((0 : ℝ), GKEK.Phase.mk v 0) := by
      apply Prod.ext
      · simp
      · simpa using phase_mk_neg v 0
    calc
      fderiv ℝ qK y.2.q v = fderiv ℝ G (Lq y.2.q + aq) (Lq v) := by
        rw [hqfun, fderiv_affine_comp_apply G Lq aq y.2.q v hGq]
      _ = -fderiv ℝ G W (0, GKEK.Phase.mk v 0) := by
        rw [hqPoint, hLq, hdir, map_neg]
      _ = -fderiv ℝ qG W.2.q v := by
        rw [qSlice_fderiv_eq G W v hGdiff]
  have hgradQ : GKEK.gradQ K y = -GKEK.gradQ G W := by
    change gradient qK y.2.q = -gradient qG W.2.q
    ext i
    change gradient qK y.2.q i = -(gradient qG W.2.q i)
    rw [gradient_coordinate_eq_fderiv, gradient_coordinate_eq_fderiv, hqderiv]
  let Lp : GKEK.Pos d →L[ℝ] (ℝ × GKEK.Phase d) :=
    phaseIntoSpaceTime
      (phasePairLinear (-(τ • ContinuousLinearMap.id ℝ (GKEK.Pos d)))
        (-ContinuousLinearMap.id ℝ (GKEK.Pos d)))
  let ap : ℝ × GKEK.Phase d := (τ, GKEK.Phase.mk (z.2.q - y.2.q) z.2.p)
  have hτeq : τ = z.1 - y.1 := rfl
  have hpMap (p : GKEK.Pos d) :
      sourceMap z (y.1, GKEK.Phase.mk y.2.q p) = Lp p + ap := by
    simpa [Lp, ap] using sourceMap_p_affine z y τ hτeq p
  have hpPoint : Lp y.2.p + ap = W := by
    rw [← hpMap]
    simp [sourceMap, W, τ, phase_mk_qp]
  have hLp (v : GKEK.Pos d) :
      Lp v = (0, GKEK.Phase.mk (-(τ • v)) (-v)) := by
    simp [Lp, phaseIntoSpaceTime_apply, phasePairLinear_apply]
  let pK : GKEK.Pos d → ℝ := fun p => K (y.1, GKEK.Phase.mk y.2.q p)
  let pG : GKEK.Pos d → ℝ := fun p => G (W.1, GKEK.Phase.mk W.2.q p)
  have hpFun : pK = fun p => G (Lp p + ap) := by
    funext p
    change G (sourceMap z (y.1, GKEK.Phase.mk y.2.q p)) = G (Lp p + ap)
    rw [hpMap]
  have hGp : DifferentiableAt ℝ G (Lp y.2.p + ap) := by
    simpa [hpPoint] using hGdiff
  have hGAtP : ContDiffAt ℝ 2 G (Lp y.2.p + ap) := by
    simpa [hpPoint] using hG
  have hdirP (v : GKEK.Pos d) :
      ((0 : ℝ), GKEK.Phase.mk (τ • v) v) =
        τ • ((0 : ℝ), GKEK.Phase.mk v 0) + ((0 : ℝ), GKEK.Phase.mk 0 v) := by
    apply Prod.ext
    · simp
    · change GKEK.Phase.mk (τ • v) v =
        τ • GKEK.Phase.mk v 0 + GKEK.Phase.mk 0 v
      rw [← phase_mk_smul, ← phase_mk_add]
      simp
  have hLpNeg (v : GKEK.Pos d) :
      Lp v = -(0, GKEK.Phase.mk (τ • v) v) := by
    rw [hLp]
    apply Prod.ext
    · simp
    · exact phase_mk_neg (τ • v) v
  have hpderiv (v : GKEK.Pos d) : fderiv ℝ pK y.2.p v =
      -(τ • fderiv ℝ qG W.2.q v + fderiv ℝ pG W.2.p v) := by
    calc
      fderiv ℝ pK y.2.p v = fderiv ℝ G (Lp y.2.p + ap) (Lp v) := by
        rw [hpFun, fderiv_affine_comp_apply G Lp ap y.2.p v hGp]
      _ = -fderiv ℝ G W (0, GKEK.Phase.mk (τ • v) v) := by
        rw [hpPoint, hLpNeg, map_neg]
      _ = -(τ • fderiv ℝ qG W.2.q v + fderiv ℝ pG W.2.p v) := by
        rw [hdirP, map_add, map_smul, qSlice_fderiv_eq G W v hGdiff,
          pSlice_fderiv_eq G W v hGdiff]
  have hcoordQ (i : Fin d) :
      (τ • gradient qG W.2.q) i =
        τ • fderiv ℝ qG W.2.q (EuclideanSpace.single i 1) := by
    change τ • gradient qG W.2.q i = _
    rw [gradient_coordinate_eq_fderiv]
  have hcoordP (i : Fin d) :
      gradient pG W.2.p i = fderiv ℝ pG W.2.p (EuclideanSpace.single i 1) :=
    gradient_coordinate_eq_fderiv pG W.2.p i
  have hgradP : GKEK.gradP K y = -((τ • GKEK.gradQ G W) + GKEK.gradP G W) := by
    change gradient pK y.2.p = -((τ • gradient qG W.2.q) + gradient pG W.2.p)
    ext i
    change gradient pK y.2.p i =
      -((τ • gradient qG W.2.q) i + gradient pG W.2.p i)
    rw [gradient_coordinate_eq_fderiv, hpderiv, hcoordQ, hcoordP]
  have hpSlice : (fun p : GKEK.Pos d => K (y.1, GKEK.Phase.mk y.2.q p)) =
      fun p => G (Lp p + ap) := hpFun
  let b : OrthonormalBasis (Fin d) ℝ (GKEK.Pos d) := EuclideanSpace.basisFun (Fin d) ℝ
  have hb (i : Fin d) : b i = EuclideanSpace.single i (1 : ℝ) := by
    simp [b, EuclideanSpace.basisFun_apply]
  have hLap : GKEK.lapP K y =
      ∑ i : Fin d, fderiv ℝ
        (fun u : ℝ × GKEK.Phase d =>
          fderiv ℝ G u
            (0, GKEK.Phase.mk (τ • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ))))
        W
        (0, GKEK.Phase.mk (τ • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))) := by
    unfold GKEK.lapP
    change Δ (fun p : GKEK.Pos d => K (y.1, GKEK.Phase.mk y.2.q p)) y.2.p = _
    rw [hpSlice]
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (f := fun p : GKEK.Pos d => G (Lp p + ap)) b]
    apply Finset.sum_congr rfl
    intro i hi
    have hsecond := iteratedFDeriv_affine_apply_at G Lp ap y.2.p (b i) (b i) hGAtP
    have hLi : Lp (b i) =
        -(0, GKEK.Phase.mk (τ • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))) := by
      rw [hLp, hb]
      apply Prod.ext
      · simp
      · exact phase_mk_neg (τ • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))
    rw [hsecond, hpPoint, hLi, iteratedFDeriv_neg_neg]
    rw [← directional_second_as_iterated_at G W _ hG]
  have hback : GKEK.dT G W -
      ∑ i : Fin d, fderiv ℝ
        (fun u : ℝ × GKEK.Phase d =>
          fderiv ℝ G u
            (0, GKEK.Phase.mk (W.1 • EuclideanSpace.single i (1 : ℝ))
              (EuclideanSpace.single i (1 : ℝ))))
        W
        (0, GKEK.Phase.mk (W.1 • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i (1 : ℝ))) = 0 := by
    have hzW : (τ, GKEK.Phase.mk W.2.q W.2.p) = W := by
      apply Prod.ext
      · rfl
      · exact phase_mk_qp W.2
    simpa [G, hzW] using hker.2.2
  constructor
  · change ContDiffAt ℝ 2 G W
    exact hG
  constructor
  · change ContDiffAt ℝ 2 K y
    exact hK
  constructor
  · change fderiv ℝ K y eT =
        -fderiv ℝ G W eT + inner ℝ y.2.p (GKEK.gradQ G W)
    exact htime
  constructor
  · change GKEK.gradQ K y = -GKEK.gradQ G W
    exact hgradQ
  constructor
  · change GKEK.gradP K y = -((τ • GKEK.gradQ G W) + GKEK.gradP G W)
    exact hgradP
  · change -fderiv ℝ K y eT - inner ℝ y.2.p (GKEK.gradQ K y) -
        GKEK.lapP K y = 0
    rw [htime, hgradQ, hLap]
    simp only [inner_neg_right]
    rw [← dT_eq_fderiv_time G W hGdiff]
    linear_combination hback

end GKEK.Internal.Regularity
