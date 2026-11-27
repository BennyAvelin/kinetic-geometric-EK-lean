/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Frozen.Defs.dT
public import GeometricKineticEK.Frozen.Defs.gradQ
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.lapP
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Smoothness and support of thermal test derivatives
-/

@[expose] public section

open Set
open scoped ContDiff ENNReal Laplacian

namespace GKEK.Internal.Wells

private theorem thermal_gradient_coord {d : ℕ} (f : GKEK.Pos d → ℝ) (x : GKEK.Pos d)
    (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem thermal_phase_mk_eq {d : ℕ} (z : GKEK.Phase d) :
    GKEK.Phase.mk z.q z.p = z := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;>
    simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
      WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]

private theorem thermal_test_time_derivative_smooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.dT φ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => φ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hφ.comp
    exact (contDiff_snd.prodMk (by fun_prop))
  have htime : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) := by
    exact hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : GKEK.dT φ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem thermal_test_position_gradient_smooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradQ φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hp : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.p) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).2)
    exact WithLp.contDiff_ofLp.snd
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zq : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zq.2, zq.1.2.p)) := by
    have hleft : ContDiff ℝ ∞
        (fun zq : (ℝ × GKEK.Phase d) × GKEK.Pos d => zq.2) := by
      fun_prop
    have hright : ContDiff ℝ ∞
        (fun zq : (ℝ × GKEK.Phase d) × GKEK.Pos d => zq.1.2.p) := by
      exact hp.comp (by fun_prop)
    exact hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun zq : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk zq.2 zq.1.2.p) := by
    change ContDiff ℝ ∞ (fun zq : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zq.2, zq.1.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zq : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zq.1.1, GKEK.Phase.mk zq.2 zq.1.2.p)) := by
    have ht : ContDiff ℝ ∞ (fun zq : (ℝ × GKEK.Phase d) × GKEK.Pos d => zq.1.1) := by
      fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.q (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply (by fun_prop) contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.q (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradQ φ z i) := by
    funext z
    exact thermal_gradient_coord (f z) z.2.q i
  rw [← hcoord]
  exact hpartial i

private theorem thermal_test_momentum_gradient_smooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ :=
    fun z p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.p) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).2)
    exact WithLp.contDiff_ofLp.snd
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) := by
    exact (hq.comp (by fun_prop)).prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by
      fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply (by fun_prop) contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact thermal_gradient_coord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

private theorem thermal_test_laplacian_smooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.lapP φ) := by
  let F : ((ℝ × GKEK.Phase d) × GKEK.Pos d) → GKEK.Pos d → ℝ :=
    fun zp p => φ (zp.1.1, GKEK.Phase.mk zp.1.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zpp : ((ℝ × GKEK.Phase d) × GKEK.Pos d) × GKEK.Pos d =>
        (zpp.1.1.2.q, zpp.2)) := by
    have hleft : ContDiff ℝ ∞
        (fun zpp : ((ℝ × GKEK.Phase d) × GKEK.Pos d) × GKEK.Pos d =>
          zpp.1.1.2.q) := by
      exact hq.comp (by fun_prop)
    have hright : ContDiff ℝ ∞
        (fun zpp : ((ℝ × GKEK.Phase d) × GKEK.Pos d) × GKEK.Pos d => zpp.2) := by
      fun_prop
    exact hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun zpp : ((ℝ × GKEK.Phase d) × GKEK.Pos d) × GKEK.Pos d =>
        GKEK.Phase.mk zpp.1.1.2.q zpp.2) := by
    change ContDiff ℝ ∞ (fun zpp : ((ℝ × GKEK.Phase d) × GKEK.Pos d) × GKEK.Pos d =>
      WithLp.toLp 2 (zpp.1.1.2.q, zpp.2))
    exact WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞) (p := 2) |>.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zpp : ((ℝ × GKEK.Phase d) × GKEK.Pos d) × GKEK.Pos d =>
        (zpp.1.1.1, GKEK.Phase.mk zpp.1.1.2.q zpp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zpp : ((ℝ × GKEK.Phase d) × GKEK.Pos d) × GKEK.Pos d => zpp.1.1.1) := by
      fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hφ.comp hslice
  have hpartial (v : GKEK.Pos d) : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => fderiv ℝ (F zp) zp.2 v) := by
    exact hjoint.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have hsecond (v : GKEK.Pos d) : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        fderiv ℝ (F zp) zp.2 v) (z, z.2.p) ((0 : ℝ × GKEK.Phase d), v)) := by
    have hfd := (hpartial v).fderiv_right (m := ∞) (by simp)
    have hfixed : ContDiff ℝ ∞ (fun _ : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        ((0 : ℝ × GKEK.Phase d), v)) := contDiff_const
    have hsecond' : ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        fderiv ℝ (fun w : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
          fderiv ℝ (F w) w.2 v) zp ((0 : ℝ × GKEK.Phase d), v)) := hfd.clm_apply hfixed
    have hpz : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
      exact WithLp.contDiff_ofLp.snd.comp contDiff_snd
    have hdiag : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (z, z.2.p)) :=
      contDiff_id.prodMk hpz
    exact hsecond'.comp hdiag
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      ∑ i : Fin d, fderiv ℝ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        fderiv ℝ (F zp) zp.2 ((EuclideanSpace.basisFun (Fin d) ℝ) i))
        (z, z.2.p) ((0 : ℝ × GKEK.Phase d), (EuclideanSpace.basisFun (Fin d) ℝ) i)) :=
    ContDiff.sum fun i _ => hsecond ((EuclideanSpace.basisFun (Fin d) ℝ) i)
  have hvalue : GKEK.lapP φ = fun z =>
      ∑ i : Fin d, fderiv ℝ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        fderiv ℝ (F zp) zp.2 ((EuclideanSpace.basisFun (Fin d) ℝ) i))
        (z, z.2.p) ((0 : ℝ × GKEK.Phase d), (EuclideanSpace.basisFun (Fin d) ℝ) i) := by
    funext z
    change Laplacian.laplacian (fun p : GKEK.Pos d =>
      φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = _
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [EuclideanSpace.basisFun_apply]
    · apply Finset.sum_congr rfl
      intro i hi
      have hfun : (fun p : GKEK.Pos d =>
          fderiv ℝ (fun p' : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p')) p
            (EuclideanSpace.single i 1)) = fun p =>
          (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
            fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1)) (z, p) := by
        rfl
      rw [hfun]
      have hcurve : DifferentiableAt ℝ (fun p : GKEK.Pos d => (z, p)) z.2.p := by
        fun_prop
      have hhdiff : DifferentiableAt ℝ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
          fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1)) (z, z.2.p) :=
        by
          simpa only [EuclideanSpace.basisFun_apply] using
            (hpartial ((EuclideanSpace.basisFun (Fin d) ℝ) i)).differentiable
              (by simp) (z, z.2.p)
      change fderiv ℝ
        ((fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
          fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1)) ∘
          (fun p : GKEK.Pos d => (z, p))) z.2.p (EuclideanSpace.single i 1) = _
      rw [fderiv_comp (f := fun p : GKEK.Pos d => (z, p))
        (g := fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
          fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1))
        (x := z.2.p) hhdiff hcurve]
      have hcurveDir : fderiv ℝ (fun p : GKEK.Pos d => (z, p)) z.2.p
          (EuclideanSpace.single i 1) =
            ((0 : ℝ × GKEK.Phase d), EuclideanSpace.single i (1 : ℝ)) := by
        have hconst : DifferentiableAt ℝ (fun _ : GKEK.Pos d => z) z.2.p :=
          differentiableAt_const _
        have hid : DifferentiableAt ℝ (fun p : GKEK.Pos d => p) z.2.p :=
          differentiableAt_id
        rw [hconst.fderiv_prodMk hid]
        simp
      simp only [ContinuousLinearMap.comp_apply, hcurveDir]
    · have hslice : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
          φ (z.1, GKEK.Phase.mk z.2.q p)) := by
        exact hφ.comp (by
          have hq' : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) :=
            WithLp.contDiff_ofLp.fst
          have hp' : ContDiff ℝ ∞ (fun p : GKEK.Pos d =>
              GKEK.Phase.mk z.2.q p) := by
            change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
            exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
          exact contDiff_const.prodMk hp')
      exact (hslice.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z.2.p
  rw [hvalue]
  exact hsum

private theorem thermal_test_time_derivative_zero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.dT φ z = 0 := by
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  have hcont : Continuous (fun t : ℝ => (t, z.2)) := by fun_prop
  have hslice : z.1 ∉ tsupport f := by
    intro ht
    have hpre := tsupport_comp_subset_preimage (f := fun t : ℝ => (t, z.2)) φ hcont ht
    exact hz (by simpa [f] using hpre)
  have hfd : fderiv ℝ f z.1 = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change deriv f z.1 = 0
  rw [← fderiv_apply_one_eq_deriv, hfd]
  simp

private theorem thermal_test_position_gradient_zero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradQ φ z = 0 := by
  let f : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hcont : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q : GKEK.Pos d => WithLp.toLp 2 (q, z.2.p))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp
        (contDiff_id.prodMk contDiff_const)
    exact (contDiff_const.prodMk hphase).continuous
  have hslice : z.2.q ∉ tsupport f := by
    intro hq
    have hpre := tsupport_comp_subset_preimage
      (f := fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) φ hcont hq
    exact hz (by simpa [f, thermal_phase_mk_eq z.2] using hpre)
  have hfd : fderiv ℝ f z.2.q = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change gradient f z.2.q = 0
  simp [gradient, hfd]

private theorem thermal_test_momentum_gradient_zero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hcont : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp
        (contDiff_const.prodMk contDiff_id)
    exact (contDiff_const.prodMk hphase).continuous
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpre := tsupport_comp_subset_preimage
      (f := fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) φ hcont hp
    exact hz (by simpa [f, thermal_phase_mk_eq z.2] using hpre)
  have hfd : fderiv ℝ f z.2.p = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change gradient f z.2.p = 0
  simp [gradient, hfd]

private theorem thermal_test_laplacian_zero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.lapP φ z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hcont : Continuous (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp
        (contDiff_const.prodMk contDiff_id)
    exact (contDiff_const.prodMk hphase).continuous
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpre := tsupport_comp_subset_preimage
      (f := fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) φ hcont hp
    exact hz (by simpa [f, thermal_phase_mk_eq z.2] using hpre)
  change Laplacian.laplacian f z.2.p = 0
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  exact hslice (TauCeti.tsupport_laplacian_subset f hs)

private theorem thermal_test_tsupport_of_zero_outside {E : Type*}
    [TopologicalSpace E] [T2Space E] {V : Type*} [Zero V]
    {f : E → ℝ} {g : E → V}
    (hzero : ∀ x, x ∉ tsupport f → g x = 0) : tsupport g ⊆ tsupport f := by
  change closure (Function.support g) ⊆ tsupport f
  apply closure_minimal
  · intro x hx
    by_contra hxf
    have hg0 := hzero x hxf
    have hne : g x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne hg0
  · exact isClosed_tsupport (f := f)

/-- **A step in the proof of equation (eq:thermal-rescaled)**. Smooth compact tests retain smooth
derivatives under the frozen time, position, and momentum operators, and each derivative is
supported in the test's topological support. -/
theorem thermal_test_derivatives {d : ℕ} (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) :
    (ContDiff ℝ ∞ (GKEK.dT φ) ∧ tsupport (GKEK.dT φ) ⊆ tsupport φ) ∧
    (ContDiff ℝ ∞ (GKEK.gradQ φ) ∧ tsupport (GKEK.gradQ φ) ⊆ tsupport φ) ∧
    (ContDiff ℝ ∞ (GKEK.gradP φ) ∧ tsupport (GKEK.gradP φ) ⊆ tsupport φ) ∧
    (Continuous (GKEK.lapP φ) ∧ tsupport (GKEK.lapP φ) ⊆ tsupport φ) := by
  refine ⟨⟨thermal_test_time_derivative_smooth φ hφ, ?_⟩,
    ⟨thermal_test_position_gradient_smooth φ hφ, ?_⟩,
    ⟨thermal_test_momentum_gradient_smooth φ hφ, ?_⟩,
    ⟨(thermal_test_laplacian_smooth φ hφ).continuous, ?_⟩⟩
  · exact thermal_test_tsupport_of_zero_outside (E := ℝ × GKEK.Phase d)
      (f := φ) (g := GKEK.dT φ)
      (fun z hz => thermal_test_time_derivative_zero φ z hz)
  · exact thermal_test_tsupport_of_zero_outside (E := ℝ × GKEK.Phase d)
      (f := φ) (g := GKEK.gradQ φ)
      (fun z hz => thermal_test_position_gradient_zero φ z hz)
  · exact thermal_test_tsupport_of_zero_outside (E := ℝ × GKEK.Phase d)
      (f := φ) (g := GKEK.gradP φ)
      (fun z hz => thermal_test_momentum_gradient_zero φ z hz)
  · exact thermal_test_tsupport_of_zero_outside (E := ℝ × GKEK.Phase d)
      (f := φ) (g := GKEK.lapP φ)
      (fun z hz => thermal_test_laplacian_zero φ z hz)

end GKEK.Internal.Wells

end
