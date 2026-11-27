/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqCore
public import GeometricKineticEK.Helper.Cauchy.LcLemLionsExistenceExponentialShift

/-!
# Variational bounds for Lions' finite-strip construction
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem lionsVariationalGibbsDensityContinuous {d : ℕ} (U : Pos d → ℝ)
    (ε : ℝ) (hLip : LocallyLipschitz U) : Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (Pos d) (Pos d))
  have hp : Continuous (fun x : Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hkin : Continuous (fun x : Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2) := hUq.add hkin
  have houter : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact houter.comp hham

-- The smooth family of time slices has a jointly smooth derivative.
private theorem lionsVariationalDTCts {d : ℕ} (φ : ℝ × Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) : Continuous (GKEK.dT φ) := by
  let f : (ℝ × Phase d) → ℝ → ℝ := fun z t => φ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hφ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) := by
    exact hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : GKEK.dT φ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime.continuous

private theorem lionsVariationalPhaseMkSelf {d : ℕ} (z : Phase d) :
    Phase.mk z.q z.p = z := by
  apply (WithLp.equiv 2 (Pos d × Pos d)).injective
  apply Prod.ext <;>
    simp [Phase.mk, Phase.q, Phase.p, WithLp.equiv_apply,
      WithLp.ofLp_fst, WithLp.ofLp_snd]

private theorem lionsVariationalGradientCoord {d : ℕ} (f : Pos d → ℝ)
    (x : Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem lionsVariationalGradPSmooth {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradP φ) := by
  let f : (ℝ × Phase d) → Pos d → ℝ :=
    fun z p => φ (z.1, Phase.mk z.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (fun z : Phase d => z.p) := by
    change ContDiff ℝ ∞ (fun z : Phase d => (WithLp.ofLp z).2)
    exact WithLp.contDiff_ofLp.snd
  have hmomentum : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) :=
    hp.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × Phase d) × Pos d => (zp.1.2.q, zp.2)) := by
    have hleft : ContDiff ℝ ∞
        (fun zp : (ℝ × Phase d) × Pos d => zp.1.2.q) := hq.comp (by fun_prop)
    have hright : ContDiff ℝ ∞
        (fun zp : (ℝ × Phase d) × Pos d => zp.2) := by fun_prop
    exact hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × Phase d) × Pos d => Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × Phase d) × Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × Phase d) × Pos d => (zp.1.1, Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × Phase d) × Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hmomentum contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact lionsVariationalGradientCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

private theorem lionsVariationalGradPZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  let f : Pos d → ℝ := fun p => φ (z.1, Phase.mk z.2.q p)
  have hcont : Continuous (fun p : Pos d =>
      (z.1, Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp
        (contDiff_const.prodMk contDiff_id)
    exact (contDiff_const.prodMk hphase).continuous
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpre := tsupport_comp_subset_preimage
      (f := fun p : Pos d => (z.1, Phase.mk z.2.q p)) φ hcont hp
    exact hz (by simpa [f, lionsVariationalPhaseMkSelf z.2] using hpre)
  have hfd : fderiv ℝ f z.2.p = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change gradient f z.2.p = 0
  simp [gradient, hfd]

private theorem lionsVariationalGradPCompact {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (GKEK.gradP φ) := by
  have hsupport : tsupport (GKEK.gradP φ) ⊆ tsupport φ := by
    change closure (Function.support (GKEK.gradP φ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hzero := lionsVariationalGradPZero φ z hnot
    have hne : GKEK.gradP φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact hφ.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradP φ)) hsupport

private theorem lionsVariationalGradQSmooth {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.gradQ φ) := by
  let f : (ℝ × Phase d) → Pos d → ℝ :=
    fun z q => φ (z.1, Phase.mk q z.2.p)
  have hq : ContDiff ℝ ∞ (fun z : Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hp : ContDiff ℝ ∞ (fun z : Phase d => z.p) := by
    change ContDiff ℝ ∞ (fun z : Phase d => (WithLp.ofLp z).2)
    exact WithLp.contDiff_ofLp.snd
  have hposition : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.q) :=
    hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × Phase d) × Pos d => (zp.2, zp.1.2.p)) := by
    exact (by fun_prop : ContDiff ℝ ∞ (fun zp : (ℝ × Phase d) × Pos d => zp.2)).prodMk
      ((hp.comp (by fun_prop)))
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × Phase d) × Pos d => Phase.mk zp.2 zp.1.2.p) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × Phase d) × Pos d =>
      WithLp.toLp 2 (zp.2, zp.1.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × Phase d) × Pos d => (zp.1.1, Phase.mk zp.2 zp.1.2.p)) := by
    have ht : ContDiff ℝ ∞ (fun zp : (ℝ × Phase d) × Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × Phase d =>
        fderiv ℝ (f z) z.2.q (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hposition contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.2.q (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradQ φ z i) := by
    funext z
    exact lionsVariationalGradientCoord (f z) z.2.q i
  rw [← hcoord]
  exact hpartial i

private theorem lionsVariationalGradQZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradQ φ z = 0 := by
  let f : Pos d → ℝ := fun q => φ (z.1, Phase.mk q z.2.p)
  have hcont : Continuous (fun q : Pos d => (z.1, Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q : Pos d => WithLp.toLp 2 (q, z.2.p))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp
        (contDiff_id.prodMk contDiff_const)
    exact (contDiff_const.prodMk hphase).continuous
  have hslice : z.2.q ∉ tsupport f := by
    intro hq
    have hpre := tsupport_comp_subset_preimage
      (f := fun q : Pos d => (z.1, Phase.mk q z.2.p)) φ hcont hq
    exact hz (by simpa [f, lionsVariationalPhaseMkSelf z.2] using hpre)
  have hfd : fderiv ℝ f z.2.q = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change gradient f z.2.q = 0
  simp [gradient, hfd]

private theorem lionsVariationalGradQCompact {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (GKEK.gradQ φ) := by
  have hsupport : tsupport (GKEK.gradQ φ) ⊆ tsupport φ := by
    change closure (Function.support (GKEK.gradQ φ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hzero := lionsVariationalGradQZero φ z hnot
    have hne : GKEK.gradQ φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact hφ.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradQ φ)) hsupport

private theorem lionsVariationalDTZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport φ) : GKEK.dT φ z = 0 := by
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  have hcont : Continuous (fun t : ℝ => (t, z.2)) := continuous_id.prodMk continuous_const
  have hslice : z.1 ∉ tsupport f := by
    intro ht
    have hpre := tsupport_comp_subset_preimage (f := fun t : ℝ => (t, z.2)) φ hcont ht
    exact hz (by simpa [f] using hpre)
  change deriv f z.1 = 0
  exact deriv_of_notMem_tsupport hslice

private theorem lionsVariationalDTCompact {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (GKEK.dT φ) := by
  have hsupport : tsupport (GKEK.dT φ) ⊆ tsupport φ := by
    change closure (Function.support (GKEK.dT φ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hzero := lionsVariationalDTZero φ z hnot
    have hne : GKEK.dT φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact hφ.of_isClosed_subset (isClosed_tsupport (f := GKEK.dT φ)) hsupport

private theorem lionsVariationalSpacetimePartialEqGradP {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (i : Fin d) (z : ℝ × Phase d) :
    GKEK.spacetimeMomentumPartial φ i z = GKEK.gradP φ z i := by
  unfold GKEK.spacetimeMomentumPartial GKEK.gradP
  exact lionsVariationalGradientCoord
    (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p i

private theorem lionsVariationalSpacetimePartialContDiff {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
  let f : (ℝ × Phase d) → Pos d → ℝ := fun z p =>
    φ (z.1, Phase.mk z.2.q p)
  have hq' : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => z.1.2.q) := by
    have hq : ContDiff ℝ ∞ (fun z : Phase d => z.q) := by
      change ContDiff ℝ ∞ (fun z : Phase d => (WithLp.ofLp z).1)
      exact WithLp.contDiff_ofLp.fst
    exact hq.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.2.q, z.2)) :=
    hq'.prodMk (by fun_prop)
  have hphase : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => Phase.mk z.1.2.q z.2) := by
    change ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => WithLp.toLp 2 (z.1.2.q, z.2))
    exact WithLp.contDiff_toLp.comp hpair
  have ht : ContDiff ℝ ∞ (fun z : (ℝ × Phase d) × Pos d => z.1.1) := by
    fun_prop
  have hmap : ContDiff ℝ ∞
      (fun z : (ℝ × Phase d) × Pos d => (z.1.1, Phase.mk z.1.2.q z.2)) :=
    ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have hp : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
    change ContDiff ℝ ∞ (fun z : ℝ × WithLp 2 (Pos d × Pos d) =>
      (WithLp.ofLp z.2).2)
    exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
  have hk : ContDiff ℝ ∞
      (fun _ : ℝ × Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
  have hpartial := hjoint.fderiv_apply hp hk (by simp)
  simpa [GKEK.spacetimeMomentumPartial, f] using hpartial

private theorem lionsVariationalSpacetimePartialZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) : GKEK.spacetimeMomentumPartial φ i z = 0 := by
  rw [lionsVariationalSpacetimePartialEqGradP]
  exact congrArg (fun v : Pos d => v i) (lionsVariationalGradPZero φ z hz)

private theorem lionsVariationalSpacetimePartialTsupport {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  change closure (Function.support fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ _
  apply closure_minimal
  · intro z hz
    by_contra hzφ
    have hzero := lionsVariationalSpacetimePartialZero φ z i hzφ
    have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  · exact isClosed_tsupport (f := φ)

private theorem lionsVariationalLapPSum {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : ℝ × Phase d) :
    GKEK.lapP φ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z := by
  let f : Pos d → ℝ := fun p => φ (z.1, Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : Pos d => (z.1, Phase.mk z.2.q p)) := by
    have hp : ContDiff ℝ ∞ (fun p : Pos d => (z.2.q, p)) :=
      contDiff_const.prodMk contDiff_id
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hp
    exact contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hφ.comp hmap
  have hsum : Δ f z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
      (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) z.2.p :=
      (contDiff_infty_iff_fderiv.mp hf).2.differentiable (by simp) z.2.p
    rw [fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  have hpartial (i : Fin d) :
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z =
      fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    unfold GKEK.spacetimeMomentumPartial
    change fderiv ℝ
        (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) = _
    rfl
  unfold GKEK.lapP
  change Δ f z.2.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hpartial i).symm

private theorem lionsVariationalLapPSmooth {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.lapP φ) := by
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) := by
    simpa using (ContDiff.sum (s := Finset.univ) (fun i hi =>
      lionsVariationalSpacetimePartialContDiff
        (fun y => GKEK.spacetimeMomentumPartial φ i y)
        (lionsVariationalSpacetimePartialContDiff φ hφ i) i))
  rw [show GKEK.lapP φ = fun z =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z from by
        funext z
        exact lionsVariationalLapPSum φ hφ z]
  exact hsum

private theorem lionsVariationalLapPZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × Phase d) (hz : z ∉ tsupport φ) : GKEK.lapP φ z = 0 := by
  rw [lionsVariationalLapPSum φ hφ z]
  apply Finset.sum_eq_zero
  intro i hi
  apply lionsVariationalSpacetimePartialZero
  intro hmem
  exact hz ((lionsVariationalSpacetimePartialTsupport φ i) hmem)

private theorem lionsVariationalLapPCompact {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (GKEK.lapP φ) := by
  have hsupport : tsupport (GKEK.lapP φ) ⊆ tsupport φ := by
    change closure (Function.support (GKEK.lapP φ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hzero := lionsVariationalLapPZero φ hφ z hnot
    have hne : GKEK.lapP φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact hφc.of_isClosed_subset (isClosed_tsupport (f := GKEK.lapP φ)) hsupport

set_option linter.style.haveILetI false in
private theorem lionsVariationalTestIntegrability {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    Integrable (fun z : ℝ × Phase d =>
      φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
    MemLp φ 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
    MemLp (fun x => φ (0, x)) 2 (GKEK.gibbs U ε) := by
  letI lionsVariationalControlTimeLocallyFinite :
      IsLocallyFiniteMeasure (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalControlGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity _)
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (lionsVariationalGibbsDensityContinuous U ε hLip)
  letI lionsVariationalControlSpaceTimeLocallyFinite :
      IsLocallyFiniteMeasure
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by infer_instance
  let J : ℝ × Phase d → ℝ := fun z =>
    φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2
  have hgradCont : Continuous (GKEK.gradP φ) :=
    (lionsVariationalGradPSmooth φ hφ.1.1).continuous
  have hJcont : Continuous J := by
    dsimp [J]
    exact (continuous_pow 2).comp (hφ.1.1.continuous) |>.add
      ((continuous_pow 2).comp (continuous_norm.comp hgradCont))
  have hJcompact : HasCompactSupport J := by
    dsimp [J]
    apply hφ.1.2.of_isClosed_subset (isClosed_tsupport (f := fun z =>
      φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2))
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hφnot : z ∉ Function.support φ := fun hm => hnot (subset_tsupport φ hm)
    have hφzero : φ z = 0 := by simpa [Function.mem_support] using hφnot
    have hgradzero := lionsVariationalGradPZero φ z hnot
    have hzero : φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2 = 0 := by
      simp [hφzero, hgradzero]
    exact (Function.mem_support.mp hz) hzero
  have hJint : Integrable J
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
    exact hJcont.integrable_of_hasCompactSupport hJcompact
  have htraceCont : Continuous (fun x : Phase d => φ (0, x)) :=
    hφ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have htraceCompact : HasCompactSupport (fun x : Phase d => φ (0, x)) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (hφ.1.2.image continuous_snd)
    intro x hx
    have hxφ : φ (0, x) ≠ 0 := by
      simpa [Function.mem_support] using hx
    exact ⟨(0, x), subset_tsupport φ (by simpa [Function.mem_support] using hxφ), rfl⟩
  exact ⟨hJint,
    hφ.1.1.continuous.memLp_of_hasCompactSupport hφ.1.2,
    htraceCont.memLp_of_hasCompactSupport htraceCompact⟩

private theorem lionsVariationalLpNormSqrt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable,
    Real.sqrt_eq_rpow]
  congr 1
  · apply integral_congr_ae
    filter_upwards [] with x
    simp [Real.norm_eq_abs]
  · norm_num

private theorem lionsVariationalLpNormSqrtNorm {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (f : α → E) (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal =
      (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
  rw [toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal (p := (2 : ℝ≥0∞))
      (by norm_num) (by simp) hf.aestronglyMeasurable]
  norm_num [ENNReal.toReal_ofNat]

private theorem lionsVariationalCauchySchwarz {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f g : α → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have hpq : (2 : ℝ).HolderConjugate 2 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hmul : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  have hnormInt : ‖∫ x, f x * g x ∂μ‖ ≤ ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    calc
      _ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [norm_mul]
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) μ := by simpa using hg
  have hholder := integral_mul_norm_le_Lp_mul_Lq hpq hf' hg'
  have hfroot := lionsVariationalLpNormSqrtNorm μ f hf
  have hgroot := lionsVariationalLpNormSqrtNorm μ g hg
  have hholder' : ∫ x, ‖f x‖ * ‖g x‖ ∂μ ≤
      (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
    calc
      _ ≤ (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) *
          (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hholder
      _ = _ := by rw [← hfroot, ← hgroot]
  rw [Real.norm_eq_abs] at hnormInt
  exact hnormInt.trans hholder'

private theorem lionsVariationalExistsNormBoundOnCompact {α β : Type*}
    [TopologicalSpace α] [T2Space α] [NormedAddCommGroup β] [NormedSpace ℝ β]
    {K : Set α} (hK : IsCompact K) (f : α → β) (hf : Continuous f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖f x‖ ≤ C := by
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_closedBall (0 : β)).mp (hK.image hf).isBounded
  refine ⟨max R 0, le_max_right _ 0, ?_⟩
  intro x hx
  have hxf : f x ∈ Metric.closedBall (0 : β) R := hR ⟨x, hx, rfl⟩
  have hdist : dist (f x) 0 ≤ R := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hxf
  calc
    ‖f x‖ = dist (f x) 0 := by rw [dist_zero_right]
    _ ≤ R := hdist
    _ ≤ max R 0 := le_max_left R 0

private theorem lionsVariationalPhaseQLipschitz {d : ℕ} :
    LipschitzWith 1 (Phase.q : Phase d → Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
    (α := Pos d) (β := Pos d) (x - y)

private theorem lionsVariationalGradientNormBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (Pos d) := Phase.q '' K
  have hQcompact : IsCompact Q := hK.image
    (LipschitzWith.continuous (lionsVariationalPhaseQLipschitz (d := d)))
  obtain ⟨δ, hδ, hQextUniv⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (Pos d) := Metric.cthickening δ Q
  have hQextCompact : IsCompact Qext := hQcompact.cthickening
  obtain ⟨C, hUlip⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hQextCompact (hLip.locallyLipschitzOn (s := Qext))
  refine ⟨C, C.2, ?_⟩
  intro x hx
  have hqx : x.q ∈ Q := ⟨x, hx, rfl⟩
  have hqInterior : x.q ∈ interior Qext := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    refine ⟨x.q, hqx, ?_⟩
    simp [hδ]
  have hUlipInterior : LipschitzOnWith C U (interior Qext) :=
    hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem lionsVariationalMeasurableGradient {d : ℕ} (U : Pos d → ℝ) :
    Measurable (fun x : Phase d => gradient U x.q) := by
  change Measurable (fun x : Phase d =>
    (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (Pos d) (Pos d)).measurable)

set_option linter.style.haveILetI false in
private theorem lionsVariationalShiftedOperatorMemLp {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (κ : Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    MemLp (fun z : ℝ × Phase d =>
      -GKEK.dT φ z - GKEK.adjOp U γ ε φ z + (κ z.2 + 1) * φ z)
      2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let C : ℝ × Phase d → ℝ := fun z =>
    -GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z) +
      γ * inner ℝ z.2.p (GKEK.gradP φ z) -
      γ * ε * GKEK.lapP φ z + φ z
  let D : ℝ × Phase d → ℝ := fun z =>
    -inner ℝ (gradient U z.2.q) (GKEK.gradP φ z)
  let K : Set (ℝ × Phase d) := tsupport φ
  let Kp : Set (Phase d) := Prod.snd '' K
  letI lionsVariationalOpTimeLocallyFinite :
      IsLocallyFiniteMeasure (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalOpGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity _)
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (lionsVariationalGibbsDensityContinuous U ε hLip)
  letI lionsVariationalOpProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    infer_instance
  have hφc : HasCompactSupport φ := hφ.1.2
  have hKcompact : IsCompact K := hφc.isCompact
  have hKpcompact : IsCompact Kp := hKcompact.image continuous_snd
  have hgradpcont : Continuous (GKEK.gradP φ) :=
    (lionsVariationalGradPSmooth φ hφ.1.1).continuous
  have hgradqcont : Continuous (GKEK.gradQ φ) :=
    (lionsVariationalGradQSmooth φ hφ.1.1).continuous
  have hlapcont : Continuous (GKEK.lapP φ) :=
    (lionsVariationalLapPSmooth φ hφ.1.1).continuous
  have hdtcont : Continuous (GKEK.dT φ) := lionsVariationalDTCts φ hφ.1.1
  have hpcont : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    exact (WithLp.contDiff_ofLp.snd.comp
      (by fun_prop : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2))).continuous
  have hInnerQ : Continuous (fun z : ℝ × Phase d =>
      inner ℝ z.2.p (GKEK.gradQ φ z)) :=
    continuous_inner.comp (hpcont.prodMk hgradqcont)
  have hInnerP : Continuous (fun z : ℝ × Phase d =>
      inner ℝ z.2.p (GKEK.gradP φ z)) :=
    continuous_inner.comp (hpcont.prodMk hgradpcont)
  have hγcont : Continuous (fun _ : ℝ × Phase d => γ) := continuous_const
  have hγεcont : Continuous (fun _ : ℝ × Phase d => γ * ε) := continuous_const
  have hCcont : Continuous C := by
    change Continuous (fun z : ℝ × Phase d =>
      -GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z) +
        γ * inner ℝ z.2.p (GKEK.gradP φ z) -
        (γ * ε) * GKEK.lapP φ z + φ z)
    exact hdtcont.neg.add hInnerQ |>.add (hγcont.mul hInnerP)
      |>.sub (hγεcont.mul hlapcont) |>.add hφ.1.1.continuous
  have hCzero (z : ℝ × Phase d) (hz : z ∉ K) : C z = 0 := by
    have hφzero : φ z = 0 := by
      have hzsupport : z ∉ Function.support φ := fun hm => hz (subset_tsupport φ hm)
      simpa [Function.mem_support] using hzsupport
    simp [C, lionsVariationalDTZero φ z hz, lionsVariationalGradQZero φ z hz,
      lionsVariationalGradPZero φ z hz, lionsVariationalLapPZero φ hφ.1.1 z hz,
      hφzero]
  have hCcompact : HasCompactSupport C := by
    have hsupp : tsupport C ⊆ K := by
      apply closure_minimal _ hKcompact.isClosed
      intro z hz
      by_contra hnot
      have hne : C z ≠ 0 := by simpa [Function.mem_support] using hz
      exact hne (hCzero z hnot)
    exact hφc.of_isClosed_subset (isClosed_tsupport (f := C)) hsupp
  have hCMem : MemLp C 2 μ := hCcont.memLp_of_hasCompactSupport hCcompact
  have hDmeas : Measurable D := by
    dsimp [D]
    exact (((lionsVariationalMeasurableGradient U).comp measurable_snd).inner
      hgradpcont.measurable).neg
  have hDzero (z : ℝ × Phase d) (hz : z ∉ K) : D z = 0 := by
    simp [D, lionsVariationalGradPZero φ z hz]
  have hDcompact : HasCompactSupport D := by
    have hsupp : tsupport D ⊆ K := by
      apply closure_minimal _ hKcompact.isClosed
      intro z hz
      by_contra hnot
      have hne : D z ≠ 0 := by simpa [Function.mem_support] using hz
      exact hne (hDzero z hnot)
    exact hφc.of_isClosed_subset (isClosed_tsupport (f := D)) hsupp
  obtain ⟨Cu, hCu, hUbound⟩ :=
    lionsVariationalGradientNormBoundOnCompact U hLip hKpcompact
  obtain ⟨Cp, hCp, hpbound⟩ :=
    lionsVariationalExistsNormBoundOnCompact hKcompact (GKEK.gradP φ) hgradpcont
  have hDbound : ∀ z, ‖D z‖ ≤ Cu * Cp := by
    intro z
    by_cases hz : z ∈ K
    · have hU := hUbound z.2 ⟨z, hz, rfl⟩
      have hp := hpbound z hz
      calc
        ‖D z‖ = ‖inner ℝ (gradient U z.2.q) (GKEK.gradP φ z)‖ := by
          simp [D]
        _ ≤ ‖gradient U z.2.q‖ * ‖GKEK.gradP φ z‖ := norm_inner_le_norm _ _
        _ ≤ Cu * Cp := mul_le_mul hU hp (norm_nonneg _) hCu
    · simp [D, lionsVariationalGradPZero φ z hz]
      positivity
  have hDMem : MemLp D 2 μ := by
    apply hDcompact.memLp_of_bound hDmeas.aestronglyMeasurable (Cu * Cp)
    exact Filter.Eventually.of_forall fun z => hDbound z
  have hφMem := (lionsVariationalTestIntegrability U ε T hLip φ hφ).2.1
  let ν : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  letI lionsVariationalOpTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI lionsVariationalOpVolumeSFinite : SFinite (volume : Measure (Phase d)) := by
    infer_instance
  have hκvol : MemLp κ ⊤ (volume : Measure (Phase d)) := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ
  have hκtime : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ ν := by
    simpa [ν] using hκvol.comp_snd (volume.restrict (Ioo 0 T))
  have hGibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (Phase d)) := by
    change (volume.withDensity _) ≪ volume
    exact withDensity_absolutelyContinuous _ _
  have hμAC : μ ≪ ν := by
    exact Measure.AbsolutelyContinuous.rfl.prod hGibbsAC
  have hκμAES : AEStronglyMeasurable
      (fun z : ℝ × Phase d => κ z.2) μ :=
    hκtime.aestronglyMeasurable.mono_ac hμAC
  have hκtimeEss : eLpNormEssSup
      (fun z : ℝ × Phase d => κ z.2) ν < ⊤ := by
    rw [← eLpNorm_exponent_top hκtime.aestronglyMeasurable]
    exact hκtime.eLpNorm_lt_top
  have hκμEss : eLpNormEssSup
      (fun z : ℝ × Phase d => κ z.2) μ < ⊤ :=
    (eLpNormEssSup_mono_measure _ hμAC).trans_lt hκtimeEss
  have hκμ : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μ := by
    rw [memLp_iff, eLpNorm_exponent_top hκμAES]
    exact hκμEss
  have hκφMem : MemLp (fun z : ℝ × Phase d => κ z.2 * φ z) 2 μ :=
    hκμ.mul hφMem
  have hsum : MemLp (C + D + (fun z => κ z.2 * φ z)) 2 μ :=
    (hCMem.add hDMem).add hκφMem
  have heq : (fun z : ℝ × Phase d =>
      -GKEK.dT φ z - GKEK.adjOp U γ ε φ z + (κ z.2 + 1) * φ z) =
      C + D + (fun z => κ z.2 * φ z) := by
    funext z
    simp [C, D, GKEK.adjOp, inner_sub_left, inner_smul_left]
    ring
  rw [heq]
  exact hsum

set_option linter.style.haveILetI false in
private theorem lionsVariationalOperatorContinuity {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (κ : Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    ∃ Cφ : ℝ, 0 ≤ Cφ ∧
      ∀ h : ℝ × Phase d → ℝ,
        MemLp h 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) →
        |∫ t in Ioo 0 T, ∫ x,
          h (t, x) * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
            + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume| ≤
          Cφ * (eLpNorm h 2
            ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let A : ℝ × Phase d → ℝ := fun z =>
    -GKEK.dT φ z - GKEK.adjOp U γ ε φ z + (κ z.2 + 1) * φ z
  letI lionsVariationalContTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI lionsVariationalContGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  have hAMem : MemLp A 2 μ := by
    simpa [A, μ] using lionsVariationalShiftedOperatorMemLp U γ ε T hLip κ hκ φ hφ
  refine ⟨(eLpNorm A 2 μ).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro h hh
  have hprodInt : Integrable (fun z : ℝ × Phase d => h z * A z) μ :=
    hh.integrable_mul hAMem
  have hprod : (∫ t in Ioo 0 T, ∫ x,
      h (t, x) * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
        + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume) =
      ∫ z, h z * A z ∂μ := by
    symm
    simpa [A, μ] using integral_prod
      (fun z : ℝ × Phase d => h z * A z) hprodInt
  rw [hprod]
  have hcs := lionsVariationalCauchySchwarz μ h A hh hAMem
  calc
    |∫ z, h z * A z ∂μ| ≤ (eLpNorm h 2 μ).toReal * (eLpNorm A 2 μ).toReal := hcs
    _ = (eLpNorm A 2 μ).toReal * (eLpNorm h 2 μ).toReal := by ring

set_option linter.style.haveILetI false in
private theorem lionsVariationalNormControl {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    (eLpNorm φ 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal ≤
      Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
        φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) +
        ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) ∧
    (eLpNorm (fun x => φ (0, x)) 2 (GKEK.gibbs U ε)).toReal ≤
      Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
        φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume) +
        ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  letI lionsVariationalNormGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  letI lionsVariationalNormTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  let A : ℝ := ∫ t in Ioo 0 T, ∫ x,
    φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume
  let B : ℝ := ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε
  obtain ⟨hJint, hφMem, htraceMem⟩ :=
    lionsVariationalTestIntegrability U ε T hLip φ hφ
  have hφSqInt : Integrable (fun z : ℝ × Phase d => φ z ^ 2) μ := by
    convert hφMem.integrable_mul hφMem using 1
    ext z
    simp [pow_two]
  have htraceSqInt : Integrable (fun x : Phase d => φ (0, x) ^ 2)
      (GKEK.gibbs U ε) := by
    convert htraceMem.integrable_mul htraceMem using 1
    ext x
    simp [pow_two]
  let J : ℝ × Phase d → ℝ := fun z => φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2
  have hJprod : ∫ z, J z ∂μ = A := by
    simpa [J, A, μ] using
      (integral_prod J hJint)
  have hφJmono : ∫ z, φ z ^ 2 ∂μ ≤ A := by
    calc
      _ ≤ ∫ z, J z ∂μ := by
        apply integral_mono_ae hφSqInt hJint
        filter_upwards [] with z
        exact le_add_of_nonneg_right (sq_nonneg _)
      _ = A := hJprod
  have hA_nonneg : 0 ≤ A := by
    rw [← hJprod]
    exact integral_nonneg fun z => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hB_nonneg : 0 ≤ B := by
    dsimp [B]
    exact integral_nonneg fun x => sq_nonneg _
  have hSqBound1 : ∫ z, φ z ^ 2 ∂μ ≤ A + B := by linarith
  have hSqBound2 : ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε ≤ A + B := by
    dsimp [B] at hB_nonneg ⊢
    linarith [hA_nonneg]
  have hnorm1 := lionsVariationalLpNormSqrt μ φ hφMem
  have hnorm2 := lionsVariationalLpNormSqrt (GKEK.gibbs U ε)
    (fun x => φ (0, x)) htraceMem
  constructor
  · rw [hnorm1]
    exact Real.sqrt_le_sqrt hSqBound1
  · rw [hnorm2]
    exact Real.sqrt_le_sqrt hSqBound2

set_option linter.style.haveILetI false in
private theorem lionsVariationalExpWeightMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) :
    MemLp (fun z : ℝ × Phase d => Real.exp (-z.1)) ⊤
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  letI lionsVariationalWeightGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  letI lionsVariationalWeightTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  have hcont : Continuous (fun z : ℝ × Phase d => Real.exp (-z.1)) := by fun_prop
  apply memLp_top_of_bound hcont.aestronglyMeasurable 1
  have hdom : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T := by
    have hmem : ∀ᵐ z ∂μ, z ∈ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (measurableSet_Ioo.prod MeasurableSet.univ)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Filter.Eventually.of_forall fun x => ⟨ht, Set.mem_univ x⟩
    filter_upwards [hmem] with z hz
    exact hz.1
  filter_upwards [hdom] with z hz
  have ht : -z.1 ≤ 0 := neg_nonpos.mpr (le_of_lt hz.1)
  calc
    ‖Real.exp (-z.1)‖ = Real.exp (-z.1) := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ 1 := by simpa using Real.exp_le_exp.mpr ht

set_option linter.style.haveILetI false in
/-- The variational bounds step in the proof of the whole-space weak existence theorem in L²: the
source pairing estimate for a fixed finite-strip test. -/
theorem lionsVariationalSourceBound {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ)
    (φ : ℝ × Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hg : MemLp g 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    |(∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
        ∂GKEK.gibbs U ε ∂volume) +
      (∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε)| ≤
      ((eLpNorm g 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal +
        (eLpNorm f 2 (GKEK.gibbs U ε)).toReal) *
        Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
          φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  letI lionsVariationalSourceGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  letI lionsVariationalSourceTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  have hweight := lionsVariationalExpWeightMemLp U ε T
  obtain ⟨_, htestMem, htraceMem⟩ :=
    lionsVariationalTestIntegrability U ε T hLip φ hφ
  have hweightBound : ∀ᵐ z ∂μ, ‖Real.exp (-z.1)‖ ≤ 1 := by
    have hmem : ∀ᵐ z ∂μ,
        z ∈ Ioo 0 T ×ˢ (Set.univ : Set (Phase d)) := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem
        (measurableSet_Ioo.prod MeasurableSet.univ)]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Filter.Eventually.of_forall fun x => ⟨ht, Set.mem_univ x⟩
    filter_upwards [hmem] with z hz
    have ht : -z.1 ≤ 0 := neg_nonpos.mpr (le_of_lt hz.1.1)
    calc
      ‖Real.exp (-z.1)‖ = Real.exp (-z.1) := by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 := by simpa using Real.exp_le_exp.mpr ht
  let w : ℝ × Phase d → ℝ := fun z => Real.exp (-z.1)
  let wg : ℝ × Phase d → ℝ := fun z => w z * g z
  have hwgMem : MemLp wg 2 μ := by
    change MemLp ((fun z : ℝ × Phase d => Real.exp (-z.1)) * g) 2 μ
    exact hweight.mul hg
  have hwgNorm : (eLpNorm wg 2 μ).toReal ≤ (eLpNorm g 2 μ).toReal := by
    exact ENNReal.toReal_mono hg.eLpNorm_ne_top
      (eLpNorm_mono_ae (f := wg) (g := g) hwgMem.aestronglyMeasurable (by
      filter_upwards [hweightBound] with z hz
      calc
        ‖wg z‖ = ‖w z‖ * ‖g z‖ := by simp [wg, norm_mul]
        _ ≤ 1 * ‖g z‖ := mul_le_mul_of_nonneg_right hz (norm_nonneg _)
        _ = ‖g z‖ := one_mul _))
  have hprodInt : Integrable (fun z : ℝ × Phase d => wg z * φ z) μ :=
    hwgMem.integrable_mul htestMem
  have hprod :
      (∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
        ∂GKEK.gibbs U ε ∂volume) =
      ∫ z, wg z * φ z ∂μ := by
    symm
    simpa [wg, w, μ, mul_assoc] using
      (integral_prod (fun z : ℝ × Phase d =>
        Real.exp (-z.1) * g z * φ z) hprodInt)
  have hctrl := lionsVariationalNormControl U ε T hLip φ hφ
  have hfirst := lionsVariationalCauchySchwarz μ wg φ hwgMem htestMem
  have hsecond := lionsVariationalCauchySchwarz (GKEK.gibbs U ε)
    f (fun x => φ (0, x)) hf htraceMem
  have hfirst' : |∫ z, wg z * φ z ∂μ| ≤
      (eLpNorm g 2 μ).toReal *
        Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
          φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
    calc
      _ ≤ (eLpNorm wg 2 μ).toReal * (eLpNorm φ 2 μ).toReal := hfirst
      _ ≤ (eLpNorm g 2 μ).toReal *
          Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
            φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume) +
            ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
        exact mul_le_mul hwgNorm hctrl.1 (by positivity) (by positivity)
  have hsecond' : |∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε| ≤
      (eLpNorm f 2 (GKEK.gibbs U ε)).toReal *
        Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
          φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
    calc
      _ ≤ (eLpNorm f 2 (GKEK.gibbs U ε)).toReal *
          (eLpNorm (fun x => φ (0, x)) 2 (GKEK.gibbs U ε)).toReal := hsecond
      _ ≤ _ := mul_le_mul_of_nonneg_left hctrl.2 (by positivity)
  calc
    _ ≤ |∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * φ (t, x)
          ∂GKEK.gibbs U ε ∂volume| +
        |∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε| := abs_add_le _ _
    _ ≤ (eLpNorm g 2 μ).toReal *
          Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
            φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume) +
            ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) +
        (eLpNorm f 2 (GKEK.gibbs U ε)).toReal *
          Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
            φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume) +
            ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
      rw [hprod]
      exact add_le_add hfirst' hsecond'
    _ = _ := by ring

set_option linter.style.haveILetI false in
/-- The variational bounds step in the proof of the whole-space weak existence theorem in L²: the
bounded killing coefficient times a finite-strip test is square-integrable in Gibbs measure. -/
theorem lionsVariationalKappaTermMemLp {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (κ : Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    MemLp (fun z : ℝ × Phase d => κ z.2 * φ z) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by
  let μ := (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν := (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  letI lionsVariationalKappaTimeFinite :
      IsFiniteMeasure (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalKappaTimeSFinite :
      SFinite (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalKappaVolumeSFinite : SFinite (volume : Measure (Phase d)) := by
    infer_instance
  have hκvol : MemLp κ ⊤ (volume : Measure (Phase d)) := by
    simpa [GKEK.EssentiallyBoundedOn] using hκ
  have hκtime : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ ν := by
    simpa [ν] using hκvol.comp_snd (volume.restrict (Ioo 0 T))
  have hGibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (Phase d)) := by
    change (volume.withDensity _) ≪ volume
    exact withDensity_absolutelyContinuous _ _
  have hμAC : μ ≪ ν := by
    exact Measure.AbsolutelyContinuous.rfl.prod hGibbsAC
  have hκμAES : AEStronglyMeasurable (fun z : ℝ × Phase d => κ z.2) μ :=
    hκtime.aestronglyMeasurable.mono_ac hμAC
  have hκtimeEss : eLpNormEssSup (fun z : ℝ × Phase d => κ z.2) ν < ⊤ := by
    rw [← eLpNorm_exponent_top hκtime.aestronglyMeasurable]
    exact hκtime.eLpNorm_lt_top
  have hκμEss : eLpNormEssSup (fun z : ℝ × Phase d => κ z.2) μ < ⊤ :=
    (eLpNormEssSup_mono_measure _ hμAC).trans_lt hκtimeEss
  have hκμ : MemLp (fun z : ℝ × Phase d => κ z.2) ⊤ μ := by
    rw [memLp_iff, eLpNorm_exponent_top hκμAES]
    exact hκμEss
  obtain ⟨_, hφMem, _⟩ := lionsVariationalTestIntegrability U ε T hLip φ hφ
  change MemLp ((fun z : ℝ × Phase d => κ z.2) * φ) 2 μ
  exact hκμ.mul hφMem

set_option linter.style.haveILetI false in
/-- The variational bounds step in the proof of the whole-space weak existence theorem in L²: the
time derivative contribution to the shifted energy identity. -/
theorem lionsVariationalTimeEnergy {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hT : 0 < T)
    (hLip : LocallyLipschitz U)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    ∫ t in Ioo 0 T, ∫ x, φ (t, x) * (-GKEK.dT φ (t, x))
        ∂GKEK.gibbs U ε ∂volume =
      (1 / 2) * ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε := by
  letI lionsVariationalTimeLocallyFinite :
      IsLocallyFiniteMeasure (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity _)
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (lionsVariationalGibbsDensityContinuous U ε hLip)
  let F : ℝ × Phase d → ℝ := fun z => φ z * (-GKEK.dT φ z)
  have hFcont : Continuous F := by
    dsimp [F]
    exact hφ.1.1.continuous.mul (lionsVariationalDTCts φ hφ.1.1).neg
  have hFcompact : HasCompactSupport F := by
    dsimp [F]
    exact hφ.1.2.mul_right
  have hFint : Integrable F ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
    hFcont.integrable_of_hasCompactSupport hFcompact
  have hswap :
      ∫ t, ∫ x, φ (t, x) * (-GKEK.dT φ (t, x)) ∂GKEK.gibbs U ε
          ∂(volume.restrict (Ioo 0 T)) =
        ∫ x, ∫ t, φ (t, x) * (-GKEK.dT φ (t, x))
          ∂(volume.restrict (Ioo 0 T)) ∂GKEK.gibbs U ε := by
    exact integral_integral_swap hFint
  have hpoint (x : Phase d) :
      ∫ t in Ioo 0 T, φ (t, x) * (-GKEK.dT φ (t, x)) ∂volume =
        (1 / 2) * φ (0, x) ^ 2 := by
    let ψ : ℝ → ℝ := fun t => φ (t, x)
    let V : ℝ → ℝ := ψ ^ 2
    have hline : ContDiff ℝ ∞ (fun t : ℝ => (t, x)) := by fun_prop
    have hψ : ContDiff ℝ ∞ ψ := by
      exact hφ.1.1.comp hline
    have hV : ContDiff ℝ ∞ V := by
      dsimp [V]
      exact hψ.pow 2
    have hVderiv (t : ℝ) :
        deriv V t = 2 * φ (t, x) * GKEK.dT φ (t, x) := by
      have hderiv : HasDerivAt ψ (GKEK.dT φ (t, x)) t := by
        have hd := (hψ.differentiable (by norm_num) t).hasDerivAt
        simpa [GKEK.dT, ψ] using hd
      have hpow := hderiv.pow 2
      change deriv (ψ ^ 2) t = _
      simpa [ψ, pow_one, Nat.reduceSub] using hpow.deriv
    have hfund :
        ∫ t in (0 : ℝ)..T, deriv V t ∂volume = V T - V 0 := by
      exact intervalIntegral.integral_deriv_eq_sub
        (fun t _ => hV.differentiable (by norm_num) t)
        ((hV.continuous_deriv (by norm_num)).intervalIntegrable 0 T)
    have hTnot : (T, x) ∉ tsupport φ := by
      intro hmem
      exact (Set.disjoint_left.mp hφ.2 hmem (by simp))
    have hTval : φ (T, x) = 0 := by
      have hnot : (T, x) ∉ Function.support φ := fun hm => hTnot (subset_tsupport φ hm)
      exact not_ne_iff.mp (by simpa [Function.mem_support] using hnot)
    have hfund' :
        ∫ t in Ioo 0 T, deriv V t ∂volume = -(φ (0, x) ^ 2) := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hfund
      calc
        _ = V T - V 0 := hfund
        _ = -(φ (0, x) ^ 2) := by simp [V, ψ, hTval, pow_two]
    have hdouble :
        2 * ∫ t in Ioo 0 T, φ (t, x) * GKEK.dT φ (t, x) ∂volume =
          -(φ (0, x) ^ 2) := by
      calc
        _ = ∫ t in Ioo 0 T, 2 * (φ (t, x) * GKEK.dT φ (t, x)) ∂volume := by
          rw [← integral_const_mul]
        _ = ∫ t in Ioo 0 T, deriv V t ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with t
          rw [hVderiv]
          ring
        _ = -(φ (0, x) ^ 2) := hfund'
    have hneg :
        ∫ t in Ioo 0 T, φ (t, x) * (-GKEK.dT φ (t, x)) ∂volume =
          -(∫ t in Ioo 0 T, φ (t, x) * GKEK.dT φ (t, x) ∂volume) := by
      have hfun : (fun t => φ (t, x) * (-GKEK.dT φ (t, x))) =
          fun t => -(φ (t, x) * GKEK.dT φ (t, x)) := by
        funext t
        ring
      rw [hfun, integral_neg]
    rw [hneg]
    nlinarith [hdouble]
  calc
    _ = ∫ x, ∫ t in Ioo 0 T,
          φ (t, x) * (-GKEK.dT φ (t, x)) ∂volume ∂GKEK.gibbs U ε := hswap
    _ = ∫ x, (1 / 2) * φ (0, x) ^ 2 ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall hpoint
    _ = (1 / 2) * ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε := by
      rw [← integral_const_mul]

set_option linter.style.haveILetI false in
private theorem lionsVariationalKappaNonnegProduct {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (κ : Phase d → ℝ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    ∀ᵐ z : ℝ × Phase d ∂
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)), 0 ≤ κ z.2 := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let ν : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d))
  let B : Set (Phase d) := {x | κ x < 0}
  let N : Set (Phase d) := toMeasurable (volume : Measure (Phase d)) B
  letI lionsVariationalKappaNonnegTimeSFinite :
      SFinite (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalKappaNonnegVolumeSFinite :
      SFinite (volume : Measure (Phase d)) := by infer_instance
  have hBnull : volume B = 0 := by
    have hbad := ae_iff.mp hκnonneg
    simpa [B, not_le] using hbad
  have hNnull : volume N = 0 := by
    dsimp [N]
    rw [measure_toMeasurable, hBnull]
  have hNout : ∀ᵐ x ∂(volume : Measure (Phase d)), x ∉ N :=
    (measure_eq_zero_iff_ae_notMem).mp hNnull
  have hrect : ∀ᵐ z ∂ν, z ∈ (Set.univ ×ˢ Nᶜ) := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (MeasurableSet.univ.prod (measurableSet_toMeasurable volume B).compl)]
    filter_upwards [] with t
    filter_upwards [hNout] with x hx
    exact ⟨Set.mem_univ _, hx⟩
  have hν : ∀ᵐ z ∂ν, z.2 ∉ N := by
    filter_upwards [hrect] with z hz
    exact hz.2
  have hGibbsAC : GKEK.gibbs U ε ≪ (volume : Measure (Phase d)) := by
    change (volume.withDensity _) ≪ volume
    exact withDensity_absolutelyContinuous _ _
  have hμAC : μ ≪ ν := by
    exact Measure.AbsolutelyContinuous.rfl.prod hGibbsAC
  have hκμ : ∀ᵐ z ∂μ, 0 ≤ κ z.2 := by
    have hν' : ∀ᵐ z ∂ν, 0 ≤ κ z.2 := by
      filter_upwards [hν] with z hz
      by_contra hneg
      have hbad : z.2 ∈ B := by simpa [B, not_le] using hneg
      exact hz (subset_toMeasurable (volume : Measure (Phase d)) B hbad)
    have hνnull : ν {z | ¬ 0 ≤ κ z.2} = 0 := ae_iff.mp hν'
    exact ae_iff.mpr (hμAC (s := {z | ¬ 0 ≤ κ z.2}) hνnull)
  simpa [μ] using hκμ

set_option linter.style.haveILetI false in
private theorem lionsVariationalShiftedEnergyIdentity {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (κ : Phase d → ℝ)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    (1 / 2) * ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε
      + γ * ε * ∫ t in Ioo 0 T, ∫ x,
          ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume
      + ∫ t in Ioo 0 T, ∫ x,
          (κ x + 1) * φ (t, x) ^ 2 ∂GKEK.gibbs U ε ∂volume =
        ∫ t in Ioo 0 T, ∫ x,
          φ (t, x) * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
            + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let A : ℝ × Phase d → ℝ := fun z =>
    -GKEK.dT φ z - GKEK.adjOp U γ ε φ z + (κ z.2 + 1) * φ z
  let Ftime : ℝ × Phase d → ℝ := fun z => φ z * (-GKEK.dT φ z)
  let Fadj : ℝ × Phase d → ℝ := fun z => φ z * (-GKEK.adjOp U γ ε φ z)
  let Fkill : ℝ × Phase d → ℝ := fun z => (κ z.2 + 1) * φ z ^ 2
  let Ffull : ℝ × Phase d → ℝ := fun z => φ z * A z
  letI lionsVariationalEnergyTimeLocallyFinite :
      IsLocallyFiniteMeasure (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalEnergyGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity _)
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (lionsVariationalGibbsDensityContinuous U ε hLip)
  letI lionsVariationalEnergyProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    infer_instance
  letI lionsVariationalEnergyTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI lionsVariationalEnergyGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  obtain ⟨hJint, hφMem, htraceMem⟩ :=
    lionsVariationalTestIntegrability U ε T hLip φ hφ
  have hDTmem : MemLp (GKEK.dT φ) 2 μ := by
    exact (lionsVariationalDTCts φ hφ.1.1).memLp_of_hasCompactSupport
      (lionsVariationalDTCompact φ hφ.1.2)
  have hκφmem : MemLp (fun z : ℝ × Phase d => κ z.2 * φ z) 2 μ := by
    simpa [μ] using lionsVariationalKappaTermMemLp U ε T hLip κ hκ φ hφ
  have hAmem : MemLp A 2 μ := by
    simpa [A, μ] using lionsVariationalShiftedOperatorMemLp U γ ε T hLip κ hκ φ hφ
  have hnegAdjMem : MemLp
      (fun z : ℝ × Phase d => -GKEK.adjOp U γ ε φ z) 2 μ := by
    have hadd : MemLp (fun z : ℝ × Phase d =>
        A z + GKEK.dT φ z - κ z.2 * φ z - φ z) 2 μ := by
      exact (hAmem.add hDTmem).sub hκφmem |>.sub hφMem
    have heq : (fun z : ℝ × Phase d =>
        -GKEK.adjOp U γ ε φ z) = fun z =>
          A z + GKEK.dT φ z - κ z.2 * φ z - φ z := by
      funext z
      simp [A]
      ring
    rw [heq]
    exact hadd
  have hFtimeInt : Integrable Ftime μ := by
    exact hφMem.integrable_mul (hDTmem.neg)
  have hFadjInt : Integrable Fadj μ := hφMem.integrable_mul hnegAdjMem
  have hFkillInt : Integrable Fkill μ := by
    have hκφφInt : Integrable (fun z : ℝ × Phase d =>
        (κ z.2 * φ z) * φ z) μ := hκφmem.integrable_mul hφMem
    have hφsqInt : Integrable (fun z : ℝ × Phase d => φ z ^ 2) μ := by
      convert hφMem.integrable_mul hφMem using 1
      ext z
      simp [pow_two]
    have heq : Fkill = (fun z => (κ z.2 * φ z) * φ z + φ z ^ 2) := by
      funext z
      simp [Fkill]
      ring
    rw [heq]
    exact hκφφInt.add hφsqInt
  have hFfullInt : Integrable Ffull μ := by
    exact hφMem.integrable_mul hAmem
  have hsplit : Ffull = (Ftime + Fadj) + Fkill := by
    funext z
    simp [Ffull, Ftime, Fadj, Fkill, A]
    ring
  have hfullprod : (∫ t in Ioo 0 T, ∫ x,
      φ (t, x) * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
        + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume) =
      ∫ z, Ffull z ∂μ := by
    symm
    simpa [Ffull, A, μ, mul_assoc] using integral_prod Ffull hFfullInt
  have htimeprod : ∫ z, Ftime z ∂μ =
      ∫ t in Ioo 0 T, ∫ x, φ (t, x) * (-GKEK.dT φ (t, x))
        ∂GKEK.gibbs U ε ∂volume := by
    simpa [Ftime, μ] using integral_prod Ftime hFtimeInt
  have hadjprod : ∫ z, Fadj z ∂μ =
      ∫ t in Ioo 0 T, ∫ x, φ (t, x) * (-GKEK.adjOp U γ ε φ (t, x))
        ∂GKEK.gibbs U ε ∂volume := by
    simpa [Fadj, μ] using integral_prod Fadj hFadjInt
  have hkillprod : ∫ z, Fkill z ∂μ =
      ∫ t in Ioo 0 T, ∫ x, (κ x + 1) * φ (t, x) ^ 2
        ∂GKEK.gibbs U ε ∂volume := by
    simpa [Fkill, μ] using integral_prod Fkill hFkillInt
  have hcore := GKEK.Internal.Cauchy.lionsCoreEnergy
    U γ ε hγ hε hLip φ hφ.1
  have hcoreTime :
      ∫ t in Ioo 0 T, ∫ x, φ (t, x) * (-GKEK.adjOp U γ ε φ (t, x))
        ∂GKEK.gibbs U ε ∂volume =
      γ * ε * ∫ t in Ioo 0 T, ∫ x,
        ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
    calc
      _ = ∫ t in Ioo 0 T,
            γ * ε * ∫ x, ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t => hcore t
      _ = γ * ε * ∫ t in Ioo 0 T, ∫ x,
            ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume := by
        rw [← integral_const_mul]
  have htime := lionsVariationalTimeEnergy U ε T hT hLip φ hφ
  calc
    _ = (∫ t in Ioo 0 T, ∫ x, φ (t, x) * (-GKEK.dT φ (t, x))
          ∂GKEK.gibbs U ε ∂volume)
        + (∫ t in Ioo 0 T, ∫ x,
          φ (t, x) * (-GKEK.adjOp U γ ε φ (t, x))
            ∂GKEK.gibbs U ε ∂volume)
        + ∫ t in Ioo 0 T, ∫ x, (κ x + 1) * φ (t, x) ^ 2
            ∂GKEK.gibbs U ε ∂volume := by
      rw [← htime, ← hcoreTime]
    _ = (∫ z, Ftime z ∂μ) + (∫ z, Fadj z ∂μ) + (∫ z, Fkill z ∂μ) := by
      rw [← htimeprod, ← hadjprod, ← hkillprod]
    _ = ∫ z, Ffull z ∂μ := by
      symm
      calc
        ∫ z, Ffull z ∂μ = ∫ z, (Ftime + Fadj + Fkill) z ∂μ := by
          exact congrArg (fun f : ℝ × Phase d → ℝ => ∫ z, f z ∂μ) hsplit
        _ = (∫ z, Ftime z + Fadj z ∂μ) + ∫ z, Fkill z ∂μ :=
          integral_add (hFtimeInt.add hFadjInt) hFkillInt
        _ = (∫ z, Ftime z ∂μ) + (∫ z, Fadj z ∂μ) + (∫ z, Fkill z ∂μ) := by
          rw [integral_add hFtimeInt hFadjInt]
    _ = _ := hfullprod.symm

set_option linter.style.haveILetI false in
private theorem lionsVariationalCoercivity {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (κ : Phase d → ℝ)
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    (∫ t in Ioo 0 T, ∫ x,
        φ (t, x) * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
          + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume) ≥
      min (1 / 2) (γ * ε) * Real.sqrt
        ((∫ t in Ioo 0 T, ∫ x,
            φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) ^ 2 := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)
  let J : ℝ × Phase d → ℝ := fun z =>
    φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2
  let Fφ : ℝ × Phase d → ℝ := fun z => φ z ^ 2
  let Fgrad : ℝ × Phase d → ℝ := fun z => ‖GKEK.gradP φ z‖ ^ 2
  let Fkill : ℝ × Phase d → ℝ := fun z => (κ z.2 + 1) * φ z ^ 2
  let normΦ : ℝ := Real.sqrt
    ((∫ t in Ioo 0 T, ∫ x, J (t, x) ∂GKEK.gibbs U ε ∂volume) +
      ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε)
  let F : ℝ := ∫ t in Ioo 0 T, ∫ x, Fφ (t, x) ∂GKEK.gibbs U ε ∂volume
  let G : ℝ := ∫ t in Ioo 0 T, ∫ x, Fgrad (t, x) ∂GKEK.gibbs U ε ∂volume
  let B : ℝ := ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε
  let K : ℝ := ∫ t in Ioo 0 T, ∫ x, Fkill (t, x) ∂GKEK.gibbs U ε ∂volume
  letI lionsVariationalCoerciveTimeSFinite :
      SFinite (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsVariationalCoerciveGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  obtain ⟨hJint, hφMem, htraceMem⟩ :=
    lionsVariationalTestIntegrability U ε T hLip φ hφ
  have hFφint : Integrable Fφ μ := by
    convert hφMem.integrable_mul hφMem using 1
    ext z
    simp [Fφ, pow_two]
  have hFgradint : Integrable Fgrad μ := by
    have hsub := hJint.sub hFφint
    convert hsub using 1
    ext z
    simp [Fφ, Fgrad, pow_two]
  have hFkillint : Integrable Fkill μ := by
    have hκφmem := lionsVariationalKappaTermMemLp U ε T hLip κ hκ φ hφ
    have hκφφint : Integrable (fun z : ℝ × Phase d =>
        (κ z.2 * φ z) * φ z) μ := by
      change Integrable ((fun z : ℝ × Phase d => κ z.2 * φ z) * φ) μ
      exact hκφmem.integrable_mul hφMem
    have hFφint' : Integrable Fφ μ := hFφint
    have heq : Fkill = (fun z => (κ z.2 * φ z) * φ z + Fφ z) := by
      funext z
      simp [Fkill, Fφ]
      ring
    rw [heq]
    exact hκφφint.add hFφint'
  have hFprod : ∫ z, Fφ z ∂μ = F := by
    simpa [F, Fφ, μ] using integral_prod Fφ hFφint
  have hGprod : ∫ z, Fgrad z ∂μ = G := by
    simpa [G, Fgrad, μ] using integral_prod Fgrad hFgradint
  have hJprod : ∫ z, J z ∂μ =
      ∫ t in Ioo 0 T, ∫ x, J (t, x) ∂GKEK.gibbs U ε ∂volume := by
    simpa [J, μ] using integral_prod J hJint
  have hJsplit : ∫ z, J z ∂μ = (∫ z, Fφ z ∂μ) + (∫ z, Fgrad z ∂μ) := by
    change ∫ z, (Fφ z + Fgrad z) ∂μ = _
    exact integral_add hFφint hFgradint
  have hsumNorm :
      (∫ t in Ioo 0 T, ∫ x, J (t, x) ∂GKEK.gibbs U ε ∂volume) = F + G := by
    calc
      _ = ∫ z, J z ∂μ := hJprod.symm
      _ = (∫ z, Fφ z ∂μ) + (∫ z, Fgrad z ∂μ) := hJsplit
      _ = F + G := by rw [hFprod, hGprod]
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact integral_nonneg fun x => sq_nonneg _
  have hFnonneg : 0 ≤ F := by
    dsimp [F]
    exact integral_nonneg fun t => integral_nonneg fun x => sq_nonneg _
  have hGnonneg : 0 ≤ G := by
    dsimp [G]
    exact integral_nonneg fun t => integral_nonneg fun x => sq_nonneg _
  have hJnonneg : 0 ≤ ∫ t in Ioo 0 T, ∫ x,
      J (t, x) ∂GKEK.gibbs U ε ∂volume := by
    exact integral_nonneg fun t => integral_nonneg fun x =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnormSq : normΦ ^ 2 = B + F + G := by
    dsimp [normΦ, B]
    rw [Real.sq_sqrt (add_nonneg hJnonneg (integral_nonneg fun x => sq_nonneg _)),
      hsumNorm]
    dsimp [F, G]
    ring
  have hκprod := lionsVariationalKappaNonnegProduct U ε T κ hκnonneg
  have hkillprod : ∫ z, Fkill z ∂μ = K := by
    simpa [Fkill, K, μ] using integral_prod Fkill hFkillint
  have hFleK : F ≤ K := by
    calc
      F = ∫ z, Fφ z ∂μ := hFprod.symm
      _ ≤ ∫ z, Fkill z ∂μ := by
        apply integral_mono_ae hFφint hFkillint
        filter_upwards [hκprod] with z hκz
        dsimp [Fφ, Fkill]
        have hcoeff : 1 ≤ κ z.2 + 1 := by linarith [hκz]
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg (φ z))
      _ = K := hkillprod
  have hE := lionsVariationalShiftedEnergyIdentity
    U γ ε T hγ hε hT hLip κ hκ φ hφ
  have hαhalf : min (1 / 2) (γ * ε) ≤ 1 / 2 := min_le_left _ _
  have hαγε : min (1 / 2) (γ * ε) ≤ γ * ε := min_le_right _ _
  have hαone : min (1 / 2) (γ * ε) ≤ 1 := le_trans hαhalf (by norm_num)
  have hBbound := mul_le_mul_of_nonneg_right hαhalf hBnonneg
  have hGbound := mul_le_mul_of_nonneg_right hαγε hGnonneg
  have hFbound := mul_le_mul_of_nonneg_right hαone hFnonneg
  have hsumBound : min (1 / 2) (γ * ε) * (B + F + G) ≤
      (1 / 2) * B + γ * ε * G + K := by
    nlinarith [hBbound, hGbound, hFbound, hFleK]
  change min (1 / 2) (γ * ε) * normΦ ^ 2 ≤
    ∫ t in Ioo 0 T, ∫ x,
      φ (t, x) * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
        + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume
  calc
    _ = min (1 / 2) (γ * ε) * (B + F + G) := by rw [hnormSq]
    _ ≤ (1 / 2) * B + γ * ε * G + K := hsumBound
    _ = _ := by simpa [B, G, K, Fkill, Fgrad, μ] using hE


/-- The variational bounds step in the proof of the whole-space weak existence theorem in L²: the
source coercivity constant is positive under the source parameter guards. -/
theorem lionsVariationalAlphaPositive (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε) :
    0 < min (1 / 2) (γ * ε) := by
  positivity

set_option linter.style.haveILetI false in
/-- The variational bounds step in the proof of the whole-space weak existence theorem in L²: the
fixed source functional is bounded, the shifted form is continuous and coercive, and its coercivity
constant is the source value `min (1 / 2) (γ * ε)`. -/
theorem lionsVariationalBounds {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (_hU0 : ∀ q, 0 ≤ U q)
    (_hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hg : MemLp g 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x)
    (φ : ℝ × Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    let normΦ := Real.sqrt
      ((∫ t in Ioo 0 T, (∫ x, φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
          ∂GKEK.gibbs U ε) ∂volume) +
        ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε)
    let ℓ := (∫ t in Ioo 0 T, ∫ x,
        Real.exp (-t) * g (t, x) * φ (t, x) ∂GKEK.gibbs U ε ∂volume) +
      ∫ x, f x * φ (0, x) ∂GKEK.gibbs U ε
    let E : (ℝ × Phase d → ℝ) → (ℝ × Phase d → ℝ) → ℝ := fun h ψ =>
      ∫ t in Ioo 0 T, ∫ x,
        h (t, x) * (-GKEK.dT ψ (t, x) - GKEK.adjOp U γ ε ψ (t, x)
          + (κ x + 1) * ψ (t, x)) ∂GKEK.gibbs U ε ∂volume
    ∃ α : ℝ, α = min (1 / 2) (γ * ε) ∧ 0 < α ∧
      |ℓ| ≤ ((eLpNorm g 2
          ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal +
        (eLpNorm f 2 (GKEK.gibbs U ε)).toReal) * normΦ ∧
      (∃ Cφ : ℝ, 0 ≤ Cφ ∧
        ∀ h : ℝ × Phase d → ℝ,
          MemLp h 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) →
          |∫ t in Ioo 0 T, ∫ x,
            h (t, x) * (-GKEK.dT φ (t, x) - GKEK.adjOp U γ ε φ (t, x)
              + (κ x + 1) * φ (t, x)) ∂GKEK.gibbs U ε ∂volume| ≤
            Cφ * (eLpNorm h 2
              ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))).toReal) ∧
      ((1 / 2) * ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε
        + γ * ε * ∫ t in Ioo 0 T, ∫ x,
            ‖GKEK.gradP φ (t, x)‖ ^ 2 ∂GKEK.gibbs U ε ∂volume
        + ∫ t in Ioo 0 T, ∫ x,
            (κ x + 1) * φ (t, x) ^ 2 ∂GKEK.gibbs U ε ∂volume = E φ φ) ∧
      E φ φ ≥ α * normΦ ^ 2 := by
  dsimp only
  refine ⟨min (1 / 2) (γ * ε), rfl,
    lionsVariationalAlphaPositive γ ε hγ hε, ?_, ?_, ?_, ?_⟩
  · exact lionsVariationalSourceBound U ε T hLip f g φ hf hg hφ
  · simpa using lionsVariationalOperatorContinuity
      U γ ε T hLip κ hκ φ hφ
  · simpa using lionsVariationalShiftedEnergyIdentity
      U γ ε T hγ hε hT hLip κ hκ φ hφ
  · simpa using lionsVariationalCoercivity
      U γ ε T hγ hε hT hLip κ hκ hκnonneg φ hφ

end GKEK.Internal.Cauchy
