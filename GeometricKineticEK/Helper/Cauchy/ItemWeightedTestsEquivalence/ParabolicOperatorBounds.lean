/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaLemKineticLocalEstimatesOperatorSubstitution
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseFDeriv
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.PhaseHessian
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Compact bounds for parabolic test operators
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian ENNReal

namespace GKEK.Internal.Cauchy

private theorem weightedTestsPhaseMkSelf {d : ℕ} (x : Phase d) :
    Phase.mk x.q x.p = x := by
  apply WithLp.ofLp_injective
  rfl

private theorem weightedTestsParabolicTimeDerivativeSmooth {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (dT φ) := by
  let f : (ℝ × Phase d) → ℝ → ℝ := fun z t => φ (t, z.2)
  have hslice : ContDiff ℝ ∞ (Function.uncurry f) := by
    apply hφ.comp
    exact contDiff_snd.prodMk (by fun_prop)
  have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.1 (1 : ℝ)) :=
    hslice.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have heq : dT φ = fun z => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact htime

private theorem weightedTestsPhaseGradQCoordinate {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : Phase d) (i : Fin d) :
    gradQ (fun z => g z.2) (0, x) i =
      fderiv ℝ g x (Phase.mk (EuclideanSpace.single i 1) 0) := by
  have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x
    (EuclideanSpace.single i 1) 0
  have hinner : inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (gradQ (fun z => g z.2) (0, x)) =
        gradQ (fun z => g z.2) (0, x) i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  simpa [hinner] using h.symm

private theorem weightedTestsPhaseGradPCoordinate {d : ℕ} (g : Phase d → ℝ)
    (hg : ContDiff ℝ 1 g) (x : Phase d) (i : Fin d) :
    gradP (fun z => g z.2) (0, x) i =
      fderiv ℝ g x (Phase.mk 0 (EuclideanSpace.single i 1)) := by
  have h := phase_fderiv_eq_inner_gradQ_add_inner_gradP g hg x
    0 (EuclideanSpace.single i 1)
  have hinner : inner ℝ (EuclideanSpace.single i (1 : ℝ))
      (gradP (fun z => g z.2) (0, x)) =
        gradP (fun z => g z.2) (0, x) i := by
    rw [real_inner_comm, EuclideanSpace.inner_single_right]
    simp
  simpa [hinner] using h.symm

private theorem weightedTestsParabolicPositionGradientSmooth {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradQ φ) := by
  let f : (ℝ × Phase d) → Phase d → ℝ := fun z x => φ (z.1, x)
  have hslice : ContDiff ℝ ∞
      (fun zx : (ℝ × Phase d) × Phase d => (zx.1.1, zx.2)) := by
    fun_prop
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.2 (Phase.mk (EuclideanSpace.single i 1) 0)) :=
    hjoint.fderiv_apply (by fun_prop) contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.2 (Phase.mk (EuclideanSpace.single i 1) 0)) =
      (fun z => gradQ φ z i) := by
    funext z
    have hg : ContDiff ℝ 1 (f z) := by
      exact (hφ.comp (by fun_prop)).of_le (by norm_num)
    have hcoord := weightedTestsPhaseGradQCoordinate (f z) hg z.2 i
    simpa [f, gradQ] using hcoord.symm
  rw [← hcoord]
  exact hpartial i

private theorem weightedTestsParabolicMomentumGradientSmooth {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (gradP φ) := by
  let f : (ℝ × Phase d) → Phase d → ℝ := fun z x => φ (z.1, x)
  have hslice : ContDiff ℝ ∞
      (fun zx : (ℝ × Phase d) × Phase d => (zx.1.1, zx.2)) := by
    fun_prop
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.2 (Phase.mk 0 (EuclideanSpace.single i 1))) :=
    hjoint.fderiv_apply (by fun_prop) contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × Phase d =>
      fderiv ℝ (f z) z.2 (Phase.mk 0 (EuclideanSpace.single i 1))) =
      (fun z => gradP φ z i) := by
    funext z
    have hg : ContDiff ℝ 1 (f z) := by
      exact (hφ.comp (by fun_prop)).of_le (by norm_num)
    have hcoord := weightedTestsPhaseGradPCoordinate (f z) hg z.2 i
    simpa [f, gradP] using hcoord.symm
  rw [← hcoord]
  exact hpartial i

private theorem weightedTestsParabolicLaplacianContinuous {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    Continuous (lapP φ) := by
  let F : ((ℝ × Phase d) × Pos d) → Pos d → ℝ :=
    fun zp p => φ (zp.1.1, Phase.mk zp.1.2.q p)
  have hq : ContDiff ℝ ∞ (fun z : Phase d => z.q) := by
    change ContDiff ℝ ∞ (fun z : Phase d => (WithLp.ofLp z).1)
    exact WithLp.contDiff_ofLp.fst
  have hpair : ContDiff ℝ ∞
      (fun zpp : ((ℝ × Phase d) × Pos d) × Pos d =>
        (zpp.1.1.2.q, zpp.2)) := by
    have hleft : ContDiff ℝ ∞
        (fun zpp : ((ℝ × Phase d) × Pos d) × Pos d => zpp.1.1.2.q) :=
      hq.comp (by fun_prop)
    have hright : ContDiff ℝ ∞
        (fun zpp : ((ℝ × Phase d) × Pos d) × Pos d => zpp.2) := by
      fun_prop
    exact hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun zpp : ((ℝ × Phase d) × Pos d) × Pos d =>
        Phase.mk zpp.1.1.2.q zpp.2) := by
    change ContDiff ℝ ∞ (fun zpp : ((ℝ × Phase d) × Pos d) × Pos d =>
      WithLp.toLp 2 (zpp.1.1.2.q, zpp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zpp : ((ℝ × Phase d) × Pos d) × Pos d =>
        (zpp.1.1.1, Phase.mk zpp.1.1.2.q zpp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zpp : ((ℝ × Phase d) × Pos d) × Pos d => zpp.1.1.1) := by
      fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry F) := hφ.comp hslice
  have hpartial (v : Pos d) : ContDiff ℝ ∞
      (fun zp : (ℝ × Phase d) × Pos d => fderiv ℝ (F zp) zp.2 v) :=
    hjoint.fderiv_apply (by fun_prop) contDiff_const (by simp)
  have hsecond (v : Pos d) : ContDiff ℝ ∞
      (fun z : ℝ × Phase d =>
        fderiv ℝ (fun zp : (ℝ × Phase d) × Pos d =>
          fderiv ℝ (F zp) zp.2 v) (z, z.2.p) ((0 : ℝ × Phase d), v)) := by
    have hfd := (hpartial v).fderiv_right (m := ∞) (by simp)
    have hfixed : ContDiff ℝ ∞
        (fun _ : (ℝ × Phase d) × Pos d => ((0 : ℝ × Phase d), v)) :=
      contDiff_const
    have hsecond' : ContDiff ℝ ∞
        (fun zp : (ℝ × Phase d) × Pos d =>
          fderiv ℝ (fun w : (ℝ × Phase d) × Pos d =>
            fderiv ℝ (F w) w.2 v) zp ((0 : ℝ × Phase d), v)) :=
      hfd.clm_apply hfixed
    have hpz : ContDiff ℝ ∞ (fun z : ℝ × Phase d => z.2.p) := by
      change ContDiff ℝ ∞ (fun z : ℝ × Phase d => (WithLp.ofLp z.2).2)
      exact WithLp.contDiff_ofLp.snd.comp contDiff_snd
    exact hsecond'.comp (contDiff_id.prodMk hpz)
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × Phase d =>
      ∑ i : Fin d,
        fderiv ℝ (fun zp : (ℝ × Phase d) × Pos d =>
          fderiv ℝ (F zp) zp.2 ((EuclideanSpace.basisFun (Fin d) ℝ) i))
          (z, z.2.p) ((0 : ℝ × Phase d), (EuclideanSpace.basisFun (Fin d) ℝ) i)) :=
    ContDiff.sum fun i _ => hsecond ((EuclideanSpace.basisFun (Fin d) ℝ) i)
  have hvalue : lapP φ = fun z : ℝ × Phase d =>
      ∑ i : Fin d,
        fderiv ℝ (fun zp : (ℝ × Phase d) × Pos d =>
          fderiv ℝ (F zp) zp.2 ((EuclideanSpace.basisFun (Fin d) ℝ) i))
          (z, z.2.p) ((0 : ℝ × Phase d), (EuclideanSpace.basisFun (Fin d) ℝ) i) := by
    funext z
    change Laplacian.laplacian
      (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) z.2.p = _
    have hphase : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hslice : ContDiff ℝ ∞
        (fun p : Pos d => φ (z.1, Phase.mk z.2.q p)) :=
      hφ.comp (contDiff_const.prodMk hphase)
    have hfdiff : DifferentiableAt ℝ
        (fderiv ℝ (fun p : Pos d => φ (z.1, Phase.mk z.2.q p))) z.2.p :=
      (hslice.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z.2.p
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply
      (EuclideanSpace.basisFun (Fin d) ℝ) hfdiff]
    simp only [EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hfun : (fun p : Pos d =>
        fderiv ℝ (fun p' : Pos d => φ (z.1, Phase.mk z.2.q p')) p
          (EuclideanSpace.single i 1)) = fun p =>
        (fun zp : (ℝ × Phase d) × Pos d =>
          fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1)) (z, p) := by
      rfl
    rw [hfun]
    have hcurve : DifferentiableAt ℝ (fun p : Pos d => (z, p)) z.2.p := by
      fun_prop
    have hpartialDiff : DifferentiableAt ℝ
        (fun zp : (ℝ × Phase d) × Pos d =>
          fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1)) (z, z.2.p) :=
      by
        simpa only [EuclideanSpace.basisFun_apply] using
          (hpartial (EuclideanSpace.basisFun (Fin d) ℝ i)).differentiable
            (by simp) (z, z.2.p)
    change fderiv ℝ
      ((fun zp : (ℝ × Phase d) × Pos d =>
        fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1)) ∘
        (fun p : Pos d => (z, p))) z.2.p (EuclideanSpace.single i 1) = _
    rw [fderiv_comp (f := fun p : Pos d => (z, p))
      (g := fun zp : (ℝ × Phase d) × Pos d =>
        fderiv ℝ (F zp) zp.2 (EuclideanSpace.single i 1))
      (x := z.2.p) hpartialDiff hcurve]
    have hcurveDir : fderiv ℝ (fun p : Pos d => (z, p)) z.2.p
        (EuclideanSpace.single i 1) = ((0 : ℝ × Phase d), EuclideanSpace.single i 1) := by
      have hconst : DifferentiableAt ℝ (fun _ : Pos d => z) z.2.p :=
        differentiableAt_const _
      have hid : DifferentiableAt ℝ (fun p : Pos d => p) z.2.p :=
        differentiableAt_id
      rw [hconst.fderiv_prodMk hid]
      simp
    simp only [ContinuousLinearMap.comp_apply, hcurveDir]
  rw [hvalue]
  exact hsum.continuous

private theorem weightedTestsParabolicSliceSupport {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport φ) (f : Phase d → ℝ)
    (hf : f = fun x => φ (z.1, x)) : z.2 ∉ tsupport f := by
  intro hx
  have he : Continuous (fun x : Phase d => (z.1, x)) := by fun_prop
  have hx' : z.2 ∈ tsupport (φ ∘ fun x : Phase d => (z.1, x)) := by
    simpa [hf, Function.comp_def] using hx
  have hpre := tsupport_comp_subset_preimage (f := fun x : Phase d => (z.1, x)) φ he hx'
  exact hz (by simpa [hf, weightedTestsPhaseMkSelf z.2] using hpre)

private theorem weightedTestsParabolicTimeDerivativeZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport φ) : dT φ z = 0 := by
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  have he : Continuous (fun t : ℝ => (t, z.2)) := by fun_prop
  have hs : z.1 ∉ tsupport f := by
    intro ht
    have hpre := tsupport_comp_subset_preimage (f := fun t : ℝ => (t, z.2)) φ he ht
    exact hz (by simpa [f] using hpre)
  have hfd : fderiv ℝ f z.1 = 0 := fderiv_of_notMem_tsupport ℝ hs
  change deriv f z.1 = 0
  rw [← fderiv_apply_one_eq_deriv, hfd]
  simp

private theorem weightedTestsParabolicGradQZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport φ) : gradQ φ z = 0 := by
  let f : Pos d → ℝ := fun q => φ (z.1, Phase.mk q z.2.p)
  have hq : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q z.2.p) := by
    change ContDiff ℝ ∞ (fun q : Pos d => WithLp.toLp 2 (q, z.2.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have he : Continuous (fun q : Pos d => (z.1, Phase.mk q z.2.p)) :=
    (contDiff_const.prodMk hq).continuous
  have hs : z.2.q ∉ tsupport f := by
    intro hq'
    have hpre := tsupport_comp_subset_preimage
      (f := fun q : Pos d => (z.1, Phase.mk q z.2.p)) φ he hq'
    exact hz (by simpa [f, weightedTestsPhaseMkSelf z.2] using hpre)
  have hfd : fderiv ℝ f z.2.q = 0 := fderiv_of_notMem_tsupport ℝ hs
  change gradient f z.2.q = 0
  simp [gradient, hfd]

private theorem weightedTestsParabolicGradPZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hz : z ∉ tsupport φ) : gradP φ z = 0 := by
  let f : Pos d → ℝ := fun p => φ (z.1, Phase.mk z.2.q p)
  have hp : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
    change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (z.2.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have he : Continuous (fun p : Pos d => (z.1, Phase.mk z.2.q p)) :=
    (contDiff_const.prodMk hp).continuous
  have hs : z.2.p ∉ tsupport f := by
    intro hp'
    have hpre := tsupport_comp_subset_preimage
      (f := fun p : Pos d => (z.1, Phase.mk z.2.q p)) φ he hp'
    exact hz (by simpa [f, weightedTestsPhaseMkSelf z.2] using hpre)
  have hfd : fderiv ℝ f z.2.p = 0 := fderiv_of_notMem_tsupport ℝ hs
  change gradient f z.2.p = 0
  simp [gradient, hfd]

private theorem weightedTestsParabolicLapPZero {d : ℕ}
    (φ : ℝ × Phase d → ℝ) (z : ℝ × Phase d)
    (hφ : IsSmoothCompactTimePhaseTest φ) (hz : z ∉ tsupport φ) : lapP φ z = 0 := by
  let f : Phase d → ℝ := fun x => φ (z.1, x)
  let ψ : ℝ × Phase d → ℝ := fun w => f w.2
  have hf : ContDiff ℝ 2 f := by
    exact (hφ.1.comp (by fun_prop)).of_le (by norm_num)
  have hslice : z.2 ∉ tsupport f :=
    weightedTestsParabolicSliceSupport φ z hz f rfl
  have hfd : iteratedFDeriv ℝ 2 f z.2 = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    exact hslice ((tsupport_iteratedFDeriv_subset (𝕜 := ℝ) 2) hs)
  have hlap := lapP_eq_sum_iteratedFDeriv f hf z.2
  have hlap' : lapP ψ (0, z.2) = 0 := by
    rw [hlap, hfd]
    simp
  have heq : lapP φ z = lapP ψ (0, z.2) := by
    rfl
  rw [heq]
  exact hlap'

private theorem weightedTestsParabolicSupportOfZeroOutside {α : Type*}
    [TopologicalSpace α] [T2Space α] {β : Type*} [Zero β]
    (f : α → β) (S : Set α) (hS : IsClosed S)
    (hzero : ∀ x, x ∉ S → f x = 0) : tsupport f ⊆ S := by
  change closure (Function.support f) ⊆ S
  apply closure_minimal
  · intro x hx
    by_contra hnot
    have hfx := hzero x hnot
    have hne : f x ≠ 0 := by simpa [Function.mem_support] using hx
    exact hne hfx
  · exact hS

private theorem weightedTestsParabolicMeasurablePotentialGradient {d : ℕ}
    (U : Pos d → ℝ) : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) := by
  have hq : Measurable (fun z : ℝ × Phase d => z.2.q) := by
    have hphase : Continuous (Phase.q : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
      exact continuous_fst.comp
        (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
    exact (hphase.comp continuous_snd).measurable
  change Measurable (fun z : ℝ × Phase d =>
    (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U z.2.q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp hq)

private theorem weightedTestsParabolicNormAddFive {a b c e f A B C D E : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hc : ‖c‖ ≤ C)
    (he : ‖e‖ ≤ D) (hf : ‖f‖ ≤ E) :
    ‖a + b + c + e + f‖ ≤ A + B + C + D + E := by
  have h1 : ‖a + b + c + e + f‖ ≤ ‖a + b + c + e‖ + ‖f‖ :=
    norm_add_le _ _
  have h2 : ‖a + b + c + e‖ ≤ ‖a + b + c‖ + ‖e‖ := norm_add_le _ _
  have h3 : ‖a + b + c‖ ≤ ‖a + b‖ + ‖c‖ := norm_add_le _ _
  have h4 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le _ _
  linarith

/-! A step in the proof of item (item:weighted-tests-equivalence). -/
/-- A step in the proof of item (item:weighted-tests-equivalence); the compactly supported parabolic
test operators are measurable, supported in the test support, and essentially bounded there. -/
theorem weightedTestsEquivalenceParabolicOperatorData {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (D : Set (ℝ × Phase d)) (hD : IsOpen D)
    (hLip : LocallyLipschitzOn (Phase.q '' Prod.snd '' D) U)
    (direction : KineticOperatorDirection) (φ : ℝ × Phase d → ℝ)
    (hφ : IsSmoothCompactTimePhaseTest φ) (hφD : tsupport φ ⊆ D) :
    let G : ℝ × Phase d → ℝ := fun x =>
      -dT φ x - gibbsAdjointTestOperator direction U γ ε φ x
    let O : ℝ × Phase d → ℝ := fun x =>
      -dT φ x - spacetimeLebesgueAdjointFor direction U γ ε φ x
    Measurable G ∧ Measurable O ∧ tsupport G ⊆ tsupport φ ∧
      tsupport O ⊆ tsupport φ ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ᵐ x ∂((volume.prod volume).restrict (tsupport φ)),
          ‖G x‖ ≤ C ∧ ‖O x‖ ≤ C := by
  classical
  let S : Set (ℝ × Phase d) := tsupport φ
  let μ : Measure (ℝ × Phase d) := (volume.prod volume).restrict S
  let G : ℝ × Phase d → ℝ := fun x =>
    -dT φ x - gibbsAdjointTestOperator direction U γ ε φ x
  let O : ℝ × Phase d → ℝ := fun x =>
    -dT φ x - spacetimeLebesgueAdjointFor direction U γ ε φ x
  have hKcompact : IsCompact S := hφ.2
  have hKmeas : MeasurableSet S := hKcompact.measurableSet
  have hKD : S ⊆ D := hφD
  have hdTcont : Continuous (dT φ) :=
    (weightedTestsParabolicTimeDerivativeSmooth φ hφ.1).continuous
  have hgradQcont : Continuous (gradQ φ) :=
    (weightedTestsParabolicPositionGradientSmooth φ hφ.1).continuous
  have hgradPcont : Continuous (gradP φ) :=
    (weightedTestsParabolicMomentumGradientSmooth φ hφ.1).continuous
  have hlapPcont : Continuous (lapP φ) :=
    weightedTestsParabolicLaplacianContinuous φ hφ.1
  have hφcont : Continuous φ := hφ.1.continuous
  have hpcont : Continuous (fun z : ℝ × Phase d => z.2.p) := by
    have hp : Continuous (Phase.p : Phase d → Pos d) := by
      change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
      exact continuous_snd.comp
        (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
    exact hp.comp continuous_snd
  have hgradUmeas := weightedTestsParabolicMeasurablePotentialGradient U
  have hpmeas := hpcont.measurable
  have hgradQmeas := hgradQcont.measurable
  have hgradPmeas := hgradPcont.measurable
  have hdTmeas := hdTcont.measurable
  have hlapPmeas := hlapPcont.measurable
  have hφmeas := hφcont.measurable
  have hforceMinus : Measurable
      (fun z : ℝ × Phase d => gradient U z.2.q - γ • z.2.p) :=
    hgradUmeas.sub (hpmeas.const_smul γ)
  have hforcePlus : Measurable
      (fun z : ℝ × Phase d => gradient U z.2.q + γ • z.2.p) :=
    hgradUmeas.add (hpmeas.const_smul γ)
  have hPgradQ : Measurable
      (fun z : ℝ × Phase d => inner ℝ z.2.p (gradQ φ z)) :=
    hpmeas.inner hgradQmeas
  have hForceMinusGradP : Measurable
      (fun z : ℝ × Phase d => inner ℝ
        (gradient U z.2.q - γ • z.2.p) (gradP φ z)) :=
    hforceMinus.inner hgradPmeas
  have hForcePlusGradP : Measurable
      (fun z : ℝ × Phase d => inner ℝ
        (gradient U z.2.q + γ • z.2.p) (gradP φ z)) :=
    hforcePlus.inner hgradPmeas
  have hDiff : Measurable (fun z : ℝ × Phase d => γ * ε * lapP φ z) := by
    fun_prop
  have hZero : Measurable (fun z : ℝ × Phase d => γ * (d : ℝ) * φ z) := by
    fun_prop
  have hGmeas : Measurable G := by
    cases direction with
    | forward =>
        change Measurable (fun z => -dT φ z -
          (-inner ℝ z.2.p (gradQ φ z) +
            inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z) +
            γ * ε * lapP φ z))
        exact hdTmeas.neg.sub
          (hPgradQ.neg.add hForceMinusGradP |>.add hDiff)
    | adjoint =>
        change Measurable (fun z => -dT φ z -
          (inner ℝ z.2.p (gradQ φ z) -
            inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z) +
            γ * ε * lapP φ z))
        exact hdTmeas.neg.sub
          (hPgradQ.sub hForcePlusGradP |>.add hDiff)
  have hOmeas : Measurable O := by
    cases direction with
    | forward =>
        change Measurable (fun z => -dT φ z -
          (-inner ℝ z.2.p (gradQ φ z) +
            inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z) +
            γ * (d : ℝ) * φ z + γ * ε * lapP φ z))
        exact hdTmeas.neg.sub
          (hPgradQ.neg.add hForcePlusGradP |>.add hZero |>.add hDiff)
    | adjoint =>
        change Measurable (fun z => -dT φ z -
          (inner ℝ z.2.p (gradQ φ z) -
            inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z) +
            γ * (d : ℝ) * φ z + γ * ε * lapP φ z))
        exact hdTmeas.neg.sub
          (hPgradQ.sub hForceMinusGradP |>.add hZero |>.add hDiff)
  have hGzero : ∀ z, z ∉ S → G z = 0 := by
    intro z hz
    have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hdTzero := weightedTestsParabolicTimeDerivativeZero φ z hz
    have hgradQzero := weightedTestsParabolicGradQZero φ z hz
    have hgradPzero := weightedTestsParabolicGradPZero φ z hz
    have hlapPzero := weightedTestsParabolicLapPZero φ z hφ hz
    cases direction <;>
      simp [G, GKEK.gibbsAdjointTestOperator, GKEK.adjOp, GKEK.generator,
        hdTzero, hgradQzero, hgradPzero, hlapPzero]
  have hOzero : ∀ z, z ∉ S → O z = 0 := by
    intro z hz
    have hφzero : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
    have hdTzero := weightedTestsParabolicTimeDerivativeZero φ z hz
    have hgradQzero := weightedTestsParabolicGradQZero φ z hz
    have hgradPzero := weightedTestsParabolicGradPZero φ z hz
    have hlapPzero := weightedTestsParabolicLapPZero φ z hφ hz
    cases direction <;>
      simp [O, GKEK.spacetimeLebesgueAdjointFor, hdTzero, hgradQzero,
        hgradPzero, hlapPzero, hφzero]
  have hGsupport : tsupport G ⊆ S :=
    weightedTestsParabolicSupportOfZeroOutside G S (isClosed_tsupport φ) hGzero
  have hOsupport : tsupport O ⊆ S :=
    weightedTestsParabolicSupportOfZeroOutside O S (isClosed_tsupport φ) hOzero
  obtain ⟨Bdt₀, hBdt₀⟩ := hKcompact.exists_bound_of_continuousOn hdTcont.continuousOn
  obtain ⟨Bq₀, hBq₀⟩ := hKcompact.exists_bound_of_continuousOn hgradQcont.continuousOn
  obtain ⟨Bpgrad₀, hBpgrad₀⟩ := hKcompact.exists_bound_of_continuousOn hgradPcont.continuousOn
  obtain ⟨Blap₀, hBlap₀⟩ := hKcompact.exists_bound_of_continuousOn hlapPcont.continuousOn
  obtain ⟨Bφ₀, hBφ₀⟩ := hKcompact.exists_bound_of_continuousOn hφcont.continuousOn
  obtain ⟨Bp₀, hBp₀⟩ := hKcompact.exists_bound_of_continuousOn hpcont.continuousOn
  let Bdt : ℝ := max Bdt₀ 0
  let Bq : ℝ := max Bq₀ 0
  let Bpgrad : ℝ := max Bpgrad₀ 0
  let Blap : ℝ := max Blap₀ 0
  let Bφ : ℝ := max Bφ₀ 0
  let Bp : ℝ := max Bp₀ 0
  have hBdt : 0 ≤ Bdt := le_max_right _ _
  have hBq : 0 ≤ Bq := le_max_right _ _
  have hBpgrad : 0 ≤ Bpgrad := le_max_right _ _
  have hBlap : 0 ≤ Blap := le_max_right _ _
  have hBφ : 0 ≤ Bφ := le_max_right _ _
  have hBp : 0 ≤ Bp := le_max_right _ _
  have hdtBound : ∀ z ∈ S, ‖dT φ z‖ ≤ Bdt := by
    intro z hz
    exact (hBdt₀ z hz).trans (le_max_left _ _)
  have hqBound : ∀ z ∈ S, ‖gradQ φ z‖ ≤ Bq := by
    intro z hz
    exact (hBq₀ z hz).trans (le_max_left _ _)
  have hpgradBound : ∀ z ∈ S, ‖gradP φ z‖ ≤ Bpgrad := by
    intro z hz
    exact (hBpgrad₀ z hz).trans (le_max_left _ _)
  have hlapBound : ∀ z ∈ S, ‖lapP φ z‖ ≤ Blap := by
    intro z hz
    exact (hBlap₀ z hz).trans (le_max_left _ _)
  have hφBound : ∀ z ∈ S, ‖φ z‖ ≤ Bφ := by
    intro z hz
    exact (hBφ₀ z hz).trans (le_max_left _ _)
  have hpBound : ∀ z ∈ S, ‖z.2.p‖ ≤ Bp := by
    intro z hz
    exact (hBp₀ z hz).trans (le_max_left _ _)
  have hforceMem : EssentiallyBoundedVectorOn volume S
      (fun z : ℝ × Phase d => gradient U z.2.q) := by
    simpa using (kineticLocalEstimatesOperatorSubstitution_compactDriftBounds
      D hD U 0 hLip).2 S hKcompact hKD
  have hforceTop : eLpNorm (fun z : ℝ × Phase d => gradient U z.2.q) ⊤ μ < ⊤ := by
    change MemLp (fun z : ℝ × Phase d => gradient U z.2.q) ⊤ μ at hforceMem
    exact hforceMem.eLpNorm_lt_top
  let F : ℝ :=
    (eLpNorm (fun z : ℝ × Phase d => gradient U z.2.q) ⊤ μ).toReal
  have hF : 0 ≤ F := ENNReal.toReal_nonneg
  have hforceAE : ∀ᵐ z ∂μ, ‖gradient U z.2.q‖ ≤ F := by
    have htop : eLpNorm (fun z : ℝ × Phase d => gradient U z.2.q) ⊤ μ =
        eLpNormEssSup (fun z : ℝ × Phase d => gradient U z.2.q) μ :=
      eLpNorm_exponent_top hforceMem.aestronglyMeasurable
    filter_upwards [ae_le_eLpNormEssSup
      (f := fun z : ℝ × Phase d => gradient U z.2.q) (μ := μ)] with z hz
    have hreal := ENNReal.toReal_mono
      (ne_of_lt (by rw [← htop]; exact hforceTop)) hz
    rw [← htop] at hreal
    simpa [F] using hreal
  let Fγ : ℝ := F + |γ| * Bp
  have hFγ : 0 ≤ Fγ := by dsimp [Fγ]; positivity
  have hzeroConstNonneg : 0 ≤ |γ * (d : ℝ)| * Bφ :=
    mul_nonneg (abs_nonneg _) hBφ
  let C : ℝ := Bdt + Bp * Bq + Fγ * Bpgrad + |γ * ε| * Blap +
    |γ * (d : ℝ)| * Bφ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbounds : ∀ᵐ z ∂μ, ‖G z‖ ≤ C ∧ ‖O z‖ ≤ C := by
    filter_upwards [hforceAE, ae_restrict_mem hKmeas] with z hforce hz
    have hpz : ‖z.2.p‖ ≤ Bp := hpBound z hz
    have hgradU : ‖gradient U z.2.q‖ ≤ F := hforce
    have hforceMinusNorm :
        ‖gradient U z.2.q - γ • z.2.p‖ ≤ Fγ := by
      calc
        ‖gradient U z.2.q - γ • z.2.p‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_sub_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ F + |γ| * Bp :=
          add_le_add hgradU (mul_le_mul_of_nonneg_left hpz (abs_nonneg γ))
        _ = Fγ := rfl
    have hforcePlusNorm :
        ‖gradient U z.2.q + γ • z.2.p‖ ≤ Fγ := by
      calc
        ‖gradient U z.2.q + γ • z.2.p‖ ≤
            ‖gradient U z.2.q‖ + ‖γ • z.2.p‖ := norm_add_le _ _
        _ = ‖gradient U z.2.q‖ + |γ| * ‖z.2.p‖ := by
          rw [norm_smul, Real.norm_eq_abs]
        _ ≤ F + |γ| * Bp :=
          add_le_add hgradU (mul_le_mul_of_nonneg_left hpz (abs_nonneg γ))
        _ = Fγ := rfl
    have htransport :
        ‖inner ℝ z.2.p (gradQ φ z)‖ ≤ Bp * Bq := by
      calc
        ‖inner ℝ z.2.p (gradQ φ z)‖ ≤ ‖z.2.p‖ * ‖gradQ φ z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Bp * Bq := mul_le_mul hpz (hqBound z hz)
          (norm_nonneg _) hBp
    have hforceMinusInner :
        ‖inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z)‖ ≤
          Fγ * Bpgrad := by
      calc
        ‖inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z)‖ ≤
            ‖gradient U z.2.q - γ • z.2.p‖ * ‖gradP φ z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Fγ * Bpgrad :=
          mul_le_mul hforceMinusNorm (hpgradBound z hz) (norm_nonneg _) hFγ
    have hforcePlusInner :
        ‖inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z)‖ ≤
          Fγ * Bpgrad := by
      calc
        ‖inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z)‖ ≤
            ‖gradient U z.2.q + γ • z.2.p‖ * ‖gradP φ z‖ :=
          norm_inner_le_norm _ _
        _ ≤ Fγ * Bpgrad :=
          mul_le_mul hforcePlusNorm (hpgradBound z hz) (norm_nonneg _) hFγ
    have hdiff : ‖γ * ε * lapP φ z‖ ≤ |γ * ε| * Blap := by
      calc
        ‖γ * ε * lapP φ z‖ = |γ * ε| * ‖lapP φ z‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * ε| * Blap :=
          mul_le_mul_of_nonneg_left (hlapBound z hz) (abs_nonneg _)
    have hzero : ‖γ * (d : ℝ) * φ z‖ ≤ |γ * (d : ℝ)| * Bφ := by
      calc
        ‖γ * (d : ℝ) * φ z‖ = |γ * (d : ℝ)| * ‖φ z‖ := by
          rw [norm_mul, Real.norm_eq_abs]
        _ ≤ |γ * (d : ℝ)| * Bφ :=
          mul_le_mul_of_nonneg_left (hφBound z hz) (abs_nonneg _)
    have hdt : ‖-dT φ z‖ ≤ Bdt := by simpa using hdtBound z hz
    have htransportNeg : ‖-inner ℝ z.2.p (gradQ φ z)‖ ≤ Bp * Bq := by
      simpa using htransport
    have hforceMinusNeg :
        ‖-inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z)‖ ≤
          Fγ * Bpgrad := by simpa using hforceMinusInner
    have hforcePlusPos :
        ‖inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z)‖ ≤
          Fγ * Bpgrad := hforcePlusInner
    have hforceMinusPos :
        ‖inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z)‖ ≤
          Fγ * Bpgrad := hforceMinusInner
    have hforcePlusNeg :
        ‖-inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z)‖ ≤
          Fγ * Bpgrad := by simpa using hforcePlusInner
    have hdiffNeg : ‖-(γ * ε * lapP φ z)‖ ≤ |γ * ε| * Blap := by
      simpa using hdiff
    have hzeroNeg : ‖-(γ * (d : ℝ) * φ z)‖ ≤ |γ * (d : ℝ)| * Bφ := by
      simpa using hzero
    have hGbound : ‖G z‖ ≤ C := by
      cases direction with
      | forward =>
          have heq : G z = -dT φ z + inner ℝ z.2.p (gradQ φ z) -
              inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z) -
              (γ * ε * lapP φ z) + 0 := by
            simp [G, GKEK.gibbsAdjointTestOperator, GKEK.adjOp]
            ring
          rw [heq]
          exact weightedTestsParabolicNormAddFive hdt htransport hforceMinusNeg
            hdiffNeg (by simpa using hzeroConstNonneg)
      | adjoint =>
          have heq : G z = -dT φ z - inner ℝ z.2.p (gradQ φ z) +
              inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z) -
              (γ * ε * lapP φ z) + 0 := by
            simp [G, GKEK.gibbsAdjointTestOperator, GKEK.generator]
            ring
          rw [heq]
          exact weightedTestsParabolicNormAddFive hdt htransportNeg hforcePlusPos
            hdiffNeg (by simpa using hzeroConstNonneg)
    have hObound : ‖O z‖ ≤ C := by
      cases direction with
      | forward =>
          have heq : O z = -dT φ z + inner ℝ z.2.p (gradQ φ z) -
              inner ℝ (gradient U z.2.q + γ • z.2.p) (gradP φ z) -
              (γ * ε * lapP φ z) - (γ * (d : ℝ) * φ z) := by
            simp [O, GKEK.spacetimeLebesgueAdjointFor]
            ring
          rw [heq]
          exact weightedTestsParabolicNormAddFive hdt htransport hforcePlusNeg
            hdiffNeg hzeroNeg
      | adjoint =>
          have heq : O z = -dT φ z - inner ℝ z.2.p (gradQ φ z) +
              inner ℝ (gradient U z.2.q - γ • z.2.p) (gradP φ z) -
              (γ * ε * lapP φ z) - (γ * (d : ℝ) * φ z) := by
            simp [O, GKEK.spacetimeLebesgueAdjointFor]
            ring
          rw [heq]
          exact weightedTestsParabolicNormAddFive hdt htransportNeg hforceMinusPos
            hdiffNeg hzeroNeg
    exact ⟨hGbound, hObound⟩
  refine ⟨hGmeas, hOmeas, ?_, ?_, ?_⟩
  · simpa [S] using hGsupport
  · simpa [S] using hOsupport
  · exact ⟨C, hC, by simpa [μ, S] using hbounds⟩

end GKEK.Internal.Cauchy

end

