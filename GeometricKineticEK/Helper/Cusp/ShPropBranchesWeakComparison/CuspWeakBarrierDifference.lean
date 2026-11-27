/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierGeneratorData
public import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! Support for the weak comparison step in the proof of Proposition (sh:prop:branches), the linear
combination of the selector and barrier weak equations used. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Laplacian NNReal

namespace GKEK.Internal.Cusp

private noncomputable def cuspWeakBarrierDifferenceQDirection {d : ℕ}
    (i : Fin d) : Phase d := Phase.mk (EuclideanSpace.single i 1) 0

private noncomputable def cuspWeakBarrierDifferencePDirection {d : ℕ}
    (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)

private theorem cuspWeakBarrierDifferenceQDerivativeAt {d : ℕ} {B : Phase d → ℝ}
    {x : Phase d} (hB : DifferentiableAt ℝ B x) (i : Fin d) :
    GKEK.gradQ (fun z => B z.2) (0, x) i =
      fderiv ℝ B x (cuspWeakBarrierDifferenceQDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let qslice : Pos d → ℝ := fun q => B (Phase.mk q x.p)
  have hqmapCont : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hqmap : DifferentiableAt ℝ (fun q : Pos d => Phase.mk q x.p) x.q :=
    (hqmapCont.differentiable (by norm_num)).differentiableAt
  have hq : DifferentiableAt ℝ qslice x.q := hB.comp x.q hqmap
  have hcoord (t : ℝ) : Phase.mk (x.q + t • e) x.p =
      x + t • cuspWeakBarrierDifferenceQDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierDifferenceQDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ B x (cuspWeakBarrierDifferenceQDirection i) =
      fderiv ℝ qslice x.q e := by
    have h₁ : HasDerivAt
        (fun t : ℝ => B (x + t • cuspWeakBarrierDifferenceQDirection i))
        (fderiv ℝ B x (cuspWeakBarrierDifferenceQDirection i)) 0 :=
      hB.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
        (fderiv ℝ qslice x.q e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
      have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
          (x.q + (0 : ℝ) • e) := by simpa using hq.hasFDerivAt
      exact hq0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => B (x + t • cuspWeakBarrierDifferenceQDirection i)) =
        fun t => qslice (x.q + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradQ (fun z => B z.2) (0, x) i =
      fderiv ℝ qslice x.q e := by
    change gradient qslice x.q i = _
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left
  calc
    GKEK.gradQ (fun z => B z.2) (0, x) i = fderiv ℝ qslice x.q e := hgradcoord
    _ = fderiv ℝ B x (cuspWeakBarrierDifferenceQDirection i) := hlineEq.symm

private theorem cuspWeakBarrierDifferencePDerivativeAt {d : ℕ} {F : Phase d → ℝ}
    {x : Phase d} (hF : DifferentiableAt ℝ F x) (i : Fin d) :
    GKEK.gradP (fun z => F z.2) (0, x) i =
      fderiv ℝ F x (cuspWeakBarrierDifferencePDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => F (Phase.mk x.q p)
  have hpmapCont : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hpmap : DifferentiableAt ℝ (fun p : Pos d => Phase.mk x.q p) x.p :=
    (hpmapCont.differentiable (by norm_num)).differentiableAt
  have hp : DifferentiableAt ℝ pslice x.p := hF.comp x.p hpmap
  have hcoord (t : ℝ) : Phase.mk x.q (x.p + t • e) =
      x + t • cuspWeakBarrierDifferencePDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierDifferencePDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ F x (cuspWeakBarrierDifferencePDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt
        (fun t : ℝ => F (x + t • cuspWeakBarrierDifferencePDirection i))
        (fderiv ℝ F x (cuspWeakBarrierDifferencePDirection i)) 0 :=
      hF.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => F (x + t • cuspWeakBarrierDifferencePDirection i)) =
        fun t => pslice (x.p + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradP (fun z => F z.2) (0, x) i =
      fderiv ℝ pslice x.p e := by
    change gradient pslice x.p i = _
    calc
      gradient pslice x.p i = inner ℝ (gradient pslice x.p) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ pslice x.p e := inner_gradient_left
  calc
    GKEK.gradP (fun z => F z.2) (0, x) i = fderiv ℝ pslice x.p e := hgradcoord
    _ = fderiv ℝ F x (cuspWeakBarrierDifferencePDirection i) := hlineEq.symm

private theorem cuspWeakBarrierDifferenceTestGradQContDiff {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierDifferenceQDirection i) := by
    funext x
    exact cuspWeakBarrierDifferenceQDerivativeAt
      (hφ.differentiable (by norm_num) x) i
  rw [heq]
  exact (hφ.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem cuspWeakBarrierDifferenceTestGradQContinuous {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x)) := by
  have hcoord (i : Fin d) : Continuous (fun x : Phase d =>
      GKEK.gradQ (fun z => φ z.2) (0, x) i) :=
    (cuspWeakBarrierDifferenceTestGradQContDiff hφ i).continuous
  change Continuous (fun x : Phase d =>
    WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin d => GKEK.gradQ (fun z => φ z.2) (0, x) i))
  exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
    (β := fun _ : Fin d => ℝ)).comp (continuous_pi hcoord)

private theorem cuspWeakBarrierDifferenceTestGradQSupport {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierDifferenceQDirection i) := by
    funext x
    exact cuspWeakBarrierDifferenceQDerivativeAt
      (hφ.differentiable (by norm_num) x) i
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakBarrierDifferenceQDirection i)

private theorem cuspWeakBarrierDifferenceTestGradPContDiff {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierDifferencePDirection i) := by
    funext x
    exact cuspWeakBarrierDifferencePDerivativeAt
      (hφ.differentiable (by norm_num) x) i
  rw [heq]
  exact (hφ.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem cuspWeakBarrierDifferenceTestGradPContinuous {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Continuous (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x)) := by
  have hcoord (i : Fin d) : Continuous (fun x : Phase d =>
      GKEK.gradP (fun z => φ z.2) (0, x) i) :=
    (cuspWeakBarrierDifferenceTestGradPContDiff hφ i).continuous
  change Continuous (fun x : Phase d =>
    WithLp.toLp (2 : ℝ≥0∞) (fun i : Fin d => GKEK.gradP (fun z => φ z.2) (0, x) i))
  exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
    (β := fun _ : Fin d => ℝ)).comp (continuous_pi hcoord)

private theorem cuspWeakBarrierDifferenceTestGradPSupport {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierDifferencePDirection i) := by
    funext x
    exact cuspWeakBarrierDifferencePDerivativeAt
      (hφ.differentiable (by norm_num) x) i
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakBarrierDifferencePDirection i)

private theorem cuspWeakBarrierDifferenceLapPAsSumFDeriv {d : ℕ}
    {u : Phase d → ℝ} {x : Phase d}
    (hu : ContDiff ℝ 2 (fun p : Pos d => u (Phase.mk x.q p))) :
    GKEK.lapP (fun z => u z.2) (0, x) =
      ∑ i : Fin d, fderiv ℝ
        (fun p : Pos d => GKEK.gradP (fun z => u z.2) (0, Phase.mk x.q p) i)
        x.p (EuclideanSpace.single i 1) := by
  let f : Pos d → ℝ := fun p => u (Phase.mk x.q p)
  change Δ f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hgradFun : (fun p : Pos d => GKEK.gradP (fun z => u z.2)
      (0, Phase.mk x.q p) i) = fun p => fderiv ℝ f p (EuclideanSpace.single i 1) := by
    funext p
    change gradient f p i = _
    calc
      gradient f p i = inner ℝ (gradient f p) (EuclideanSpace.single i 1) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ f p (EuclideanSpace.single i 1) := inner_gradient_left
  rw [hgradFun]
  have hfderivCD : ContDiff ℝ 1 (fderiv ℝ f) := hu.fderiv_right (m := 1) (by norm_num)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) x.p :=
    (hfderivCD.differentiable (by norm_num)).differentiableAt
  have heval : fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
      x.p (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x.p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hfderiv (differentiableAt_const (EuclideanSpace.single i 1))]
    simp
  rw [heval]
  rfl

private theorem cuspWeakBarrierDifferenceTestLapPAsSumFDeriv {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, fderiv ℝ
        (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
          (cuspWeakBarrierDifferencePDirection i) := by
  have hB₂ : ∀ y ∈ (Set.univ : Set (Phase d)),
      ContDiff ℝ 2 (fun p : Pos d => φ (Phase.mk y.q p)) := by
    intro y hy
    have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk y.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (y.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact (hφ.comp hmap).of_le (by norm_num)
  rw [cuspWeakBarrierDifferenceLapPAsSumFDeriv (hB₂ x (Set.mem_univ x))]
  apply Finset.sum_congr rfl
  intro i hi
  let F : Phase d → ℝ := fun y => GKEK.gradP (fun z => φ z.2) (0, y) i
  have hF : DifferentiableAt ℝ F x :=
    (cuspWeakBarrierDifferenceTestGradPContDiff hφ i).differentiable (by simp) x
  have hpartial : fderiv ℝ (fun p : Pos d => F (Phase.mk x.q p)) x.p
      (EuclideanSpace.single i 1) =
      GKEK.gradP (fun z => F z.2) (0, x) i := by
    change fderiv ℝ (fun p : Pos d => F (Phase.mk x.q p)) x.p
        (EuclideanSpace.single i 1) =
      gradient (fun p : Pos d => F (Phase.mk x.q p)) x.p i
    calc
      fderiv ℝ (fun p : Pos d => F (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) =
          inner ℝ (gradient (fun p : Pos d => F (Phase.mk x.q p)) x.p)
            (EuclideanSpace.single i 1) := inner_gradient_left.symm
      _ = gradient (fun p : Pos d => F (Phase.mk x.q p)) x.p i := by
        rw [EuclideanSpace.inner_single_right]
        simp
  rw [hpartial]
  exact cuspWeakBarrierDifferencePDerivativeAt hF i

private theorem cuspWeakBarrierDifferenceTestLapPContDiff {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) := by
  have hterm (i : Fin d) : ContDiff ℝ ∞ (fun x : Phase d =>
      fderiv ℝ (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakBarrierDifferencePDirection i)) := by
    exact ((cuspWeakBarrierDifferenceTestGradPContDiff hφ i).contDiff_fderiv_apply
      (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hsum : ContDiff ℝ ∞ (fun x : Phase d => ∑ i : Fin d,
      fderiv ℝ (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakBarrierDifferencePDirection i)) := by
    simpa using ContDiff.sum (s := Finset.univ) (fun i hi => hterm i)
  have heq : (fun x : Phase d => GKEK.lapP (fun z => φ z.2) (0, x)) =
      fun x => ∑ i : Fin d,
        fderiv ℝ (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
          (cuspWeakBarrierDifferencePDirection i) := by
    funext x
    exact cuspWeakBarrierDifferenceTestLapPAsSumFDeriv hφ x
  rw [heq]
  exact hsum

private theorem cuspWeakBarrierDifferenceTestLapPSupport {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    Function.support (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) ⊆ tsupport φ := by
  intro x hx
  by_contra hxφ
  have hnotGrad (i : Fin d) :
      x ∉ tsupport (fun y => GKEK.gradP (fun z => φ z.2) (0, y) i) := by
    intro hxi
    exact hxφ (cuspWeakBarrierDifferenceTestGradPSupport hφ i hxi)
  have hderivZero (i : Fin d) : fderiv ℝ
      (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakBarrierDifferencePDirection i) = 0 := by
    have hnotDeriv : x ∉ tsupport (fun y : Phase d => fderiv ℝ
        (fun z : Phase d => GKEK.gradP (fun w => φ w.2) (0, z) i) y
          (cuspWeakBarrierDifferencePDirection i)) := by
      intro hxi
      exact hnotGrad i (tsupport_fderiv_apply_subset ℝ
        (cuspWeakBarrierDifferencePDirection i) hxi)
    by_contra hne
    exact hnotDeriv (subset_tsupport _ (Function.mem_support.mpr hne))
  have hlapZero : GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
    rw [cuspWeakBarrierDifferenceTestLapPAsSumFDeriv hφ x]
    simp [hderivZero]
  exact (Function.mem_support.mp hx) hlapZero

private theorem cuspWeakBarrierDifferenceTestGradQZeroOutside {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phase d)
    (hx : x ∉ tsupport φ) : GKEK.gradQ (fun z => φ z.2) (0, x) = 0 := by
  ext i
  have hnot : x ∉ tsupport (fun y => GKEK.gradQ (fun z => φ z.2) (0, y) i) := by
    intro hxi
    exact hx (cuspWeakBarrierDifferenceTestGradQSupport hφ i hxi)
  exact image_eq_zero_of_notMem_tsupport
    (f := fun y : Phase d => GKEK.gradQ (fun z => φ z.2) (0, y) i) hnot

private theorem cuspWeakBarrierDifferenceTestGradPZeroOutside {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phase d)
    (hx : x ∉ tsupport φ) : GKEK.gradP (fun z => φ z.2) (0, x) = 0 := by
  ext i
  have hnot : x ∉ tsupport (fun y => GKEK.gradP (fun z => φ z.2) (0, y) i) := by
    intro hxi
    exact hx (cuspWeakBarrierDifferenceTestGradPSupport hφ i hxi)
  exact image_eq_zero_of_notMem_tsupport
    (f := fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) hnot

private theorem cuspWeakBarrierDifferenceTestLapPZeroOutside {d : ℕ}
    {φ : Phase d → ℝ} (hφ : ContDiff ℝ ∞ φ) (x : Phase d)
    (hx : x ∉ tsupport φ) : GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
  have htsupport : tsupport (fun y => GKEK.lapP (fun z => φ z.2) (0, y)) ⊆ tsupport φ := by
    change closure (Function.support (fun y => GKEK.lapP (fun z => φ z.2) (0, y))) ⊆
      tsupport φ
    exact closure_minimal (cuspWeakBarrierDifferenceTestLapPSupport hφ)
      (isClosed_tsupport φ)
  have hxLap : x ∉ tsupport (fun y : Phase d => GKEK.lapP (fun z => φ z.2) (0, y)) :=
    fun h => hx (htsupport h)
  exact image_eq_zero_of_notMem_tsupport
    (f := fun y : Phase d => GKEK.lapP (fun z => φ z.2) (0, y)) hxLap

private theorem cuspWeakBarrierDifferenceAbsSumFour
    (a b c e : ℝ) : |a + b + c + e| ≤ |a| + |b| + |c| + |e| := by
  have h1 := abs_add_le a b
  have h2 := abs_add_le (a + b) c
  have h3 := abs_add_le (a + b + c) e
  nlinarith [h1, h2, h3]

private theorem cuspWeakBarrierDifferenceGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U) (K : Set (Pos d))
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, DifferentiableAt ℝ U q → ‖gradient U q‖ ≤ C := by
  classical
  have hweakData : TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ U
      (fderiv ℝ U) ∧
      gradient U = fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q) := by
    refine ⟨hU.locallyLipschitzOn.hasWeakFDerivOn_fderiv, ?_⟩
    funext q
    rfl
  let L : {x // x ∈ K} → ℝ≥0 := fun x => Classical.choose (hU (x : Pos d))
  let T : {x // x ∈ K} → Set (Pos d) := fun x =>
    Classical.choose (Classical.choose_spec (hU (x : Pos d)))
  have hT (x : {x // x ∈ K}) : T x ∈ 𝓝 (x : Pos d) :=
    (Classical.choose_spec (Classical.choose_spec (hU (x : Pos d)))).1
  have hLipT (x : {x // x ∈ K}) : LipschitzOnWith (L x) U (T x) :=
    (Classical.choose_spec (Classical.choose_spec (hU (x : Pos d)))).2
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (Metric.mem_nhds_iff.mp (hT x))
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).1
  have hball (x : {x // x ∈ K}) : Metric.ball (x : Pos d) (r x) ⊆ T x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).2
  have hbound (x : {x // x ∈ K}) (y : Pos d)
      (hy : y ∈ Metric.ball (x : Pos d) (r x)) (hUy : DifferentiableAt ℝ U y) :
      ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [congrFun hweakData.2 y]
    calc
      ‖(InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U y)‖ =
          ‖fderiv ℝ U y‖ := (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
      _ ≤ (L x : ℝ) := hUy.hasFDerivAt.le_of_lipschitzOn
        (Metric.isOpen_ball.mem_nhds hy) ((hLipT x).mono (hball x))
  obtain ⟨S₀, hS₀⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Pos d) (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨∑ x ∈ S₀, max (L x : ℝ) 0, Finset.sum_nonneg fun x _ => le_max_right _ _,
    fun q hq hUq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS₀ hq) with ⟨x, hxS₀, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx hUq
    _ ≤ max (L x : ℝ) 0 := le_max_left _ _
    _ ≤ ∑ x ∈ S₀, max (L x : ℝ) 0 :=
      Finset.single_le_sum (fun y hy => le_max_right (L y : ℝ) 0) hxS₀

private theorem cuspWeakBarrierDifferencePotentialDifferentiableAEPhase {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U) :
    ∀ᵐ x : Phase d ∂(volume : Measure (Phase d)), DifferentiableAt ℝ U x.q := by
  have hq : ∀ᵐ q : Pos d ∂(volume : Measure (Pos d)), DifferentiableAt ℝ U q := by
    have h := hU.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := (volume : Measure (Pos d))) (s := (Set.univ : Set (Pos d))) isOpen_univ
    filter_upwards [h] with q hq
    exact hq (Set.mem_univ q)
  let P : Pos d × Pos d → Prop := fun z => DifferentiableAt ℝ U z.1
  have hPmeas : MeasurableSet {z : Pos d × Pos d | P z} :=
    (measurableSet_of_differentiableAt ℝ U).preimage measurable_fst
  have hfst : MeasureTheory.QuasiMeasurePreserving
      (Prod.fst : Pos d × Pos d → Pos d) (volume.prod volume) volume :=
    MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hprod : ∀ᵐ z : Pos d × Pos d ∂(volume.prod volume), P z := by
    simpa [P] using hfst.ae hq
  have hmp : MeasurePreserving (WithLp.ofLp : Phase d → Pos d × Pos d)
      volume (volume.prod volume) := by
    have hp := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
    refine ⟨hp.measurable, ?_⟩
    calc
      volume.map (WithLp.ofLp : Phase d → Pos d × Pos d) = volume := hp.map_eq
      _ = volume.prod volume := Measure.volume_eq_prod (Pos d) (Pos d)
  have hprodMap : ∀ᵐ z : Pos d × Pos d ∂(volume.map (WithLp.ofLp :
      Phase d → Pos d × Pos d)), P z := by
    rw [hmp.map_eq]
    exact hprod
  have hphase := (ae_map_iff hmp.measurable.aemeasurable hPmeas).mp hprodMap
  simpa [P, Phase.q] using hphase

private theorem cuspWeakBarrierDifferenceOperatorData {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U) {γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) (φ : Phase d → ℝ)
    (hφ : GKEK.IsPhaseTest φ) :
    let O : Phase d → ℝ := fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x
    Measurable O ∧ tsupport O ⊆ tsupport φ ∧
      ∃ C : ℝ, ∀ᵐ x ∂(volume.restrict (tsupport φ)), ‖O x‖ ≤ C := by
  classical
  let K : Set (Phase d) := tsupport φ
  let Kq : Set (Pos d) := Phase.q '' K
  let O : Phase d → ℝ := fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x
  have hK : IsCompact K := hφ.2
  have hKq : IsCompact Kq := hK.image (WithLp.continuous_fst 2 (Pos d) (Pos d))
  obtain ⟨CU, hCU, hCUbound⟩ :=
    cuspWeakBarrierDifferenceGradientBoundOnCompact U hU Kq hKq
  have hUdiff := cuspWeakBarrierDifferencePotentialDifferentiableAEPhase U hU
  have hpcont : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  have hqcont := cuspWeakBarrierDifferenceTestGradQContinuous hφ.1
  have hgcont := cuspWeakBarrierDifferenceTestGradPContinuous hφ.1
  have hlapcont := (cuspWeakBarrierDifferenceTestLapPContDiff hφ.1).continuous
  have hGradUM : Measurable (fun x : Phase d => gradient U x.q) := by
    exact (TauCeti.measurable_gradient U).comp
      (WithLp.continuous_fst 2 (Pos d) (Pos d)).measurable
  obtain ⟨Bp₀, hBp₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm.comp hpcont).continuousOn
  obtain ⟨Bq₀, hBq₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm.comp hqcont).continuousOn
  obtain ⟨Bg₀, hBg₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_norm.comp hgcont).continuousOn
  obtain ⟨Bφ₀, hBφ₀⟩ := hK.exists_bound_of_continuousOn
    (continuous_abs.comp hφ.1.continuous).continuousOn
  obtain ⟨BΔ₀, hBΔ₀⟩ :=
    hK.exists_bound_of_continuousOn (continuous_abs.comp hlapcont).continuousOn
  let Bp : ℝ := |Bp₀|
  let Bq : ℝ := |Bq₀|
  let Bg : ℝ := |Bg₀|
  let Bφ : ℝ := |Bφ₀|
  let BΔ : ℝ := |BΔ₀|
  have hBp : 0 ≤ Bp := abs_nonneg _
  have hBq : 0 ≤ Bq := abs_nonneg _
  have hBg : 0 ≤ Bg := abs_nonneg _
  have hBφ : 0 ≤ Bφ := abs_nonneg _
  have hBΔ : 0 ≤ BΔ := abs_nonneg _
  have hgradQm : Measurable (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x)) :=
    hqcont.measurable
  have hgradPm : Measurable (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x)) :=
    hgcont.measurable
  have hlapm : Measurable (fun x : Phase d => GKEK.lapP (fun z => φ z.2) (0, x)) :=
    hlapcont.measurable
  have hφm : Measurable φ := hφ.1.continuous.measurable
  have hpm : Measurable (fun x : Phase d => x.p) := hpcont.measurable
  have hOeq (x : Phase d) : O x =
      inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
        inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => φ z.2) (0, x)) -
        γ * (d : ℝ) * φ x - γ * ε * GKEK.lapP (fun z => φ z.2) (0, x) := by
    simp [O, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
    ring
  have hOmeas : Measurable O := by
    rw [show O = fun x =>
      inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
        inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => φ z.2) (0, x)) -
        γ * (d : ℝ) * φ x - γ * ε * GKEK.lapP (fun z => φ z.2) (0, x) from funext hOeq]
    exact (((hpm.inner hgradQm).sub
      ((hGradUM.add (hpm.const_smul γ)).inner hgradPm)).sub
        (hφm.const_mul (γ * (d : ℝ)))).sub (hlapm.const_mul (γ * ε))
  have hOzero (x : Phase d) (hx : x ∉ K) : O x = 0 := by
    have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have hqzero := cuspWeakBarrierDifferenceTestGradQZeroOutside hφ.1 x hx
    have hpzero := cuspWeakBarrierDifferenceTestGradPZeroOutside hφ.1 x hx
    have hlapzero := cuspWeakBarrierDifferenceTestLapPZeroOutside hφ.1 x hx
    simp [O, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint, hφx, hqzero, hpzero, hlapzero]
  have hOsupp : tsupport O ⊆ K := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
    by_contra hnot
    exact hx (hOzero x hnot)
  have hgradUbound (x : Phase d) (hx : x ∈ K)
      (hUx : DifferentiableAt ℝ U x.q) : ‖gradient U x.q‖ ≤ CU :=
    hCUbound x.q ⟨x, hx, rfl⟩ hUx
  have hpbound (x : Phase d) (hx : x ∈ K) : ‖x.p‖ ≤ Bp := by
    calc
      ‖x.p‖ = ‖‖x.p‖‖ := by simp
      _ ≤ Bp₀ := hBp₀ x hx
      _ ≤ Bp := by dsimp [Bp]; exact le_abs_self _
  have hqbound (x : Phase d) (hx : x ∈ K) :
      ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ ≤ Bq := by
    calc
      ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ =
          ‖‖GKEK.gradQ (fun z => φ z.2) (0, x)‖‖ := by simp
      _ ≤ Bq₀ := hBq₀ x hx
      _ ≤ Bq := by dsimp [Bq]; exact le_abs_self _
  have hgbound (x : Phase d) (hx : x ∈ K) :
      ‖GKEK.gradP (fun z => φ z.2) (0, x)‖ ≤ Bg := by
    calc
      ‖GKEK.gradP (fun z => φ z.2) (0, x)‖ =
          ‖‖GKEK.gradP (fun z => φ z.2) (0, x)‖‖ := by simp
      _ ≤ Bg₀ := hBg₀ x hx
      _ ≤ Bg := by dsimp [Bg]; exact le_abs_self _
  have hφbound (x : Phase d) (hx : x ∈ K) : |φ x| ≤ Bφ := by
    calc
      |φ x| = ‖|φ x|‖ := by simp
      _ ≤ Bφ₀ := hBφ₀ x hx
      _ ≤ Bφ := by dsimp [Bφ]; exact le_abs_self _
  have hΔbound (x : Phase d) (hx : x ∈ K) :
      |GKEK.lapP (fun z => φ z.2) (0, x)| ≤ BΔ := by
    calc
      |GKEK.lapP (fun z => φ z.2) (0, x)| =
          ‖|GKEK.lapP (fun z => φ z.2) (0, x)|‖ := by simp
      _ ≤ BΔ₀ := hBΔ₀ x hx
      _ ≤ BΔ := by dsimp [BΔ]; exact le_abs_self _
  let CO : ℝ := Bp * Bq + (CU + γ * Bp) * Bg + γ * (d : ℝ) * Bφ + γ * ε * BΔ
  have hCO : 0 ≤ CO := by dsimp [CO]; positivity
  have hforceNorm (x : Phase d) (hx : x ∈ K) (hUx : DifferentiableAt ℝ U x.q) :
      ‖gradient U x.q + γ • x.p‖ ≤ CU + γ * Bp := by
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + γ * ‖x.p‖ := by rw [norm_smul, Real.norm_of_nonneg hγ.le]
      _ ≤ CU + γ * Bp := add_le_add (hgradUbound x hx hUx)
        (mul_le_mul_of_nonneg_left (hpbound x hx) hγ.le)
  have htransport (x : Phase d) (hx : x ∈ K) :
      |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x))| ≤ Bp * Bq := by
    calc
      |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x))| ≤
          ‖x.p‖ * ‖GKEK.gradQ (fun z => φ z.2) (0, x)‖ := abs_real_inner_le_norm _ _
      _ ≤ Bp * Bq := mul_le_mul (hpbound x hx) (hqbound x hx)
        (norm_nonneg _) hBp
  have hdrift (x : Phase d) (hx : x ∈ K) (hUx : DifferentiableAt ℝ U x.q) :
      |inner ℝ (gradient U x.q + γ • x.p)
        (GKEK.gradP (fun z => φ z.2) (0, x))| ≤ (CU + γ * Bp) * Bg := by
    calc
      |inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun z => φ z.2) (0, x))| ≤
          ‖gradient U x.q + γ • x.p‖ *
            ‖GKEK.gradP (fun z => φ z.2) (0, x)‖ := abs_real_inner_le_norm _ _
      _ ≤ (CU + γ * Bp) * Bg := mul_le_mul (hforceNorm x hx hUx) (hgbound x hx)
        (norm_nonneg _) (by positivity)
  have hzeroth (x : Phase d) (hx : x ∈ K) :
      |γ * (d : ℝ) * φ x| ≤ γ * (d : ℝ) * Bφ := by
    have hdγ : 0 ≤ γ * (d : ℝ) := mul_nonneg hγ.le (Nat.cast_nonneg d)
    calc
      |γ * (d : ℝ) * φ x| = γ * (d : ℝ) * |φ x| := by rw [abs_mul, abs_of_nonneg hdγ]
      _ ≤ γ * (d : ℝ) * Bφ := mul_le_mul_of_nonneg_left (hφbound x hx) hdγ
  have hdiffusion (x : Phase d) (hx : x ∈ K) :
      |γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| ≤ γ * ε * BΔ := by
    have hγε : 0 ≤ γ * ε := mul_nonneg hγ.le hε.le
    calc
      |γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| =
          γ * ε * |GKEK.lapP (fun z => φ z.2) (0, x)| := by rw [abs_mul, abs_of_nonneg hγε]
      _ ≤ γ * ε * BΔ := mul_le_mul_of_nonneg_left (hΔbound x hx) hγε
  have hObound (x : Phase d) (hx : x ∈ K)
      (hUx : DifferentiableAt ℝ U x.q) : |O x| ≤ CO := by
    rw [hOeq x]
    calc
      |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)) -
          inner ℝ (gradient U x.q + γ • x.p)
            (GKEK.gradP (fun z => φ z.2) (0, x)) -
          γ * (d : ℝ) * φ x - γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| ≤
          |inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x))| +
            |inner ℝ (gradient U x.q + γ • x.p)
              (GKEK.gradP (fun z => φ z.2) (0, x))| +
            |γ * (d : ℝ) * φ x| +
            |γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)| := by
        simpa [sub_eq_add_neg, abs_neg, add_assoc] using
          cuspWeakBarrierDifferenceAbsSumFour
            (inner ℝ x.p (GKEK.gradQ (fun z => φ z.2) (0, x)))
            (-inner ℝ (gradient U x.q + γ • x.p)
              (GKEK.gradP (fun z => φ z.2) (0, x)))
            (-(γ * (d : ℝ) * φ x))
            (-(γ * ε * GKEK.lapP (fun z => φ z.2) (0, x)))
      _ ≤ CO := by
        have h1 := htransport x hx
        have h2 := hdrift x hx hUx
        have h3 := hzeroth x hx
        have h4 := hdiffusion x hx
        dsimp [CO]
        nlinarith [h1, h2, h3, h4]
  refine ⟨hOmeas, ?_, ?_⟩
  · simpa [O, K] using hOsupp
  · refine ⟨CO, ?_⟩
    rw [ae_restrict_iff' hK.measurableSet]
    filter_upwards [hUdiff] with x hxU hxK
    simpa only [Real.norm_eq_abs] using hObound x hxK hxU

private noncomputable def cuspWeakBarrierDifferenceMomentumDirection {d : ℕ}
    (i : Fin d) : Phase d := Phase.mk 0 (EuclideanSpace.single i 1)

private theorem cuspWeakBarrierDifferencePartialEq {d : ℕ} (φ : Phase d → ℝ)
    (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      fderiv ℝ φ x (cuspWeakBarrierDifferenceMomentumDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let L : Pos d →ₗ[ℝ] Phase d :=
    (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).symm.toLinearMap.comp
      (LinearMap.inr ℝ (Pos d) (Pos d))
  have hmap (p : Pos d) : Phase.mk x.q p = L p + Phase.mk x.q 0 := by
    change WithLp.toLp 2 (x.q, p) =
      WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
    rw [← WithLp.toLp_add]
    congr 1
    ext <;> simp
  let A : Pos d →ᵃ[ℝ] Phase d := AffineMap.mk'
    (fun p => Phase.mk x.q p) L 0 (by intro p; simpa using hmap p)
  have hAc : ContDiff ℝ 1 (A : Pos d → Phase d) :=
    (⟨A, A.continuous_of_finiteDimensional⟩ : Pos d →ᴬ[ℝ] Phase d).contDiff
  let pslice : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    simpa [Function.comp_def, A, pslice] using hφ.comp hAc
  have hpd : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  have hphase : DifferentiableAt ℝ φ x :=
    (hφ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hpd0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hpd.hasFDerivAt
    simpa [Function.comp_def] using hpd0.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun t : ℝ => φ (x + t • cuspWeakBarrierDifferenceMomentumDirection i))
      (fderiv ℝ φ x (cuspWeakBarrierDifferenceMomentumDirection i)) 0 :=
    hphase.hasFDerivAt.hasLineDerivAt (cuspWeakBarrierDifferenceMomentumDirection i)
  have hphaseCoord (t : ℝ) :
      Phase.mk x.q (x.p + t • e) = x + t • cuspWeakBarrierDifferenceMomentumDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierDifferenceMomentumDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun t : ℝ => pslice (x.p + t • e)) =
      fun t => φ (x + t • cuspWeakBarrierDifferenceMomentumDirection i) := by
    funext t
    exact congrArg φ (hphaseCoord t)
  have hline : GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (cuspWeakBarrierDifferenceMomentumDirection i) := by
    rw [GKEK.phaseMomentumPartial]
    change fderiv ℝ pslice x.p e =
      lineDeriv ℝ φ x (cuspWeakBarrierDifferenceMomentumDirection i)
    rw [lineDeriv, ← hfun]
    exact hcoord.deriv.symm
  rw [hline]
  exact hphase.lineDeriv_eq_fderiv

private theorem cuspWeakBarrierDifferencePartialZero {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) (x : Phase d)
    (hx : x ∉ tsupport φ) : GKEK.phaseMomentumPartial φ i x = 0 := by
  rw [cuspWeakBarrierDifferencePartialEq φ hφ i x]
  have hzero : φ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    notMem_tsupport_iff_eventuallyEq.mp hx
  have hfd : fderiv ℝ φ x = 0 := by simpa using hzero.fderiv_eq
  exact congrArg (fun T : Phase d →L[ℝ] ℝ => T
    (cuspWeakBarrierDifferenceMomentumDirection i)) hfd

private theorem cuspWeakBarrierDifferencePartialContinuous {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    Continuous (fun x => GKEK.phaseMomentumPartial φ i x) := by
  have heq : (fun x => GKEK.phaseMomentumPartial φ i x) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierDifferenceMomentumDirection i) :=
    funext fun x => cuspWeakBarrierDifferencePartialEq φ hφ i x
  rw [heq]
  exact (hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const

private theorem cuspWeakBarrierDifferenceIntegrableMulContinuous {d : ℕ}
    {S : Set (Phase d)} (hS : IsOpen S) {u ψ : Phase d → ℝ}
    (hu : LocallyIntegrableOn u S volume) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (hψS : tsupport ψ ⊆ S) :
    IntegrableOn (fun x => u x * ψ x) S volume := by
  have hloc : LocallyIntegrableOn (fun x => u x * ψ x) S volume :=
    hu.mul_continuousOn hψ.continuousOn hS.isLocallyClosed
  have hK : IntegrableOn (fun x => u x * ψ x) (tsupport ψ) volume :=
    hloc.integrableOn_compact_subset hψS hψc
  have hsupp : Function.support (fun x => u x * ψ x) ⊆ tsupport ψ := fun x hx =>
    subset_tsupport ψ (fun h0 => hx (by simp [h0]))
  exact (hK.mono_set (Set.inter_subset_right.trans hsupp)).of_inter_support
    hS.measurableSet

set_option linter.style.haveILetI false in
private theorem cuspWeakBarrierDifferenceIntegrableMulOperator {d : ℕ}
    {S : Set (Phase d)} (hS : MeasurableSet S) {u O : Phase d → ℝ}
    (hu : LocallyIntegrableOn u S volume) (hOm : Measurable O)
    {K : Set (Phase d)} (hK : IsCompact K) (hKS : K ⊆ S)
    (hOsupp : Function.support O ⊆ K) (C : ℝ)
    (hC : ∀ᵐ x ∂(volume.restrict K), ‖O x‖ ≤ C) :
    IntegrableOn (fun x => u x * O x) S volume := by
  have huK : IntegrableOn u K volume := hu.integrableOn_compact_subset hKS hK
  have hKfinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  letI cuspWeakBarrierDifferenceOperatorFinite : IsFiniteMeasure
      (volume.restrict K) := hKfinite
  have hOmem : MemLp O ⊤ (volume.restrict K) :=
    MemLp.of_bound hOm.aestronglyMeasurable C hC
  have hprod : Integrable (fun x => O x * u x) (volume.restrict K) :=
    huK.mul_of_top_right hOmem
  have hprod' : IntegrableOn (fun x => u x * O x) K volume :=
    hprod.congr (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hsupp : Function.support (fun x => u x * O x) ⊆ K := fun x hx =>
    hOsupp (fun h0 => hx (by simp [h0]))
  exact (hprod'.mono_set (Set.inter_subset_right.trans hsupp)).of_inter_support hS

set_option linter.style.haveILetI false in
private theorem cuspWeakBarrierDifferenceLocallyIntegrableOfLocallyMemLp {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {f : Phase d → ℝ}
    (hf : GKEK.LocallyMemLpOn volume D f) : LocallyIntegrableOn f D volume := by
  rw [locallyIntegrableOn_iff hD.isLocallyClosed]
  intro K hKD hK
  have hmem := hf K hK hKD
  have hKfinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  letI cuspWeakBarrierDifferenceLocallyFinite : IsFiniteMeasure
      (volume.restrict K) := hKfinite
  exact hmem.integrable (by norm_num)

private theorem cuspWeakBarrierDifferenceComponentLocallyMemLp {d : ℕ}
    {D : Set (Phase d)} {G : Phase d → Pos d}
    (hG : GKEK.LocallyMemLpOn volume D G) (i : Fin d) :
    GKEK.LocallyMemLpOn volume D (fun x => G x i) := fun K hK hKD =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (hG K hK hKD)

set_option linter.style.haveILetI false in
private theorem cuspWeakBarrierDifferenceGradientCombine {d : ℕ} {V : Set (Phase d)}
    {h B₁ B₂ : Phase d → ℝ} {G G₁ G₂ : Phase d → Pos d} (M : ℝ)
    (hhG : GKEK.HasWeakMomentumGradientOn Set.univ h G)
    (h₁G : GKEK.HasWeakMomentumGradientOn V B₁ G₁)
    (h₂G : GKEK.HasWeakMomentumGradientOn V B₂ G₂)
    (hcG : GKEK.HasWeakMomentumGradientOn V (fun _ => M)
      (fun x => GKEK.gradP
        (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2) (0, x))) :
    let z : Phase d → ℝ := fun x => h x - M - B₁ x - B₂ x
    GKEK.HasWeakMomentumGradientOn V z (fun x => G x - G₁ x - G₂ x) := by
  intro z
  have hV : IsOpen V := h₁G.1
  obtain ⟨-, hGm, hhL, hGL, hhI⟩ := hhG
  obtain ⟨-, hG1m, h1L, hG1L, h1I⟩ := h₁G
  obtain ⟨-, hG2m, h2L, hG2L, h2I⟩ := h₂G
  obtain ⟨-, -, hcL, -, hcI⟩ := hcG
  have hhLV : GKEK.LocallyMemLpOn volume V h := fun K hK hKV =>
    hhL K hK (Set.subset_univ _)
  have hGLV : GKEK.LocallyMemLpOn volume V G := fun K hK hKV =>
    hGL K hK (Set.subset_univ _)
  refine ⟨hV, ?_, ?_, ?_, ?_⟩
  · exact ((hGm.mono_measure
      (Measure.restrict_mono (Set.subset_univ V) le_rfl)).sub hG1m).sub hG2m
  · intro K hK hKV
    have hfinite : IsFiniteMeasure (volume.restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    letI cuspWeakBarrierDifferenceMemLpFinite : IsFiniteMeasure
        (volume.restrict K) := hfinite
    exact ((hhLV K hK hKV).sub (memLp_const M)).sub (h1L K hK hKV) |>.sub
      (h2L K hK hKV)
  · intro K hK hKV
    exact ((hGLV K hK hKV).sub (hG1L K hK hKV)).sub (hG2L K hK hKV)
  · intro φ hφ hφV i
    have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by norm_num)
    have hψc := cuspWeakBarrierDifferencePartialContinuous φ hφ1 i
    have hψzero : ∀ x, x ∉ tsupport φ →
        GKEK.phaseMomentumPartial φ i x = 0 := fun x hx =>
      cuspWeakBarrierDifferencePartialZero φ hφ1 i x hx
    have hψsupp : tsupport (fun x => GKEK.phaseMomentumPartial φ i x) ⊆ tsupport φ := by
      refine closure_minimal (fun x hx => ?_) (isClosed_tsupport φ)
      by_contra hnot
      exact hx (hψzero x hnot)
    have hψcomp : HasCompactSupport (fun x => GKEK.phaseMomentumPartial φ i x) :=
      hφ.2.of_isClosed_subset (isClosed_tsupport _) hψsupp
    have hψV : tsupport (fun x => GKEK.phaseMomentumPartial φ i x) ⊆ V :=
      hψsupp.trans hφV
    have hI : ∀ u : Phase d → ℝ, LocallyIntegrableOn u V volume →
        IntegrableOn (fun x => u x * GKEK.phaseMomentumPartial φ i x) V volume :=
      fun u hu => cuspWeakBarrierDifferenceIntegrableMulContinuous hV hu hψc hψcomp hψV
    have hJ : ∀ u : Phase d → ℝ, LocallyIntegrableOn u V volume →
        IntegrableOn (fun x => u x * φ x) V volume :=
      fun u hu => cuspWeakBarrierDifferenceIntegrableMulContinuous hV hu hφ.1.continuous
        hφ.2 hφV
    have hhV : LocallyIntegrableOn h V volume :=
      cuspWeakBarrierDifferenceLocallyIntegrableOfLocallyMemLp hV hhLV
    have hbV1 : LocallyIntegrableOn B₁ V volume :=
      cuspWeakBarrierDifferenceLocallyIntegrableOfLocallyMemLp hV h1L
    have hbV2 : LocallyIntegrableOn B₂ V volume :=
      cuspWeakBarrierDifferenceLocallyIntegrableOfLocallyMemLp hV h2L
    have hgV : ∀ G' : Phase d → Pos d, GKEK.LocallyMemLpOn volume V G' →
        LocallyIntegrableOn (fun x => G' x i) V volume := fun G' hG' =>
      cuspWeakBarrierDifferenceLocallyIntegrableOfLocallyMemLp hV
        (cuspWeakBarrierDifferenceComponentLocallyMemLp hG' i)
    have eh : ∫ x in V, h x * GKEK.phaseMomentumPartial φ i x ∂volume =
        -∫ x in V, G x i * φ x ∂volume := by
      have hhI := hhI φ hφ (Set.subset_univ _) i
      rw [Measure.restrict_univ] at hhI
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · exact hhI
      · intro x hx
        have hφx : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h' => hx (hφV h'))
        simp [hφx]
      · intro x hx
        rw [hψzero x (fun h' => hx (hφV h')), mul_zero]
    have ec : ∫ x in V, M * GKEK.phaseMomentumPartial φ i x ∂volume = 0 := by
      have hcI := hcI φ hφ hφV i
      have hz : ∀ x, (GKEK.gradP
          (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2) (0, x)) i = 0 :=
        fun x => by simp [GKEK.gradP]
      simpa [hz] using hcI
    have e1 := h1I φ hφ hφV i
    have e2 := h2I φ hφ hφV i
    have iH := hI h hhV
    have iC := hI (fun _ => M) (locallyIntegrableOn_const M)
    have i1 := hI B₁ hbV1
    have i2 := hI B₂ hbV2
    have jG := hJ (fun x => G x i) (hgV G hGLV)
    have jG1 := hJ (fun x => G₁ x i) (hgV G₁ hG1L)
    have jG2 := hJ (fun x => G₂ x i) (hgV G₂ hG2L)
    have iAB : IntegrableOn (fun x => h x * GKEK.phaseMomentumPartial φ i x -
        M * GKEK.phaseMomentumPartial φ i x) V volume := iH.sub iC
    have iABC : IntegrableOn (fun x => h x * GKEK.phaseMomentumPartial φ i x -
        M * GKEK.phaseMomentumPartial φ i x - B₁ x * GKEK.phaseMomentumPartial φ i x)
        V volume := iAB.sub i1
    have jAB : IntegrableOn (fun x => G x i * φ x - G₁ x i * φ x) V volume := jG.sub jG1
    calc
      ∫ x in V, z x * GKEK.phaseMomentumPartial φ i x ∂volume =
          ∫ x in V, (h x * GKEK.phaseMomentumPartial φ i x -
            M * GKEK.phaseMomentumPartial φ i x - B₁ x * GKEK.phaseMomentumPartial φ i x -
            B₂ x * GKEK.phaseMomentumPartial φ i x) ∂volume := by
        congr 1
        funext x
        simp only [z]
        ring
      _ = ((∫ x in V, h x * GKEK.phaseMomentumPartial φ i x ∂volume) -
            ∫ x in V, M * GKEK.phaseMomentumPartial φ i x ∂volume) -
            (∫ x in V, B₁ x * GKEK.phaseMomentumPartial φ i x ∂volume) -
            ∫ x in V, B₂ x * GKEK.phaseMomentumPartial φ i x ∂volume := by
        rw [integral_sub iABC i2, integral_sub iAB i1, integral_sub iH iC]
      _ = -∫ x in V, (G x - G₁ x - G₂ x) i * φ x ∂volume := by
        rw [eh, ec, e1, e2]
        have hsplit : ∫ x in V, (G x - G₁ x - G₂ x) i * φ x ∂volume =
            ((∫ x in V, G x i * φ x ∂volume) - ∫ x in V, G₁ x i * φ x ∂volume) -
              ∫ x in V, G₂ x i * φ x ∂volume := by
          have heq : (fun x => (G x - G₁ x - G₂ x) i * φ x) =
              fun x => G x i * φ x - G₁ x i * φ x - G₂ x i * φ x := by
            funext x
            simp only [PiLp.sub_apply]
            ring
          rw [heq, integral_sub jAB jG2, integral_sub jG jG1]
        rw [hsplit]
        ring

private theorem cuspWeakBarrierDifferenceEquationCombine {d : ℕ} {Ω V D : Set (Phase d)}
    (hΩ : IsOpen Ω) (hΩV : Ω ⊆ V) (hΩD : Ω ⊆ D)
    {U : Pos d → ℝ} (hU : LocallyLipschitz U) {γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε) {h B₁ B₂ f₁ f₂ : Phase d → ℝ} (M : ℝ)
    (hhEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε h 0)
    (h₁Eq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε B₁ f₁)
    (h₂Eq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε B₂ f₂)
    (hcEq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε (fun _ => M)
      (fun x => -GKEK.generator U γ ε
        (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2) (0, x)))
    (_hgen : ∀ x, GKEK.generator U γ ε
      (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2) (0, x) = 0) :
    let z : Phase d → ℝ := fun x => h x - M - B₁ x - B₂ x
    GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z
      (fun x => -(f₁ x + f₂ x)) := by
  intro z
  have hV : IsOpen V := h₁Eq.1
  refine ⟨hΩ, ?_, ?_, ?_⟩
  · have hh : LocallyIntegrableOn h Ω volume := hhEq.2.1.mono_set hΩD
    have hb1 : LocallyIntegrableOn B₁ Ω volume := h₁Eq.2.1.mono_set hΩV
    have hb2 : LocallyIntegrableOn B₂ Ω volume := h₂Eq.2.1.mono_set hΩV
    exact ((hh.sub (locallyIntegrableOn_const M)).sub hb1).sub hb2
  · exact ((h₁Eq.2.2.1.mono_set hΩV).add (h₂Eq.2.2.1.mono_set hΩV)).neg
  · intro φ hφ hφΩ
    have hφV : tsupport φ ⊆ V := hφΩ.trans hΩV
    have hφD : tsupport φ ⊆ D := hφΩ.trans hΩD
    obtain ⟨hOm, hOtsupp, C, hCO⟩ :=
      cuspWeakBarrierDifferenceOperatorData U hU hγ hε φ hφ
    have hK : IsCompact (tsupport φ) := hφ.2
    have hOsuppFun : Function.support
        (fun x => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ⊆ tsupport φ := by
      intro x hx
      exact hOtsupp (subset_tsupport _ hx)
    have hOzero : ∀ x, x ∉ tsupport φ →
        -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport
        (f := fun y : Phase d => -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ y)
        (fun h' => hx (hOtsupp h'))
    have hint : ∀ u : Phase d → ℝ, LocallyIntegrableOn u Ω volume →
        IntegrableOn (fun x => u x *
          -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) Ω volume := fun u hu =>
      cuspWeakBarrierDifferenceIntegrableMulOperator hΩ.measurableSet hu hOm hK hφΩ
        hOsuppFun C hCO
    have hshift : ∀ S : Set (Phase d), MeasurableSet S → Ω ⊆ S → ∀ g : Phase d → ℝ,
        (∀ x, x ∉ tsupport φ → g x = 0) →
        ∫ x in S, g x ∂volume = ∫ x in Ω, g x ∂volume := by
      intro S hS hΩS g hg
      exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hΩS
        (fun x hx => hg x (fun hxK => hx.2 (hφΩ hxK)))
    have hOmul : ∀ u : Phase d → ℝ, ∀ x, x ∉ tsupport φ →
        u x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x = 0 :=
      fun u x hx => by rw [hOzero x hx, mul_zero]
    have hφmul : ∀ u : Phase d → ℝ, ∀ x, x ∉ tsupport φ → u x * φ x = 0 :=
      fun u x hx => by
        rw [image_eq_zero_of_notMem_tsupport hx]
        simp
    have hh0 : ∫ x in Ω, h x *
        -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
      have hhEq' := hhEq.2.2.2 φ hφ hφD
      rw [hshift D hhEq.1.measurableSet hΩD _ (hOmul h)] at hhEq'
      simpa using hhEq'
    have hc0 : ∫ x in Ω, M *
        -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume = 0 := by
      have hcEq' := hcEq.2.2.2 φ hφ hφV
      rw [hshift V hV.measurableSet hΩV _ (hOmul (fun _ => M)),
        hshift V hV.measurableSet hΩV _ (hφmul _)] at hcEq'
      simpa [_hgen] using hcEq'
    have hb1 : ∫ x in Ω, B₁ x *
        -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
        ∫ x in Ω, f₁ x * φ x ∂volume := by
      have h₁Eq' := h₁Eq.2.2.2 φ hφ hφV
      rwa [hshift V hV.measurableSet hΩV _ (hOmul B₁),
        hshift V hV.measurableSet hΩV _ (hφmul f₁)] at h₁Eq'
    have hb2 : ∫ x in Ω, B₂ x *
        -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
        ∫ x in Ω, f₂ x * φ x ∂volume := by
      have h₂Eq' := h₂Eq.2.2.2 φ hφ hφV
      rwa [hshift V hV.measurableSet hΩV _ (hOmul B₂),
        hshift V hV.measurableSet hΩV _ (hφmul f₂)] at h₂Eq'
    have iH := hint h (hhEq.2.1.mono_set hΩD)
    have iC := hint (fun _ => M) (locallyIntegrableOn_const M)
    have i1 := hint B₁ (h₁Eq.2.1.mono_set hΩV)
    have i2 := hint B₂ (h₂Eq.2.1.mono_set hΩV)
    have j1 : IntegrableOn (fun x => f₁ x * φ x) Ω volume :=
      cuspWeakBarrierDifferenceIntegrableMulContinuous hΩ
        (h₁Eq.2.2.1.mono_set hΩV) hφ.1.continuous hφ.2 hφΩ
    have j2 : IntegrableOn (fun x => f₂ x * φ x) Ω volume :=
      cuspWeakBarrierDifferenceIntegrableMulContinuous hΩ
        (h₂Eq.2.2.1.mono_set hΩV) hφ.1.continuous hφ.2 hφΩ
    calc
      ∫ x in Ω, z x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume =
          ∫ x in Ω, (h x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
            M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
            B₁ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
            B₂ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume := by
        congr 1
        funext x
        simp only [z]
        ring
      _ = ((∫ x in Ω, h x *
              -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume) -
            ∫ x in Ω, M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume) -
            (∫ x in Ω, B₁ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume) -
            ∫ x in Ω, B₂ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x ∂volume := by
        have iAB : IntegrableOn (fun x => h x *
            -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
            M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) Ω volume := iH.sub iC
        have iABC : IntegrableOn (fun x => h x *
            -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
            M * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x -
            B₁ x * -GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) Ω volume :=
          iAB.sub i1
        rw [integral_sub iABC i2, integral_sub iAB i1, integral_sub iH iC]
      _ = ∫ x in Ω, -(f₁ x + f₂ x) * φ x ∂volume := by
        rw [hh0, hc0, hb1, hb2]
        have hsplit : ∫ x in Ω, -(f₁ x + f₂ x) * φ x ∂volume =
            -(∫ x in Ω, f₁ x * φ x ∂volume) -
              ∫ x in Ω, f₂ x * φ x ∂volume := by
          have heq : (fun x => -(f₁ x + f₂ x) * φ x) =
              fun x => -(f₁ x * φ x) - f₂ x * φ x := by
            funext x
            ring
          have j1' : IntegrableOn (fun x => -(f₁ x * φ x)) Ω volume := j1.neg
          rw [heq, integral_sub j1' j2, integral_neg]
        rw [hsplit]
        ring

set_option linter.style.haveILetI false in
set_option linter.style.longLine false in
/-- The weak comparison step in the proof of Proposition (sh:prop:branches): the difference of the
selector and two barriers has the corresponding weak momentum gradient on `V` and weak generator
equation on `Ω`. -/
theorem cuspWeakBarrierDifference {d : ℕ} {Ω V D : Set (Phase d)}
    (hΩ : IsOpen Ω) (hΩV : Ω ⊆ V) (hΩD : Ω ⊆ D)
    {U : Pos d → ℝ} (hU : LocallyLipschitz U) {γ ε : ℝ}
    (hγ : 0 < γ) (hε : 0 < ε)
    {h B₁ B₂ f₁ f₂ : Phase d → ℝ} {G G₁ G₂ : Phase d → Pos d}
    (M : ℝ) (hhG : GKEK.HasWeakMomentumGradientOn Set.univ h G)
    (h₁G : GKEK.HasWeakMomentumGradientOn V B₁ G₁)
    (h₂G : GKEK.HasWeakMomentumGradientOn V B₂ G₂)
    (hhEq : GKEK.WeakNegativeGeneratorEquationOn .forward D U γ ε h 0)
    (h₁Eq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε B₁ f₁)
    (h₂Eq : GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε B₂ f₂) :
    let z : Phase d → ℝ := fun x => h x - M - B₁ x - B₂ x
    GKEK.HasWeakMomentumGradientOn V z (fun x => G x - G₁ x - G₂ x) ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward Ω U γ ε z
        (fun x => -(f₁ x + f₂ x)) := by
  intro z
  have hV : IsOpen V := h₁G.1
  have hgp : (fun x : Phase d => GKEK.gradP
      (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2) (0, x)) = fun _ => 0 := by
    funext x
    simp [GKEK.gradP]
  obtain ⟨hcG, hcEq, -⟩ := cuspWeakBarrierGeneratorData (V := V) hV
    (B := fun _ => M) (LocallyLipschitz.const M).locallyLipschitzOn
    (fun x _ => contDiff_const)
    (by rw [hgp]; exact (LocallyLipschitz.const 0).locallyLipschitzOn) hU hγ hε
  have hgen : ∀ x,
      GKEK.generator U γ ε (fun w : ℝ × Phase d => (fun _ : Phase d => M) w.2)
        (0, x) = 0 := by
    intro x
    simp [GKEK.generator, GKEK.gradQ, GKEK.gradP, GKEK.lapP]
  exact ⟨cuspWeakBarrierDifferenceGradientCombine M hhG h₁G h₂G hcG,
    cuspWeakBarrierDifferenceEquationCombine hΩ hΩV hΩD hU hγ hε M
      hhEq h₁Eq h₂Eq hcEq hgen⟩



end GKEK.Internal.Cusp

end
