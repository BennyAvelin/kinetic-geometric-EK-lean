/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Foundations.WeakSolutions
public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Frozen.Defs.gradQ
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.lapP
import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierTransportPairing
import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierMomentumDriftPairing
import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierMomentumDiffusion
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.FDeriv.Measurable
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.EMetricSpace.Lipschitz

/-! Support for the weak comparison step in the proof of Proposition (sh:prop:branches), used in the
weak-comparison. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cusp

private noncomputable def cuspWeakBarrierQDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk (EuclideanSpace.single i 1) (0 : Pos d)

private noncomputable def cuspWeakBarrierPDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk (0 : Pos d) (EuclideanSpace.single i 1)

private theorem cuspWeakBarrierQDerivativeAt {d : ℕ} {B : Phase d → ℝ}
    {x : Phase d} (hB : DifferentiableAt ℝ B x) (i : Fin d) :
    GKEK.gradQ (fun z => B z.2) (0, x) i =
      fderiv ℝ B x (cuspWeakBarrierQDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let qslice : Pos d → ℝ := fun q => B (Phase.mk q x.p)
  have hqmapCont : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hqmap : DifferentiableAt ℝ (fun q : Pos d => Phase.mk q x.p) x.q :=
    (hqmapCont.differentiable (by norm_num)).differentiableAt
  have hq : DifferentiableAt ℝ qslice x.q := hB.comp x.q hqmap
  have hcoord (t : ℝ) : Phase.mk (x.q + t • e) x.p =
      x + t • cuspWeakBarrierQDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierQDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ B x (cuspWeakBarrierQDirection i) =
      fderiv ℝ qslice x.q e := by
    have h₁ : HasDerivAt (fun t : ℝ => B (x + t • cuspWeakBarrierQDirection i))
        (fderiv ℝ B x (cuspWeakBarrierQDirection i)) 0 :=
      hB.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
        (fderiv ℝ qslice x.q e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
      have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
          (x.q + (0 : ℝ) • e) := by simpa using hq.hasFDerivAt
      exact hq0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => B (x + t • cuspWeakBarrierQDirection i)) =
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
    _ = fderiv ℝ B x (cuspWeakBarrierQDirection i) := hlineEq.symm

private theorem cuspWeakBarrierPDerivativeAt {d : ℕ} {F : Phase d → ℝ}
    {x : Phase d} (hF : DifferentiableAt ℝ F x) (i : Fin d) :
    GKEK.gradP (fun z => F z.2) (0, x) i =
      fderiv ℝ F x (cuspWeakBarrierPDirection i) := by
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => F (Phase.mk x.q p)
  have hpmapCont : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hpmap : DifferentiableAt ℝ (fun p : Pos d => Phase.mk x.q p) x.p :=
    (hpmapCont.differentiable (by norm_num)).differentiableAt
  have hp : DifferentiableAt ℝ pslice x.p := hF.comp x.p hpmap
  have hcoord (t : ℝ) : Phase.mk x.q (x.p + t • e) =
      x + t • cuspWeakBarrierPDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierPDirection, Phase.mk, Phase.q, Phase.p,
        WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ F x (cuspWeakBarrierPDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt (fun t : ℝ => F (x + t • cuspWeakBarrierPDirection i))
        (fderiv ℝ F x (cuspWeakBarrierPDirection i)) 0 :=
      hF.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => F (x + t • cuspWeakBarrierPDirection i)) =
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
    _ = fderiv ℝ F x (cuspWeakBarrierPDirection i) := hlineEq.symm

private theorem cuspWeakBarrierPhaseQDistance {d : ℕ} (q q' p : Pos d) :
    dist (Phase.mk q p) (Phase.mk q' p) = dist q q' := by
  rw [dist_eq_norm, dist_eq_norm, Phase.mk, Phase.mk, ← WithLp.toLp_sub, Prod.mk_sub_mk,
    sub_self]
  simp

private theorem cuspWeakBarrierPhasePDistance {d : ℕ} (q p p' : Pos d) :
    dist (Phase.mk q p) (Phase.mk q p') = dist p p' := by
  rw [dist_eq_norm, dist_eq_norm, Phase.mk, Phase.mk, ← WithLp.toLp_sub, Prod.mk_sub_mk,
    sub_self]
  simp

private theorem cuspWeakBarrierPhaseQEdist {d : ℕ} (q q' p : Pos d) :
    edist (Phase.mk q p) (Phase.mk q' p) = edist q q' := by
  rw [edist_dist, edist_dist, cuspWeakBarrierPhaseQDistance]

private theorem cuspWeakBarrierPhasePEdist {d : ℕ} (q p p' : Pos d) :
    edist (Phase.mk q p) (Phase.mk q p') = edist p p' := by
  rw [edist_dist, edist_dist, cuspWeakBarrierPhasePDistance]

private theorem cuspWeakBarrierQGradientBoundOnBall {d : ℕ} {B : Phase d → ℝ}
    {x : Phase d} {r : ℝ} {C : NNReal}
    (hLip : LipschitzOnWith C B (Metric.ball x r)) {y : Phase d}
    (hy : y ∈ Metric.ball x (r / 2)) (hBdiff : DifferentiableAt ℝ B y) :
    ‖GKEK.gradQ (fun z => B z.2) (0, y)‖ ≤ (C : ℝ) := by
  let qmap : Pos d → Phase d := fun q => Phase.mk q y.p
  let qslice : Pos d → ℝ := fun q => B (Phase.mk q y.p)
  have hqmap : ContDiff ℝ ∞ qmap := by
    change ContDiff ℝ ∞ (fun q : Pos d => WithLp.toLp 2 (q, y.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hyphase : Phase.mk y.q y.p = y := by
    apply WithLp.ofLp_injective
    change ((WithLp.ofLp y).1, (WithLp.ofLp y).2) = WithLp.ofLp y
    exact Prod.eta _
  have hcenter : qmap y.q ∈ Metric.ball x r := by
    rw [show qmap y.q = y from hyphase]
    apply Metric.mem_ball.mpr
    have hy' := Metric.mem_ball.mp hy
    have hnonneg : 0 ≤ dist y x := dist_nonneg
    have hr : 0 < r := by linarith
    linarith
  have hqNhd : qmap ⁻¹' Metric.ball x r ∈ 𝓝 y.q :=
    hqmap.continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hcenter)
  have hqsliceDiff : DifferentiableAt ℝ qslice y.q :=
    hBdiff.comp y.q (hqmap.differentiable (by norm_num) y.q)
  have hqLip : LipschitzOnWith C qslice (qmap ⁻¹' Metric.ball x r) := by
    intro q hq q' hq'
    have hp := hLip (Set.mem_preimage.mp hq) (Set.mem_preimage.mp hq')
    simpa only [qslice, qmap, cuspWeakBarrierPhaseQEdist] using hp
  change ‖gradient qslice y.q‖ ≤ (C : ℝ)
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact hqsliceDiff.hasFDerivAt.le_of_lipschitzOn hqNhd hqLip

private theorem cuspWeakBarrierCoordinateLipOn {d : ℕ} {G : Phase d → Pos d}
    {s : Set (Phase d)} {C : NNReal} (hLip : LipschitzOnWith C G s) (i : Fin d) :
    LipschitzOnWith
      (‖(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap‖₊ * C)
      (fun x => G x i) s := by
  let π : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  change LipschitzOnWith (‖π‖₊ * C) (fun y => π (G y)) s
  exact π.lipschitzWith.comp_lipschitzOnWith hLip

private theorem cuspWeakBarrierPGradientFDerivBoundOnBall {d : ℕ}
    {G : Phase d → Pos d} {x : Phase d} {r : ℝ} {C : NNReal}
    (hLip : LipschitzOnWith C G (Metric.ball x r)) {y : Phase d}
    (hy : y ∈ Metric.ball x (r / 2)) (i : Fin d)
    (hdiff : DifferentiableAt ℝ (fun p : Pos d => G (Phase.mk y.q p) i) y.p) :
    |GKEK.gradP (fun z => G z.2 i) (0, y) i| ≤
      ((‖(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap‖₊ * C : NNReal) : ℝ) := by
  let pmap : Pos d → Phase d := fun p => Phase.mk y.q p
  let pslice : Pos d → ℝ := fun p => G (Phase.mk y.q p) i
  have hpmap : ContDiff ℝ ∞ pmap := by
    change ContDiff ℝ ∞ (fun p : Pos d => WithLp.toLp 2 (y.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hyphase : Phase.mk y.q y.p = y := by
    apply WithLp.ofLp_injective
    change ((WithLp.ofLp y).1, (WithLp.ofLp y).2) = WithLp.ofLp y
    exact Prod.eta _
  have hcenter : pmap y.p ∈ Metric.ball x r := by
    rw [show pmap y.p = y from hyphase]
    apply Metric.mem_ball.mpr
    have hy' := Metric.mem_ball.mp hy
    have hnonneg : 0 ≤ dist y x := dist_nonneg
    have hr : 0 < r := by linarith
    linarith
  have hpNhd : pmap ⁻¹' Metric.ball x r ∈ 𝓝 y.p :=
    hpmap.continuous.continuousAt.preimage_mem_nhds
      (Metric.isOpen_ball.mem_nhds hcenter)
  have hcoordLip := cuspWeakBarrierCoordinateLipOn hLip i
  have hpLip : LipschitzOnWith
      (‖(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap‖₊ * C)
      pslice (pmap ⁻¹' Metric.ball x r) := by
    intro p hp p' hp'
    have h := hcoordLip (Set.mem_preimage.mp hp) (Set.mem_preimage.mp hp')
    simpa only [pslice, pmap, cuspWeakBarrierPhasePEdist] using h
  have hgrad : ‖gradient pslice y.p‖ ≤
      ((‖(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap‖₊ * C : NNReal) : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact hdiff.hasFDerivAt.le_of_lipschitzOn hpNhd hpLip
  change |(gradient (fun p => (G (Phase.mk y.q p)).ofLp i) y.p).ofLp i| ≤
    ((‖(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap‖₊ * C : NNReal) : ℝ)
  calc
    |(gradient pslice y.p).ofLp i| ≤ ‖gradient pslice y.p‖ := by
      rw [← Real.norm_eq_abs]
      calc
        ‖(gradient pslice y.p).ofLp i‖ =
            |inner ℝ (gradient pslice y.p) (EuclideanSpace.single i 1)| := by
          rw [EuclideanSpace.inner_single_right]
          simp
        _ ≤ ‖gradient pslice y.p‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖gradient pslice y.p‖ := by simp
    _ ≤ ((‖(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap‖₊ * C : NNReal) : ℝ) := hgrad

private theorem cuspWeakBarrierLipschitzBall {d : ℕ} {V : Set (Phase d)}
    (hV : IsOpen V) {E : Type*} [PseudoMetricSpace E] {F : Phase d → E}
    (hF : LocallyLipschitzOn V F)
    {x : Phase d} (hx : x ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : NNReal,
      LipschitzOnWith C F (Metric.ball x r) ∧ Metric.ball x r ⊆ V := by
  obtain ⟨C, s, hs, hLip⟩ := hF hx
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
  obtain ⟨t, ht, htV⟩ := hs
  have ht' : t ∩ V ∈ 𝓝 x := inter_mem ht (hV.mem_nhds hx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ht'
  refine ⟨r, hr, C, hLip.mono (fun y hy => htV (hball hy)), ?_⟩
  intro y hy
  exact (hball hy).2

private theorem cuspWeakBarrierQGradientLocallyBounded {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B) {x : Phase d} (hx : x ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ y ∈ Metric.ball x r, DifferentiableAt ℝ B y →
      ‖GKEK.gradQ (fun z => B z.2) (0, y)‖ ≤ C := by
  obtain ⟨R, hR, C, hLip, -⟩ := cuspWeakBarrierLipschitzBall hV hB hx
  refine ⟨R / 2, by linarith, C, ?_⟩
  intro y hy hBdiff
  exact cuspWeakBarrierQGradientBoundOnBall hLip hy hBdiff

private theorem cuspWeakBarrierLapPAsSumFDeriv {d : ℕ} {u : Phase d → ℝ}
    {x : Phase d} (hu : ContDiff ℝ 2 (fun p : Pos d => u (Phase.mk x.q p))) :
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

private theorem cuspWeakBarrierMomentumTrace {d : ℕ} {V : Set (Phase d)}
    {B : Phase d → ℝ}
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    {x : Phase d} (hx : x ∈ V) :
    GKEK.lapP (fun z => B z.2) (0, x) =
      ∑ i : Fin d, GKEK.gradP
        (fun z => GKEK.gradP (fun w => B w.2) (0, z.2) i) (0, x) i := by
  let f : Pos d → ℝ := fun p => B (Phase.mk x.q p)
  have hf : ContDiff ℝ 2 f := hB₂ x hx
  rw [cuspWeakBarrierLapPAsSumFDeriv hf]
  apply Finset.sum_congr rfl
  intro i hi
  let g : Pos d → ℝ := fun p => GKEK.gradP
    (fun w => B w.2) (0, Phase.mk x.q p) i
  change fderiv ℝ g x.p (EuclideanSpace.single i 1) = gradient g x.p i
  calc
    fderiv ℝ g x.p (EuclideanSpace.single i 1) =
        inner ℝ (gradient g x.p) (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = gradient g x.p i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem cuspWeakBarrierMomentumGradientSliceDifferentiableAt {d : ℕ}
    {V : Set (Phase d)} {B : Phase d → ℝ}
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    {y : Phase d} (hyV : y ∈ V) (i : Fin d) :
    DifferentiableAt ℝ
      (fun p : Pos d => GKEK.gradP (fun w => B w.2) (0, Phase.mk y.q p) i) y.p := by
  let f : Pos d → ℝ := fun p => B (Phase.mk y.q p)
  have hf : ContDiff ℝ 2 f := hB₂ y hyV
  have hgrad : ContDiff ℝ 1 (gradient f) := hf.gradient_right (m := 1) (by norm_num)
  have hcoord : ContDiff ℝ 1 (fun p : Pos d => gradient f p i) := by
    fun_prop
  have heq : (fun p : Pos d => GKEK.gradP
      (fun w => B w.2) (0, Phase.mk y.q p) i) = fun p => gradient f p i := by
    funext p
    rfl
  rw [heq]
  exact (hcoord.differentiable (by norm_num)).differentiableAt

private theorem cuspWeakBarrierLapPLocallyBounded {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hG : LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x)))
    {x : Phase d} (hx : x ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, ∀ y ∈ Metric.ball x r,
      |GKEK.lapP (fun z => B z.2) (0, y)| ≤ C := by
  obtain ⟨R, hR, C, hLip, hRsubV⟩ := cuspWeakBarrierLipschitzBall hV hG hx
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  let C' : ℝ := ∑ i : Fin d,
    ((‖(EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap‖₊ * C : NNReal) : ℝ)
  refine ⟨R / 2, by linarith, C', ?_⟩
  intro y hy
  have hyV : y ∈ V := hRsubV (by
    apply Metric.mem_ball.mpr
    have hy' := Metric.mem_ball.mp hy
    have hRpos : 0 < R := hR
    linarith)
  have htrace := cuspWeakBarrierMomentumTrace hB₂ hyV
  calc
    |GKEK.lapP (fun z => B z.2) (0, y)| =
        |∑ i : Fin d, GKEK.gradP
          (fun z => G z.2 i) (0, y) i| := by rw [htrace]
    _ ≤ ∑ i : Fin d, |GKEK.gradP (fun z => G z.2 i) (0, y) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ C' := by
      dsimp [C']
      exact Finset.sum_le_sum fun i hi =>
        cuspWeakBarrierPGradientFDerivBoundOnBall hLip hy i
          (cuspWeakBarrierMomentumGradientSliceDifferentiableAt hB₂ hyV i)

private theorem cuspWeakBarrierBoundOnCompact {d : ℕ} {K : Set (Phase d)}
    {f : Phase d → ℝ} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ,
      ∀ y ∈ Metric.ball x r, |f y| ≤ C) :
    ∃ C : ℝ, ∀ x ∈ K, |f x| ≤ C := by
  classical
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (hlocal x x.property)
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (hlocal x x.property)).1
  let C : {x // x ∈ K} → ℝ := fun x =>
    Classical.choose ((Classical.choose_spec (hlocal x x.property)).2)
  have hC (x : {x // x ∈ K}) (y : Phase d) (hy : y ∈ Metric.ball (x : Phase d) (r x)) :
      |f y| ≤ C x :=
    (Classical.choose_spec ((Classical.choose_spec (hlocal x x.property)).2)) y hy
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Phase d) (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨∑ x ∈ S, max (C x) 0, fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS hq) with ⟨x, hxS, hqx⟩
  calc
    |f q| ≤ C x := hC x q hqx
    _ ≤ max (C x) 0 := le_max_left _ _
    _ ≤ ∑ x ∈ S, max (C x) 0 :=
      Finset.single_le_sum (fun y hy => le_max_right _ _) hxS

private theorem cuspWeakBarrierBoundOnCompactAt {E : Type*} [PseudoMetricSpace E]
    {K : Set E} {P : E → Prop} {f : E → ℝ} (hK : IsCompact K)
    (hlocal : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ,
      ∀ y ∈ Metric.ball x r, P y → f y ≤ C) :
    ∃ C : ℝ, ∀ x ∈ K, P x → f x ≤ C := by
  classical
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (hlocal x x.property)
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (hlocal x x.property)).1
  let C : {x // x ∈ K} → ℝ := fun x =>
    Classical.choose ((Classical.choose_spec (hlocal x x.property)).2)
  have hC (x : {x // x ∈ K}) (y : E)
      (hy : y ∈ Metric.ball (x : E) (r x)) (hPy : P y) : f y ≤ C x :=
    (Classical.choose_spec ((Classical.choose_spec (hlocal x x.property)).2)) y hy hPy
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : E) (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨∑ x ∈ S, max (C x) 0, fun q hq hPq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS hq) with ⟨x, hxS, hqx⟩
  calc
    f q ≤ C x := hC x q hqx hPq
    _ ≤ max (C x) 0 := le_max_left _ _
    _ ≤ ∑ x ∈ S, max (C x) 0 :=
      Finset.single_le_sum (fun y hy => le_max_right _ _) hxS

private theorem cuspWeakBarrierPotentialWeakGradientData {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U) :
    TauCeti.HasWeakFDerivOn volume ⟨Set.univ, isOpen_univ⟩ U (fderiv ℝ U) ∧
      gradient U = fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U q) := by
  refine ⟨hU.locallyLipschitzOn.hasWeakFDerivOn_fderiv, ?_⟩
  funext q
  rfl

private theorem cuspWeakBarrierGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U) (K : Set (Pos d))
    (hK : IsCompact K) :
    ∃ C : ℝ, ∀ q ∈ K, DifferentiableAt ℝ U q → ‖gradient U q‖ ≤ C := by
  classical
  have hweakData := cuspWeakBarrierPotentialWeakGradientData U hU
  let L : {x // x ∈ K} → NNReal := fun x => Classical.choose (hU (x : Pos d))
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
  obtain ⟨C, hC⟩ := cuspWeakBarrierBoundOnCompactAt
    (P := fun q => DifferentiableAt ℝ U q)
    (f := fun q => ‖gradient U q‖)
    hK (by
      intro x hx
      refine ⟨r ⟨x, hx⟩, hr ⟨x, hx⟩, (L ⟨x, hx⟩ : ℝ), ?_⟩
      intro y hy hUy
      exact hbound ⟨x, hx⟩ y hy hUy)
  exact ⟨C, hC⟩

private theorem cuspWeakBarrierGeneratorBoundOnCompact {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B)
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hG : LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x)))
    {U : Pos d → ℝ} (hU : LocallyLipschitz U) (γ ε : ℝ)
    (K : Set (Phase d)) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ C : ℝ, ∀ x ∈ K, DifferentiableAt ℝ B x → DifferentiableAt ℝ U x.q →
      |-(GKEK.generator U γ ε (fun w => B w.2) (0, x))| ≤ C := by
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  let qgrad : Phase d → Pos d := fun x => GKEK.gradQ (fun w => B w.2) (0, x)
  obtain ⟨CQ₀, hCQ₀⟩ := cuspWeakBarrierBoundOnCompactAt
      (P := fun x => DifferentiableAt ℝ B x) (f := fun x => ‖qgrad x‖) hK (by
    intro x hx
    obtain ⟨r, hr, C, hC⟩ := cuspWeakBarrierQGradientLocallyBounded hV hB (hKV hx)
    refine ⟨r, hr, C, ?_⟩
    intro y hy hBdiff
    have h := hC y hy
    simpa [qgrad] using h hBdiff)
  let CQ : ℝ := max CQ₀ 0
  have hCQ (x : Phase d) (hx : x ∈ K) (hBdiff : DifferentiableAt ℝ B x) :
      ‖qgrad x‖ ≤ CQ := (hCQ₀ x hx hBdiff).trans (le_max_left _ _)
  obtain ⟨CLap₀, hCLap₀⟩ := cuspWeakBarrierBoundOnCompact hK (by
    intro x hx
    obtain ⟨r, hr, C, hC⟩ := cuspWeakBarrierLapPLocallyBounded hV hB₂ hG (hKV hx)
    exact ⟨r, hr, C, hC⟩)
  let CLap : ℝ := max CLap₀ 0
  have hCLap (x : Phase d) (hx : x ∈ K) :
      |GKEK.lapP (fun w => B w.2) (0, x)| ≤ CLap :=
    (hCLap₀ x hx).trans (le_max_left _ _)
  have hpcont : Continuous (fun x : Phase d => x.p) :=
    WithLp.continuous_snd 2 (Pos d) (Pos d)
  obtain ⟨CP₀, hCP₀⟩ := hK.bddAbove_image (f := fun x : Phase d => ‖x.p‖)
    hpcont.norm.continuousOn
  let CP : ℝ := max CP₀ 0
  have hCP (x : Phase d) (hx : x ∈ K) : ‖x.p‖ ≤ CP :=
    (hCP₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hGcont : ContinuousOn G K := hG.continuousOn.mono hKV
  obtain ⟨CG₀, hCG₀⟩ := hK.bddAbove_image (f := fun x : Phase d => ‖G x‖) hGcont.norm
  let CG : ℝ := max CG₀ 0
  have hCG (x : Phase d) (hx : x ∈ K) : ‖G x‖ ≤ CG :=
    (hCG₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous
  have hKq : IsCompact (Phase.q '' K) := hK.image hqcont
  obtain ⟨CU₀, hCU₀⟩ := cuspWeakBarrierGradientBoundOnCompact U hU
    (Phase.q '' K) hKq
  let CU : ℝ := max CU₀ 0
  have hCU (x : Phase d) (hx : x ∈ K) (hUdiff : DifferentiableAt ℝ U x.q) :
      ‖gradient U x.q‖ ≤ CU :=
    (hCU₀ x.q ⟨x, hx, rfl⟩ hUdiff).trans (le_max_left _ _)
  refine ⟨CP * CQ + (CU + |γ| * CP) * CG + |γ * ε| * CLap, ?_⟩
  intro x hx hBdiff hUdiff
  have htransport : |inner ℝ x.p (qgrad x)| ≤ CP * CQ := by
    calc
      |inner ℝ x.p (qgrad x)| ≤ ‖x.p‖ * ‖qgrad x‖ := abs_real_inner_le_norm _ _
      _ ≤ CP * CQ := by
        exact (mul_le_mul_of_nonneg_right (hCP x hx) (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hCQ x hx hBdiff) (le_max_right _ _))
  have hdriftNorm : ‖gradient U x.q + γ • x.p‖ ≤ CU + |γ| * CP := by
    calc
      ‖gradient U x.q + γ • x.p‖ ≤ ‖gradient U x.q‖ + ‖γ • x.p‖ := norm_add_le _ _
      _ = ‖gradient U x.q‖ + |γ| * ‖x.p‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ CU + |γ| * CP := by
        gcongr
        · exact hCU x hx hUdiff
        · exact hCP x hx
  have hdrift : |inner ℝ (gradient U x.q + γ • x.p) (G x)| ≤
      (CU + |γ| * CP) * CG := by
    calc
      _ ≤ ‖gradient U x.q + γ • x.p‖ * ‖G x‖ := abs_real_inner_le_norm _ _
      _ ≤ (CU + |γ| * CP) * CG := by
        exact (mul_le_mul_of_nonneg_right hdriftNorm (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hCG x hx) (by positivity))
  have hlap : |γ * ε * GKEK.lapP (fun w => B w.2) (0, x)| ≤ |γ * ε| * CLap := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hCLap x hx) (abs_nonneg _)
  have hgen : |GKEK.generator U γ ε (fun w => B w.2) (0, x)| ≤
      CP * CQ + (CU + |γ| * CP) * CG + |γ * ε| * CLap := by
    simp only [GKEK.generator]
    have hrewrite :
        inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)) -
            inner ℝ (gradient U x.q + γ • x.p) (G x) +
            γ * ε * GKEK.lapP (fun w => B w.2) (0, x) =
          inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)) +
            (-inner ℝ (gradient U x.q + γ • x.p) (G x) +
              γ * ε * GKEK.lapP (fun w => B w.2) (0, x)) := by ring
    rw [hrewrite]
    have hsum := abs_add_le (inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)))
      (-inner ℝ (gradient U x.q + γ • x.p) (G x) +
        γ * ε * GKEK.lapP (fun w => B w.2) (0, x))
    have hrest := abs_add_le (-inner ℝ (gradient U x.q + γ • x.p) (G x))
      (γ * ε * GKEK.lapP (fun w => B w.2) (0, x))
    have hgrad : |inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x))| ≤ CP * CQ := by
      simpa [qgrad] using htransport
    have hdrift' : |-inner ℝ (gradient U x.q + γ • x.p) (G x)| ≤
        (CU + |γ| * CP) * CG := by simpa [abs_neg] using hdrift
    have hlap' : |γ * ε * GKEK.lapP (fun w => B w.2) (0, x)| ≤ |γ * ε| * CLap := hlap
    linarith
  simpa only [abs_neg] using hgen

private noncomputable def cuspWeakBarrierGeneratorRepresentative {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (B : Phase d → ℝ)
    (G : Phase d → Pos d) : Phase d → ℝ := fun x =>
  -((∑ i : Fin d, x.p i * fderiv ℝ B x (cuspWeakBarrierQDirection i)) -
    (∑ i : Fin d, (gradient U x.q i + γ * x.p i) * G x i) +
    γ * ε * (∑ i : Fin d,
      fderiv ℝ (fun y : Phase d => G y i) x (cuspWeakBarrierPDirection i)))

private theorem cuspWeakBarrierInnerCoordinateSum {d : ℕ} (v w : Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem cuspWeakBarrierPhaseQContinuous {d : ℕ} :
    Continuous (Phase.q : Phase d → Pos d) := by
  change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
  exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous

private theorem cuspWeakBarrierPotentialDifferentiableAEPhase {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U) :
    ∀ᵐ x : Phase d ∂volume, DifferentiableAt ℝ U x.q := by
  have hq : ∀ᵐ q : Pos d ∂volume, DifferentiableAt ℝ U q :=
    (hU.locallyLipschitzOn.ae_differentiableAt_of_mem
      (μ := volume) isOpen_univ).mono fun q hq => hq (Set.mem_univ q)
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
    have h := WithLp.volume_preserving_ofLp (Pos d) (Pos d)
    refine ⟨h.measurable, ?_⟩
    calc
      volume.map (WithLp.ofLp : Phase d → Pos d × Pos d) = volume := h.map_eq
      _ = volume.prod volume := Measure.volume_eq_prod (Pos d) (Pos d)
  have hprodMap : ∀ᵐ z : Pos d × Pos d ∂(volume.map (WithLp.ofLp :
      Phase d → Pos d × Pos d)), P z := by
    rw [hmp.map_eq]
    exact hprod
  have hphase := (ae_map_iff hmp.measurable.aemeasurable hPmeas).mp hprodMap
  simpa [P, Phase.q] using hphase

private theorem cuspWeakBarrierGeneratorRepresentativeEq {d : ℕ}
    {V : Set (Phase d)} {B : Phase d → ℝ}
    (hB₂ : ∀ x ∈ V,
      ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    {U : Pos d → ℝ} {γ ε : ℝ} {x : Phase d} (hx : x ∈ V)
    (hBx : DifferentiableAt ℝ B x)
    (G : Phase d → Pos d) (hGform : ∀ y, G y =
      GKEK.gradP (fun w => B w.2) (0, y)) (hGx : DifferentiableAt ℝ G x) :
    cuspWeakBarrierGeneratorRepresentative U γ ε B G x =
      -(GKEK.generator U γ ε (fun w => B w.2) (0, x)) := by
  let qgrad : Pos d := GKEK.gradQ (fun w => B w.2) (0, x)
  let pgrad : Pos d := GKEK.gradP (fun w => B w.2) (0, x)
  have hq : (∑ i : Fin d, x.p i * fderiv ℝ B x (cuspWeakBarrierQDirection i)) =
      inner ℝ x.p qgrad := by
    rw [cuspWeakBarrierInnerCoordinateSum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [cuspWeakBarrierQDerivativeAt hBx i]
  have hdrift : (∑ i : Fin d,
        (gradient U x.q i + γ * x.p i) * G x i) =
      inner ℝ (gradient U x.q + γ • x.p) (G x) := by
    rw [cuspWeakBarrierInnerCoordinateSum]
    simp only [PiLp.add_apply, PiLp.smul_apply]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hGi (i : Fin d) : DifferentiableAt ℝ (fun y : Phase d => G y i) x := by
    let π : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
    change DifferentiableAt ℝ (fun y => π (G y)) x
    exact π.differentiableAt.comp x hGx
  have hlap : GKEK.lapP (fun w => B w.2) (0, x) =
      ∑ i : Fin d, fderiv ℝ (fun y : Phase d => G y i) x
        (cuspWeakBarrierPDirection i) := by
    rw [cuspWeakBarrierMomentumTrace hB₂ hx]
    apply Finset.sum_congr rfl
    intro i hi
    have htracefun : (fun z : ℝ × Phase d =>
        GKEK.gradP (fun w => B w.2) (0, z.2) i) = fun z => G z.2 i := by
      funext z
      rw [hGform]
    rw [htracefun]
    exact cuspWeakBarrierPDerivativeAt (hGi i) i
  simp only [cuspWeakBarrierGeneratorRepresentative, GKEK.generator]
  rw [hq, hdrift, hGform x, ← hlap]

private theorem cuspWeakBarrierGeneratorRepresentativeAEMeasurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (B : Phase d → ℝ) (G : Phase d → Pos d)
    {K V : Set (Phase d)} (hK : IsCompact K) (hKV : K ⊆ V)
    (hG : LocallyLipschitzOn V G) :
    AEStronglyMeasurable (cuspWeakBarrierGeneratorRepresentative U γ ε B G)
      (volume.restrict K) := by
  classical
  let μ : Measure (Phase d) := volume.restrict K
  let pcoord (i : Fin d) : Phase d → ℝ := fun x => x.p i
  let gcoord (i : Fin d) : Phase d → ℝ := fun x => G x i
  have hp (i : Fin d) : Measurable (pcoord i) := by
    exact ((PiLp.continuous_apply 2 _ i).comp
      (WithLp.continuous_snd 2 (Pos d) (Pos d))).measurable
  have hforce (i : Fin d) : Measurable (fun x : Phase d => gradient U x.q i) := by
    exact (PiLp.continuous_apply 2 _ i).measurable.comp
      ((TauCeti.measurable_gradient U).comp cuspWeakBarrierPhaseQContinuous.measurable)
  have hGcont : ContinuousOn G K := hG.continuousOn.mono hKV
  have hGsm : AEStronglyMeasurable G μ :=
    hGcont.aestronglyMeasurable_of_isCompact hK hK.measurableSet
  have hgcoord (i : Fin d) : AEStronglyMeasurable (gcoord i) μ := by
    change AEStronglyMeasurable (fun x => G x i) μ
    exact (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hGsm
  have hqderiv (i : Fin d) : AEStronglyMeasurable
      (fun x : Phase d => fderiv ℝ B x (cuspWeakBarrierQDirection i)) μ := by
    exact ((measurable_fderiv_apply_const ℝ B
      (cuspWeakBarrierQDirection i)).aestronglyMeasurable).restrict
  have hpderiv (i : Fin d) : AEStronglyMeasurable
      (fun x : Phase d => fderiv ℝ (fun y : Phase d => G y i) x
        (cuspWeakBarrierPDirection i)) μ := by
    exact ((measurable_fderiv_apply_const ℝ (fun y : Phase d => G y i)
      (cuspWeakBarrierPDirection i)).aestronglyMeasurable).restrict
  have htransFun : (fun x : Phase d => ∑ i : Fin d,
      x.p i * fderiv ℝ B x (cuspWeakBarrierQDirection i)) =
      ∑ i : Fin d, fun x : Phase d =>
        x.p i * fderiv ℝ B x (cuspWeakBarrierQDirection i) := by
    funext x
    rw [Finset.sum_apply]
  have htrans : AEStronglyMeasurable
      (fun x : Phase d => ∑ i : Fin d,
        x.p i * fderiv ℝ B x (cuspWeakBarrierQDirection i)) μ := by
    rw [htransFun]
    apply Finset.aestronglyMeasurable_sum Finset.univ
    intro i hi
    exact (hp i).aestronglyMeasurable.restrict |>.mul (hqderiv i)
  have hdriftFun : (fun x : Phase d => ∑ i : Fin d,
      (gradient U x.q i + γ * x.p i) * G x i) =
      ∑ i : Fin d, fun x : Phase d =>
        (gradient U x.q i + γ * x.p i) * G x i := by
    funext x
    rw [Finset.sum_apply]
  have hdrift : AEStronglyMeasurable
      (fun x : Phase d => ∑ i : Fin d,
        (gradient U x.q i + γ * x.p i) * G x i) μ := by
    rw [hdriftFun]
    apply Finset.aestronglyMeasurable_sum Finset.univ
    intro i hi
    have hforceTerm : AEStronglyMeasurable (fun x : Phase d => γ * x.p i) μ :=
      aestronglyMeasurable_const.mul ((hp i).aestronglyMeasurable.restrict)
    have hcoef : AEStronglyMeasurable
        (fun x : Phase d => gradient U x.q i + γ * x.p i) μ :=
      ((hforce i).aestronglyMeasurable.restrict).add
        hforceTerm
    exact hcoef.mul (hgcoord i)
  have hlapSumFun : (fun x : Phase d => ∑ i : Fin d,
      fderiv ℝ (fun y : Phase d => G y i) x (cuspWeakBarrierPDirection i)) =
      ∑ i : Fin d, fun x : Phase d =>
        fderiv ℝ (fun y : Phase d => G y i) x (cuspWeakBarrierPDirection i) := by
    funext x
    rw [Finset.sum_apply]
  have hlapSum : AEStronglyMeasurable
      (fun x : Phase d => ∑ i : Fin d,
        fderiv ℝ (fun y : Phase d => G y i) x (cuspWeakBarrierPDirection i)) μ := by
    rw [hlapSumFun]
    apply Finset.aestronglyMeasurable_sum Finset.univ
    intro i hi
    exact hpderiv i
  have hlap : AEStronglyMeasurable
      (fun x : Phase d => γ * ε * ∑ i : Fin d,
        fderiv ℝ (fun y : Phase d => G y i) x (cuspWeakBarrierPDirection i)) μ := by
    exact aestronglyMeasurable_const.mul hlapSum
  change AEStronglyMeasurable
    (fun x => -((∑ i : Fin d, x.p i * fderiv ℝ B x (cuspWeakBarrierQDirection i)) -
      (∑ i : Fin d, (gradient U x.q i + γ * x.p i) * G x i) +
      γ * ε * ∑ i : Fin d,
        fderiv ℝ (fun y : Phase d => G y i) x (cuspWeakBarrierPDirection i))) μ
  exact (htrans.sub hdrift).add hlap |>.neg

set_option linter.style.haveILetI false in
private theorem cuspWeakBarrierGeneratorLocallyMemLp {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B)
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hG : LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x)))
    {U : Pos d → ℝ} (hU : LocallyLipschitz U) (γ ε : ℝ) :
    GKEK.LocallyMemLpOn volume V
      (fun x => -GKEK.generator U γ ε (fun w => B w.2) (0, x)) := by
  intro K hK hKV
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  let f : Phase d → ℝ := fun x => -GKEK.generator U γ ε (fun w => B w.2) (0, x)
  have hsourceBound := cuspWeakBarrierGeneratorBoundOnCompact hV hB hB₂ hG hU γ ε K hK hKV
  rcases hsourceBound with ⟨C, hC⟩
  let μ : Measure (Phase d) := volume.restrict K
  letI finiteMeasureμ : IsFiniteMeasure μ := by
    dsimp [μ]
    exact isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hrepSM := cuspWeakBarrierGeneratorRepresentativeAEMeasurable U γ ε B G hK hKV hG
  have hgenDiff : ∀ᵐ x ∂μ,
      DifferentiableAt ℝ B x ∧ DifferentiableAt ℝ G x ∧
        DifferentiableAt ℝ U x.q := by
    have hBd := hB.ae_differentiableAt_of_mem (μ := volume) hV
    have hGd := hG.ae_differentiableAt_of_mem (μ := volume) hV
    have hUd := cuspWeakBarrierPotentialDifferentiableAEPhase U hU
    rw [ae_restrict_iff' hK.measurableSet]
    filter_upwards [hBd, hGd, hUd] with x hBx hGx hUx
    intro hx
    exact ⟨hBx (hKV hx), hGx (hKV hx), hUx⟩
  have hgenDiffK : ∀ᵐ x ∂volume, x ∈ K →
      DifferentiableAt ℝ B x ∧ DifferentiableAt ℝ G x ∧
        DifferentiableAt ℝ U x.q := by
    rw [← ae_restrict_iff' hK.measurableSet]
    exact hgenDiff
  have hEq : ∀ᵐ x ∂μ,
      cuspWeakBarrierGeneratorRepresentative U γ ε B G x = f x := by
    rw [ae_restrict_iff' hK.measurableSet]
    filter_upwards [hgenDiffK] with x hdiff
    intro hxK
    rcases hdiff hxK with ⟨hBx, hGx, _hUx⟩
    exact cuspWeakBarrierGeneratorRepresentativeEq hB₂ (hKV hxK) hBx
      G (fun y => rfl) hGx
  have hEqK : ∀ᵐ x ∂volume, x ∈ K →
      cuspWeakBarrierGeneratorRepresentative U γ ε B G x = f x := by
    rw [← ae_restrict_iff' hK.measurableSet]
    exact hEq
  have hboundRep : ∀ᵐ x ∂μ,
      ‖cuspWeakBarrierGeneratorRepresentative U γ ε B G x‖ ≤ max C 0 := by
    rw [ae_restrict_iff' hK.measurableSet]
    filter_upwards [hEqK, hgenDiffK] with x hxEq hdiff
    intro hxK
    rcases hdiff hxK with ⟨hBx, _hGx, hUx⟩
    rw [hxEq hxK, Real.norm_eq_abs]
    exact (hC x hxK hBx hUx).trans (le_max_left C 0)
  have hrepLp : MemLp (cuspWeakBarrierGeneratorRepresentative U γ ε B G) 2 μ :=
    MemLp.of_bound hrepSM (max C 0) hboundRep
  exact (memLp_congr_ae hEq).mp hrepLp

private theorem cuspWeakBarrierTestGradQContDiff {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierQDirection i) := by
    funext x
    exact cuspWeakBarrierQDerivativeAt (hφ.differentiable (by simp) x) i
  rw [heq]
  exact (hφ.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem cuspWeakBarrierTestGradQSupport {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierQDirection i) := by
    funext x
    exact cuspWeakBarrierQDerivativeAt (hφ.differentiable (by simp) x) i
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakBarrierQDirection i)

private theorem cuspWeakBarrierTestGradPContDiff {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierPDirection i) := by
    funext x
    exact cuspWeakBarrierPDerivativeAt (hφ.differentiable (by simp) x) i
  rw [heq]
  exact (hφ.contDiff_fderiv_apply (m := ∞) (by simp)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem cuspWeakBarrierTestGradPSupport {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierPDirection i) := by
    funext x
    exact cuspWeakBarrierPDerivativeAt (hφ.differentiable (by simp) x) i
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakBarrierPDirection i)

private theorem cuspWeakBarrierTestLapPAsSumFDeriv {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, fderiv ℝ
        (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
          (cuspWeakBarrierPDirection i) := by
  have hB₂ : ∀ y ∈ (Set.univ : Set (Phase d)),
      ContDiff ℝ 2 (fun p : Pos d => φ (Phase.mk y.q p)) := by
    intro y hy
    have hmap : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk y.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (y.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact (hφ.comp hmap).of_le (by norm_num)
  rw [cuspWeakBarrierMomentumTrace hB₂ (Set.mem_univ x)]
  apply Finset.sum_congr rfl
  intro i hi
  exact cuspWeakBarrierPDerivativeAt
    ((cuspWeakBarrierTestGradPContDiff hφ i).differentiable (by simp) x) i

private theorem cuspWeakBarrierTestLapPContDiff {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) := by
  have hterm (i : Fin d) : ContDiff ℝ ∞ (fun x : Phase d =>
      fderiv ℝ (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakBarrierPDirection i)) := by
    exact ((cuspWeakBarrierTestGradPContDiff hφ i).contDiff_fderiv_apply
      (m := ∞) (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hsum : ContDiff ℝ ∞ (fun x : Phase d => ∑ i : Fin d,
      fderiv ℝ (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakBarrierPDirection i)) := by
    simpa using ContDiff.sum (s := Finset.univ) (fun i hi => hterm i)
  have heq : (fun x : Phase d => GKEK.lapP (fun z => φ z.2) (0, x)) =
      fun x => ∑ i : Fin d,
        fderiv ℝ (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
          (cuspWeakBarrierPDirection i) := by
    funext x
    exact cuspWeakBarrierTestLapPAsSumFDeriv hφ x
  rw [heq]
  exact hsum

private theorem cuspWeakBarrierTestLapPSupportSubset {d : ℕ} {φ : Phase d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) :
    Function.support (fun x => GKEK.lapP (fun z => φ z.2) (0, x)) ⊆ tsupport φ := by
  intro x hx
  by_contra hxφ
  have hnotGrad (i : Fin d) :
      x ∉ tsupport (fun y => GKEK.gradP (fun z => φ z.2) (0, y) i) := by
    intro hxi
    exact hxφ (cuspWeakBarrierTestGradPSupport hφ i hxi)
  have hderivZero (i : Fin d) : fderiv ℝ
      (fun y : Phase d => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakBarrierPDirection i) = 0 := by
    have hnotDeriv : x ∉ tsupport (fun y : Phase d => fderiv ℝ
        (fun z : Phase d => GKEK.gradP (fun w => φ w.2) (0, z) i) y
          (cuspWeakBarrierPDirection i)) := by
      intro hxi
      exact hnotGrad i (tsupport_fderiv_apply_subset ℝ
        (cuspWeakBarrierPDirection i) hxi)
    by_contra hne
    exact hnotDeriv (subset_tsupport _ (Function.mem_support.mpr hne))
  have hlapZero : GKEK.lapP (fun z => φ z.2) (0, x) = 0 := by
    rw [cuspWeakBarrierTestLapPAsSumFDeriv hφ x]
    simp [hderivZero]
  exact (Function.mem_support.mp hx) hlapZero

private theorem cuspWeakBarrierIntegrableOnCompactSupport {d : ℕ}
    {V K : Set (Phase d)} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {f g : Phase d → ℝ} (hf : LocallyIntegrableOn f V volume)
    (hg : ContinuousOn g V) (hgsupp : Function.support g ⊆ K) :
    IntegrableOn (fun x => f x * g x) V volume := by
  have hloc : LocallyIntegrableOn (fun x => f x * g x) V volume :=
    hf.mul_continuousOn hg hV.isLocallyClosed
  have hIntK : IntegrableOn (fun x => f x * g x) K volume :=
    hloc.integrableOn_compact_subset hKV hK
  have hsupport : Function.support (fun x => f x * g x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hgx : g x = 0 := by
      by_contra hne
      exact hxK (hgsupp (Function.mem_support.mpr hne))
    exact (Function.mem_support.mp hx) (by simp [hgx])
  exact (hIntK.mono_set (Set.inter_subset_right.trans hsupport)).of_inter_support
    hV.measurableSet

private theorem cuspWeakBarrierSupportMulRight {d : ℕ} {K : Set (Phase d)}
    {f g : Phase d → ℝ} (hg : tsupport g ⊆ K) :
    Function.support (fun x => f x * g x) ⊆ K := by
  intro x hx
  by_contra hxK
  have hgx : g x = 0 := by
    by_contra hne
    exact hxK (hg (subset_tsupport g (Function.mem_support.mpr hne)))
  exact (Function.mem_support.mp hx) (by simp [hgx])

private theorem cuspWeakBarrierQLineDerivative {d : ℕ} {V : Set (Phase d)}
    (hV : IsOpen V) {B : Phase d → ℝ} (hB : LocallyLipschitzOn V B)
    (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ B
      (fun x => GKEK.gradQ (fun z => B z.2) (0, x) i)
      (cuspWeakBarrierQDirection i) := by
  have hfull : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ B (fderiv ℝ B) :=
    hB.hasWeakFDerivOn_fderiv
  have hline := hfull.hasWeakLineDerivOn (cuspWeakBarrierQDirection i)
  apply hline.congr_ae_deriv
  apply (ae_restrict_iff' hV.measurableSet).2
  filter_upwards [hB.ae_differentiableAt_of_mem (μ := volume) hV] with x hx hxV
  have hBx : DifferentiableAt ℝ B x := hx hxV
  calc
    fderiv ℝ B x (cuspWeakBarrierQDirection i) =
        GKEK.gradQ (fun z => B z.2) (0, x) i :=
      (cuspWeakBarrierQDerivativeAt hBx i).symm

private theorem cuspWeakBarrierQGradientLocallyIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B) (i : Fin d) :
    LocallyIntegrableOn
      (fun x => GKEK.gradQ (fun z => B z.2) (0, x) i) V volume :=
  (cuspWeakBarrierQLineDerivative hV hB i).locallyIntegrableOn_deriv

private theorem cuspWeakBarrierCoordinateLocallyLipschitz {d : ℕ}
    {V : Set (Phase d)} {G : Phase d → Pos d}
    (hG : LocallyLipschitzOn V G) (i : Fin d) :
    LocallyLipschitzOn V (fun x => G x i) := by
  let π : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  have hπ : LocallyLipschitz π := π.lipschitzWith.locallyLipschitz
  have hcomp := LocallyLipschitz.comp_locallyLipschitzOn hπ hG
  change LocallyLipschitzOn V (fun x => π (G x))
  exact hcomp

private theorem cuspWeakBarrierLapPLocallyIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hG : LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x))) :
    LocallyIntegrableOn (fun x => GKEK.lapP (fun w => B w.2) (0, x)) V volume := by
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  let H (i : Fin d) : Phase d → ℝ := fun x =>
    GKEK.gradP (fun z => G z.2 i) (0, x) i
  have hHloc (i : Fin d) : LocallyIntegrableOn (H i) V volume := by
    let Gi : Phase d → ℝ := fun x => G x i
    have hGilocal : LocallyLipschitzOn V Gi := by
      simpa [Gi, G] using cuspWeakBarrierCoordinateLocallyLipschitz hG i
    let v := cuspWeakBarrierPDirection i
    have hfull : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ Gi (fderiv ℝ Gi) :=
      hGilocal.hasWeakFDerivOn_fderiv
    have hline := hfull.hasWeakLineDerivOn v
    have hline' : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ Gi (H i) v := by
      apply hline.congr_ae_deriv
      apply (ae_restrict_iff' hV.measurableSet).2
      filter_upwards [hGilocal.ae_differentiableAt_of_mem (μ := volume) hV]
        with x hx hxV
      have hGix : DifferentiableAt ℝ Gi x := hx hxV
      exact (cuspWeakBarrierPDerivativeAt hGix i).symm
    exact hline'.locallyIntegrableOn_deriv
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  have htermInt (i : Fin d) : IntegrableOn (H i) K volume :=
    (locallyIntegrableOn_iff hV.isLocallyClosed).1 (hHloc i) K hKV hK
  have hsumInt : IntegrableOn (fun x => ∑ i : Fin d, H i x) K volume := by
    change Integrable (fun x => ∑ i : Fin d, H i x) (volume.restrict K)
    exact integrable_finsetSum Finset.univ (fun i hi => htermInt i)
  have heqK : (fun x => GKEK.lapP (fun w => B w.2) (0, x)) =ᵐ[volume.restrict K]
      fun x => ∑ i : Fin d, H i x := by
    apply (ae_restrict_iff' hK.measurableSet).2
    filter_upwards [] with x
    intro hx
    exact cuspWeakBarrierMomentumTrace hB₂ (hKV hx)
  exact hsumInt.congr heqK.symm

set_option linter.style.haveILetI false in
private theorem cuspWeakBarrierLocallyMemLpToLocallyIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {f : Phase d → ℝ}
    (hf : GKEK.LocallyMemLpOn volume V f) : LocallyIntegrableOn f V volume := by
  rw [locallyIntegrableOn_iff hV.isLocallyClosed]
  intro K hKV hK
  have hmem := hf K hK hKV
  haveI : IsFiniteMeasure (volume.restrict K) := by
    exact isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  exact hmem.integrable (by norm_num)

private theorem cuspWeakBarrierGradientComponentLocallyIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) (U : Pos d → ℝ)
    (hU : LocallyLipschitz U) (i : Fin d) :
    LocallyIntegrableOn (fun x => gradient U x.q i) V volume := by
  classical
  let a : Phase d → ℝ := fun x => gradient U x.q i
  have haMeas : Measurable a :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp
      ((TauCeti.measurable_gradient U).comp cuspWeakBarrierPhaseQContinuous.measurable)
  change LocallyIntegrableOn a (⟨V, hV⟩ : TopologicalSpace.Opens (Phase d)) volume
  rw [locallyIntegrableOn_iff_forall_isCompact_closure]
  intro W hWcompact hWV
  let K : Set (Phase d) := closure (W : Set (Phase d))
  have hK : IsCompact K := hWcompact
  have hKq : IsCompact (Phase.q '' K) := hK.image cuspWeakBarrierPhaseQContinuous
  obtain ⟨C, hC⟩ := cuspWeakBarrierGradientBoundOnCompact U hU (Phase.q '' K) hKq
  let C' : ℝ := max C 0
  have hbound (x : Phase d) (hx : x ∈ K) (hUx : DifferentiableAt ℝ U x.q) :
      |a x| ≤ C' := by
    have hq : x.q ∈ Phase.q '' K := ⟨x, hx, rfl⟩
    have hnorm := hC x.q hq hUx
    have hcoord : |gradient U x.q i| ≤ ‖gradient U x.q‖ := by
      rw [← Real.norm_eq_abs]
      calc
        ‖gradient U x.q i‖ =
            |inner ℝ (gradient U x.q) (EuclideanSpace.single i 1)| := by
              congr 1
              rw [EuclideanSpace.inner_single_right]
              simp
        _ ≤ ‖gradient U x.q‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖gradient U x.q‖ := by simp
    exact (hcoord.trans hnorm).trans (le_max_left C 0)
  have hUdiff := cuspWeakBarrierPotentialDifferentiableAEPhase U hU
  have hboundAE : ∀ᵐ x ∂volume, x ∈ K → |a x| ≤ C' := by
    filter_upwards [hUdiff] with x hUx
    intro hx
    exact hbound x hx hUx
  have hIntK : IntegrableOn a K volume := by
    refine IntegrableOn.of_bound hK.measure_lt_top haMeas.aestronglyMeasurable C' ?_
    exact (ae_restrict_iff' hK.measurableSet).2 hboundAE
  have hIntW : IntegrableOn a (W : Set (Phase d)) volume :=
    hIntK.mono_set subset_closure
  exact hIntW.locallyIntegrableOn

private theorem cuspWeakBarrierTestTermsIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B) {U : Pos d → ℝ} (hU : LocallyLipschitz U)
    {γ : ℝ} {φ : Phase d → ℝ} (hφ : GKEK.IsPhaseTest φ)
    (hφV : tsupport φ ⊆ V) :
    IntegrableOn (fun x => B x * inner ℝ x.p
      (GKEK.gradQ (fun z => φ z.2) (0, x))) V volume ∧
    IntegrableOn (fun x => B x *
      (inner ℝ (gradient U x.q + γ • x.p)
        (GKEK.gradP (fun z => φ z.2) (0, x)) + γ * (d : ℝ) * φ x)) V volume ∧
    IntegrableOn (fun x => B x * GKEK.lapP (fun z => φ z.2) (0, x)) V volume := by
  let K : Set (Phase d) := tsupport φ
  let qφ : Phase d → Pos d := fun x => GKEK.gradQ (fun z => φ z.2) (0, x)
  let pφ : Phase d → Pos d := fun x => GKEK.gradP (fun z => φ z.2) (0, x)
  let lapφ : Phase d → ℝ := fun x => GKEK.lapP (fun z => φ z.2) (0, x)
  let a : Phase d → Pos d := fun x => gradient U x.q + γ • x.p
  let transportTerm : Phase d → ℝ := fun x => B x * inner ℝ x.p (qφ x)
  let driftTerm : Phase d → ℝ := fun x =>
    B x * (inner ℝ (a x) (pφ x) + γ * (d : ℝ) * φ x)
  let diffusionTerm : Phase d → ℝ := fun x => B x * lapφ x
  have hKcompact : IsCompact K := hφ.2.isCompact
  have hKV : K ⊆ V := hφV
  have hBLoc : LocallyIntegrableOn B V volume :=
    hB.continuousOn.locallyIntegrableOn hV.measurableSet
  have hQcoordSupport (i : Fin d) : tsupport (fun x => qφ x i) ⊆ K := by
    simpa [qφ, K] using cuspWeakBarrierTestGradQSupport hφ.1 i
  have hPcoordSupport (i : Fin d) : tsupport (fun x => pφ x i) ⊆ K := by
    simpa [pφ, K] using cuspWeakBarrierTestGradPSupport hφ.1 i
  have hLapSupport : Function.support lapφ ⊆ K := by
    simpa [lapφ, K] using cuspWeakBarrierTestLapPSupportSubset hφ.1
  have hQcoordCont (i : Fin d) : Continuous (fun x => qφ x i) :=
    (cuspWeakBarrierTestGradQContDiff hφ.1 i).continuous
  have hPcoordCont (i : Fin d) : Continuous (fun x => pφ x i) :=
    (cuspWeakBarrierTestGradPContDiff hφ.1 i).continuous
  have hLapCont : Continuous lapφ := (cuspWeakBarrierTestLapPContDiff hφ.1).continuous
  have htransportCoeff : Continuous (fun x => inner ℝ x.p (qφ x)) := by
    have hcoord : (fun x => inner ℝ x.p (qφ x)) =
        fun x => ∑ i : Fin d, x.p i * qφ x i := by
      funext x
      rw [cuspWeakBarrierInnerCoordinateSum]
    rw [hcoord]
    exact continuous_finsetSum Finset.univ (fun i hi =>
      (((PiLp.continuous_apply 2 _ i).comp
        (WithLp.continuous_snd 2 (Pos d) (Pos d))).mul (hQcoordCont i)))
  have htransportCoeffSupport : Function.support
      (fun x => inner ℝ x.p (qφ x)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hzero (i : Fin d) : qφ x i = 0 := by
      have hnot : x ∉ tsupport (fun y => qφ y i) := fun hy => hxK (hQcoordSupport i hy)
      by_contra hne
      exact hnot (subset_tsupport _ (Function.mem_support.mpr hne))
    have hsumzero : inner ℝ x.p (qφ x) = 0 := by
      rw [cuspWeakBarrierInnerCoordinateSum]
      simp [hzero]
    exact (Function.mem_support.mp hx) hsumzero
  have htransportInt : IntegrableOn transportTerm V volume := by
    simpa [transportTerm] using cuspWeakBarrierIntegrableOnCompactSupport hV
      hKcompact hKV hBLoc htransportCoeff.continuousOn htransportCoeffSupport
  have hforceLoc (i : Fin d) : LocallyIntegrableOn
      (fun x => gradient U x.q i) V volume :=
    cuspWeakBarrierGradientComponentLocallyIntegrable hV U hU i
  have hpcoordCont (i : Fin d) : Continuous (fun x : Phase d => x.p i) :=
    (PiLp.continuous_apply 2 _ i).comp
      (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hfrictionLoc (i : Fin d) : LocallyIntegrableOn
      (fun x => γ * x.p i) V volume :=
    (continuous_const.mul (hpcoordCont i)).continuousOn.locallyIntegrableOn
      hV.measurableSet
  have haLoc (i : Fin d) : LocallyIntegrableOn
      (fun x => gradient U x.q i + γ * x.p i) V volume :=
    (hforceLoc i).add (hfrictionLoc i)
  let driftLeftCoord (i : Fin d) : Phase d → ℝ := fun x =>
    (gradient U x.q i + γ * x.p i) * (B x * pφ x i)
  have hdriftLeftCoordInt (i : Fin d) : IntegrableOn (driftLeftCoord i) V volume := by
    have hfactorCont : ContinuousOn (fun x => B x * pφ x i) V :=
      hB.continuousOn.mul (hPcoordCont i).continuousOn
    have hfactorSupport : Function.support (fun x => B x * pφ x i) ⊆ K :=
      cuspWeakBarrierSupportMulRight (hPcoordSupport i)
    simpa [driftLeftCoord] using cuspWeakBarrierIntegrableOnCompactSupport hV
      hKcompact hKV (haLoc i) hfactorCont hfactorSupport
  let driftFrictionCoeff : Phase d → ℝ := fun x => γ * (d : ℝ) * φ x
  have hdriftFrictionCoeffCont : Continuous driftFrictionCoeff :=
    continuous_const.mul hφ.1.continuous
  have hdriftFrictionSupport : Function.support driftFrictionCoeff ⊆ K := by
    simpa [driftFrictionCoeff, K] using
      cuspWeakBarrierSupportMulRight (f := fun _ : Phase d => γ * (d : ℝ))
        (g := φ) (by intro x hx; exact hx)
  have hdriftFrictionInt : IntegrableOn (fun x => B x * driftFrictionCoeff x) V volume :=
    cuspWeakBarrierIntegrableOnCompactSupport hV hKcompact hKV hBLoc
      hdriftFrictionCoeffCont.continuousOn hdriftFrictionSupport
  have hdriftLeftSumInt : IntegrableOn
      (fun x => ∑ i : Fin d, driftLeftCoord i x) V volume := by
    change Integrable (fun x => ∑ i : Fin d, driftLeftCoord i x) (volume.restrict V)
    exact integrable_finsetSum Finset.univ (fun i hi => hdriftLeftCoordInt i)
  have hdriftAlg (x : Phase d) : driftTerm x =
      (∑ i : Fin d, driftLeftCoord i x) + B x * driftFrictionCoeff x := by
    dsimp [driftTerm, driftLeftCoord, driftFrictionCoeff, a, pφ]
    rw [cuspWeakBarrierInnerCoordinateSum]
    simp only [PiLp.add_apply, PiLp.smul_apply]
    calc
      B x * ((∑ i : Fin d,
          (gradient U x.q i + γ * x.p i) *
            GKEK.gradP (fun z => φ z.2) (0, x) i) +
          γ * (d : ℝ) * φ x) =
        (∑ i : Fin d, B x * ((gradient U x.q i + γ * x.p i) *
          GKEK.gradP (fun z => φ z.2) (0, x) i)) +
          B x * (γ * (d : ℝ) * φ x) := by rw [mul_add, Finset.mul_sum]
      _ = (∑ i : Fin d, (gradient U x.q i + γ * x.p i) *
          (B x * GKEK.gradP (fun z => φ z.2) (0, x) i)) +
          B x * (γ * (d : ℝ) * φ x) := by
            congr 1
            apply Finset.sum_congr rfl
            intro i hi
            ring
  have hdriftInt : IntegrableOn driftTerm V volume := by
    have hfun : driftTerm = fun x =>
        (∑ i : Fin d, driftLeftCoord i x) + B x * driftFrictionCoeff x := by
      funext x
      exact hdriftAlg x
    rw [hfun]
    exact hdriftLeftSumInt.add hdriftFrictionInt
  have hdiffusionInt : IntegrableOn diffusionTerm V volume := by
    simpa [diffusionTerm, lapφ] using cuspWeakBarrierIntegrableOnCompactSupport
      hV hKcompact hKV hBLoc hLapCont.continuousOn hLapSupport
  exact ⟨by simpa [transportTerm, qφ] using htransportInt,
    by simpa [driftTerm, a, pφ] using hdriftInt,
    by simpa [diffusionTerm, lapφ] using hdiffusionInt⟩

private theorem cuspWeakBarrierSourceTermsIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B)
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hG : LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x)))
    {U : Pos d → ℝ} (hU : LocallyLipschitz U) {γ : ℝ}
    {φ : Phase d → ℝ} (hφ : GKEK.IsPhaseTest φ) (hφV : tsupport φ ⊆ V) :
    IntegrableOn (fun x => inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)) * φ x)
      V volume ∧
    IntegrableOn (fun x => inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun w => B w.2) (0, x)) * φ x) V volume ∧
    IntegrableOn (fun x => GKEK.lapP (fun w => B w.2) (0, x) * φ x) V volume := by
  let K : Set (Phase d) := tsupport φ
  let qB : Phase d → Pos d := fun x => GKEK.gradQ (fun z => B z.2) (0, x)
  let pB : Phase d → Pos d := fun x => GKEK.gradP (fun z => B z.2) (0, x)
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  let a : Phase d → Pos d := fun x => gradient U x.q + γ • x.p
  let qSource : Phase d → ℝ := fun x => inner ℝ x.p (qB x) * φ x
  let driftSource : Phase d → ℝ := fun x => inner ℝ (a x) (pB x) * φ x
  let diffusionSource : Phase d → ℝ := fun x => GKEK.lapP (fun w => B w.2) (0, x) * φ x
  have hKcompact : IsCompact K := hφ.2.isCompact
  have hKV : K ⊆ V := hφV
  have hBLoc : LocallyIntegrableOn B V volume :=
    hB.continuousOn.locallyIntegrableOn hV.measurableSet
  have hpcoordCont (i : Fin d) : Continuous (fun x : Phase d => x.p i) :=
    (PiLp.continuous_apply 2 _ i).comp
      (WithLp.continuous_snd 2 (Pos d) (Pos d))
  have hforceLoc (i : Fin d) : LocallyIntegrableOn
      (fun x => gradient U x.q i) V volume :=
    cuspWeakBarrierGradientComponentLocallyIntegrable hV U hU i
  have hfrictionLoc (i : Fin d) : LocallyIntegrableOn
      (fun x => γ * x.p i) V volume :=
    (continuous_const.mul (hpcoordCont i)).continuousOn.locallyIntegrableOn
      hV.measurableSet
  have haLoc (i : Fin d) : LocallyIntegrableOn
      (fun x => gradient U x.q i + γ * x.p i) V volume :=
    (hforceLoc i).add (hfrictionLoc i)
  have hQSourceCoordInt (i : Fin d) : IntegrableOn
      (fun x => qB x i * (x.p i * φ x)) V volume := by
    have hqLoc := cuspWeakBarrierQGradientLocallyIntegrable hV hB i
    have hfactorCont : Continuous (fun x : Phase d => x.p i * φ x) :=
      (hpcoordCont i).mul hφ.1.continuous
    have hfactorSupport : Function.support (fun x => x.p i * φ x) ⊆ K :=
      cuspWeakBarrierSupportMulRight (f := fun x : Phase d => x.p i)
        (g := φ) (by intro x hx; exact hx)
    exact cuspWeakBarrierIntegrableOnCompactSupport hV hKcompact hKV hqLoc
      hfactorCont.continuousOn hfactorSupport
  let driftSourceCoord (i : Fin d) : Phase d → ℝ := fun x =>
    (gradient U x.q i + γ * x.p i) * (pB x i * φ x)
  have hdriftSourceCoordInt (i : Fin d) : IntegrableOn
      (driftSourceCoord i) V volume := by
    have hGcoordLocal : LocallyLipschitzOn V (fun x => G x i) :=
      cuspWeakBarrierCoordinateLocallyLipschitz hG i
    have hGcoordCont : ContinuousOn (fun x => G x i) V := hGcoordLocal.continuousOn
    have hfactorCont : ContinuousOn (fun x => pB x i * φ x) V :=
      hGcoordCont.mul hφ.1.continuous.continuousOn
    have hfactorSupport : Function.support (fun x => pB x i * φ x) ⊆ K :=
      cuspWeakBarrierSupportMulRight (f := fun x => pB x i)
        (g := φ) (by intro x hx; exact hx)
    simpa [driftSourceCoord] using cuspWeakBarrierIntegrableOnCompactSupport hV
      hKcompact hKV (haLoc i) hfactorCont hfactorSupport
  have hlapSourceInt : IntegrableOn diffusionSource V volume := by
    have hlapLoc := cuspWeakBarrierLapPLocallyIntegrable hV hB₂ hG
    exact cuspWeakBarrierIntegrableOnCompactSupport hV hKcompact hKV hlapLoc
      hφ.1.continuous.continuousOn (by
        simpa [K, diffusionSource] using cuspWeakBarrierSupportMulRight
          (f := fun _ : Phase d => (1 : ℝ)) (g := φ)
          (by intro x hx; exact hx))
  have hqSourceSumInt : IntegrableOn
      (fun x => ∑ i : Fin d, qB x i * (x.p i * φ x)) V volume := by
    change Integrable (fun x => ∑ i : Fin d, qB x i * (x.p i * φ x))
      (volume.restrict V)
    exact integrable_finsetSum Finset.univ (fun i hi => hQSourceCoordInt i)
  have hdriftSourceSumInt : IntegrableOn
      (fun x => ∑ i : Fin d, driftSourceCoord i x) V volume := by
    change Integrable (fun x => ∑ i : Fin d, driftSourceCoord i x)
      (volume.restrict V)
    exact integrable_finsetSum Finset.univ (fun i hi => hdriftSourceCoordInt i)
  have hqSourceAlg (x : Phase d) : qSource x =
      ∑ i : Fin d, qB x i * (x.p i * φ x) := by
    dsimp [qSource, qB]
    rw [cuspWeakBarrierInnerCoordinateSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hdriftSourceAlg (x : Phase d) : driftSource x =
      ∑ i : Fin d, driftSourceCoord i x := by
    dsimp [driftSource, driftSourceCoord, pB, a]
    rw [cuspWeakBarrierInnerCoordinateSum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [PiLp.add_apply, PiLp.smul_apply]
    ring
  have hqSourceInt : IntegrableOn qSource V volume := by
    have heq : qSource = fun x => ∑ i : Fin d, qB x i * (x.p i * φ x) := by
      funext x
      exact hqSourceAlg x
    rw [heq]
    exact hqSourceSumInt
  have hdriftSourceInt : IntegrableOn driftSource V volume := by
    have heq : driftSource = fun x => ∑ i : Fin d, driftSourceCoord i x := by
      funext x
      exact hdriftSourceAlg x
    rw [heq]
    exact hdriftSourceSumInt
  exact ⟨by simpa [qSource, qB] using hqSourceInt,
    by simpa [driftSource, a, pB] using hdriftSourceInt,
    by simpa [diffusionSource] using hlapSourceInt⟩

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches): the frozen
momentum gradient is weak, the barrier solves the forward Lebesgue weak equation with source
`-generator`, and that source is locally square-integrable. -/
theorem cuspWeakBarrierGeneratorData {d : ℕ} {V : Set (Phase d)} (hV : IsOpen V)
    {B : Phase d → ℝ} (hB : LocallyLipschitzOn V B)
    (hB₂ : ∀ x ∈ V,
      ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hG : LocallyLipschitzOn V
      (fun x => GKEK.gradP (fun w => B w.2) (0, x)))
    {U : Pos d → ℝ} (hU : LocallyLipschitz U)
    {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) :
    let f : Phase d → ℝ :=
      fun x => -GKEK.generator U γ ε (fun w => B w.2) (0, x)
    GKEK.HasWeakMomentumGradientOn V B
        (fun x => GKEK.gradP (fun w => B w.2) (0, x)) ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward V U γ ε B f ∧
      GKEK.LocallyMemLpOn volume V f := by
  have _hε : 0 < ε := hε
  dsimp
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  let f : Phase d → ℝ := fun x => -GKEK.generator U γ ε (fun w => B w.2) (0, x)
  have hGlocal : LocallyLipschitzOn V G := by simpa [G] using hG
  have hdiffusion := cuspWeakBarrierMomentumDiffusion hV hB hB₂ hGlocal
  have hsourceMem := cuspWeakBarrierGeneratorLocallyMemLp hV hB hB₂ hGlocal hU γ ε
  have hsourceLoc : LocallyIntegrableOn f V volume :=
    cuspWeakBarrierLocallyMemLpToLocallyIntegrable hV hsourceMem
  have hBLoc : LocallyIntegrableOn B V volume :=
    hB.continuousOn.locallyIntegrableOn hV.measurableSet
  refine ⟨hdiffusion.1, ?_, hsourceMem⟩
  refine ⟨hV, hBLoc, hsourceLoc, ?_⟩
  intro φ hφ hφV
  let qφ : Phase d → Pos d := fun x => GKEK.gradQ (fun z => φ z.2) (0, x)
  let pφ : Phase d → Pos d := fun x => GKEK.gradP (fun z => φ z.2) (0, x)
  let qB : Phase d → Pos d := fun x => GKEK.gradQ (fun z => B z.2) (0, x)
  let pB : Phase d → Pos d := fun x => GKEK.gradP (fun z => B z.2) (0, x)
  let lapφ : Phase d → ℝ := fun x => GKEK.lapP (fun z => φ z.2) (0, x)
  let lapB : Phase d → ℝ := fun x => GKEK.lapP (fun z => B z.2) (0, x)
  let a : Phase d → Pos d := fun x => gradient U x.q + γ • x.p
  let transportTerm : Phase d → ℝ := fun x => B x * inner ℝ x.p (qφ x)
  let driftTerm : Phase d → ℝ := fun x =>
    B x * (inner ℝ (a x) (pφ x) + γ * (d : ℝ) * φ x)
  let diffusionTerm : Phase d → ℝ := fun x => B x * lapφ x
  let qSource : Phase d → ℝ := fun x => inner ℝ x.p (qB x) * φ x
  let driftSource : Phase d → ℝ := fun x => inner ℝ (a x) (pB x) * φ x
  let diffusionSource : Phase d → ℝ := fun x => lapB x * φ x
  have hTestTerms := cuspWeakBarrierTestTermsIntegrable hV hB hU hφ hφV (γ := γ)
  have htransportInt : IntegrableOn transportTerm V volume := by
    simpa [transportTerm, qφ] using hTestTerms.1
  have hdriftInt : IntegrableOn driftTerm V volume := by
    simpa [driftTerm, a, pφ] using hTestTerms.2.1
  have hdiffusionInt : IntegrableOn diffusionTerm V volume := by
    simpa [diffusionTerm, lapφ] using hTestTerms.2.2
  have hSourceTerms := cuspWeakBarrierSourceTermsIntegrable
    hV hB hB₂ hGlocal hU hφ hφV (γ := γ)
  have hqSourceInt : IntegrableOn qSource V volume := by
    simpa [qSource, qB] using hSourceTerms.1
  have hdriftSourceInt : IntegrableOn driftSource V volume := by
    simpa [driftSource, a, pB] using hSourceTerms.2.1
  have hlapSourceInt : IntegrableOn diffusionSource V volume := by
    simpa [diffusionSource, lapB] using hSourceTerms.2.2
  have hSourcePoint (x : Phase d) : f x * φ x =
      -qSource x + driftSource x - γ * ε * diffusionSource x := by
    simp only [f, qSource, driftSource, diffusionSource, qB, pB, GKEK.generator]
    ring
  have hSourceLinear : (∫ x in V, f x * φ x ∂volume) =
      -(∫ x in V, qSource x ∂volume) +
        (∫ x in V, driftSource x ∂volume) -
        γ * ε * (∫ x in V, diffusionSource x ∂volume) := by
    have hLinearCombo :
        (∫ x, (-qSource x + driftSource x) -
          γ * ε * diffusionSource x ∂(volume.restrict V)) =
          -(∫ x in V, qSource x ∂volume) +
            (∫ x in V, driftSource x ∂volume) -
            γ * ε * (∫ x in V, diffusionSource x ∂volume) := by
      have hsum : (∫ x, -qSource x + driftSource x ∂(volume.restrict V)) =
          -(∫ x, qSource x ∂(volume.restrict V)) +
            ∫ x, driftSource x ∂(volume.restrict V) := by
        calc
          ∫ x, -qSource x + driftSource x ∂(volume.restrict V) =
              (∫ x, -qSource x ∂(volume.restrict V)) +
                ∫ x, driftSource x ∂(volume.restrict V) :=
            integral_add hqSourceInt.neg hdriftSourceInt
          _ = -(∫ x, qSource x ∂(volume.restrict V)) +
                ∫ x, driftSource x ∂(volume.restrict V) := by
            rw [integral_neg]
      have hscale : (∫ x, γ * ε * diffusionSource x ∂(volume.restrict V)) =
          γ * ε * ∫ x, diffusionSource x ∂(volume.restrict V) := by
        rw [integral_const_mul]
      calc
        (∫ x, (-qSource x + driftSource x) -
            γ * ε * diffusionSource x ∂(volume.restrict V)) =
            (∫ x, -qSource x + driftSource x ∂(volume.restrict V)) -
              ∫ x, γ * ε * diffusionSource x ∂(volume.restrict V) :=
          integral_sub (hqSourceInt.neg.add hdriftSourceInt)
            (hlapSourceInt.const_mul (γ * ε))
        _ = _ := by rw [hsum, hscale]
    calc
      ∫ x in V, f x * φ x ∂volume =
          ∫ x in V, -qSource x + driftSource x - γ * ε * diffusionSource x ∂volume := by
            apply setIntegral_congr_fun hV.measurableSet
            intro x hx
            exact hSourcePoint x
      _ = -(∫ x in V, qSource x ∂volume) +
            (∫ x in V, driftSource x ∂volume) -
            γ * ε * (∫ x in V, diffusionSource x ∂volume) := by
          exact hLinearCombo
  have hTransport := GKEK.Internal.Cusp.cuspWeakBarrierTransportPairing
    hV hB hφ hφV
  have hDrift := GKEK.Internal.Cusp.cuspWeakBarrierMomentumDriftPairing
    hV hB hU hγ hφ hφV
  have hDiffusion := hdiffusion.2 φ hφ hφV
  have hComboLinear : (∫ x in V,
      transportTerm x - driftTerm x - γ * ε * diffusionTerm x ∂volume) =
      (∫ x in V, transportTerm x ∂volume) -
        (∫ x in V, driftTerm x ∂volume) -
        γ * ε * (∫ x in V, diffusionTerm x ∂volume) := by
    have hsum : (∫ x, transportTerm x - driftTerm x ∂(volume.restrict V)) =
        (∫ x, transportTerm x ∂(volume.restrict V)) -
          ∫ x, driftTerm x ∂(volume.restrict V) :=
      integral_sub htransportInt hdriftInt
    have hscale : (∫ x, γ * ε * diffusionTerm x ∂(volume.restrict V)) =
        γ * ε * ∫ x, diffusionTerm x ∂(volume.restrict V) := by
      rw [integral_const_mul]
    change (∫ x, (transportTerm x - driftTerm x) -
      γ * ε * diffusionTerm x ∂(volume.restrict V)) = _
    calc
      (∫ x, (transportTerm x - driftTerm x) -
          γ * ε * diffusionTerm x ∂(volume.restrict V)) =
          (∫ x, transportTerm x - driftTerm x ∂(volume.restrict V)) -
            ∫ x, γ * ε * diffusionTerm x ∂(volume.restrict V) :=
        integral_sub (htransportInt.sub hdriftInt)
          (hdiffusionInt.const_mul (γ * ε))
      _ = _ := by rw [hsum, hscale]
  have hAdjointPoint (x : Phase d) : B x *
      (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) =
        transportTerm x - driftTerm x - γ * ε * diffusionTerm x := by
    simp [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint,
      transportTerm, driftTerm, diffusionTerm, qφ, pφ, lapφ, a]
    ring
  calc
    ∫ x in V, B x * (-GKEK.phaseLebesgueAdjointFor .forward U γ ε φ x) ∂volume =
        ∫ x in V, transportTerm x - driftTerm x -
          γ * ε * diffusionTerm x ∂volume := by
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      exact hAdjointPoint x
    _ = (∫ x in V, transportTerm x ∂volume) -
          (∫ x in V, driftTerm x ∂volume) -
          γ * ε * (∫ x in V, diffusionTerm x ∂volume) := hComboLinear
    _ = -(∫ x in V, qSource x ∂volume) +
          (∫ x in V, driftSource x ∂volume) -
          γ * ε * (∫ x in V, diffusionSource x ∂volume) := by
      rw [hTransport, hDrift, hDiffusion]
      ring
    _ = ∫ x in V, f x * φ x ∂volume := hSourceLinear.symm

end GKEK.Internal.Cusp

end
