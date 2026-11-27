/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.ShEqTube
public import GeometricKineticEK.Helper.Cusp.ShEqLongLimit
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesLongitudinalBarrier
public import GeometricKineticEK.Helper.Cusp.ShEqTransBarrier
public import GeometricKineticEK.Helper.Capacity.CaLemKineticContinuity
public import GeometricKineticEK.Helper.Capacity.CaTerminalEllipsoidLipschitz
public import GeometricKineticEK.Helper.Capacity.CaThmEnergy
public import GeometricKineticEK.Helper.Wells.EqPotentialSelectionCapacityIdentification
public import GeometricKineticEK.Helper.Cusp.ShEqTransStart
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesExitFlatness
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspProfileActionPosOfValue
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakComparisonChartEquiv
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspTubeIsOpen
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspLongitudinalBarrierRegularity
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspTransverseBarrierRegularity
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierTransportPairing
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierMomentumDriftPairing
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierMomentumDiffusion
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierGeneratorData
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspWeakBarrierDifference
public import GeometricKineticEK.Helper.Cusp.ShPropBranchesWeakComparison.CuspCompareOnTruncatedSlab
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! Support for the weak comparison step in the proof of Proposition (sh:prop:branches). -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cusp

private noncomputable def cuspWeakComparisonQDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk (EuclideanSpace.single i 1) 0

private noncomputable def cuspWeakComparisonPDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

set_option maxHeartbeats 400000 in
-- The proof transfers a weak derivative through the product-Lp phase coordinates.
private theorem cuspWeakComparisonQLineDerivative {d : ℕ} {D : Set (Phase d)}
    (hD : IsOpen D) {u : Phase d → ℝ} (hu : LocallyLipschitzOn D u) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u
      (fun x => GKEK.gradQ (fun z => u z.2) (0, x) i)
      (cuspWeakComparisonQDirection i) := by
  have hfull : TauCeti.HasWeakFDerivOn volume ⟨D, hD⟩ u (fderiv ℝ u) :=
    hu.hasWeakFDerivOn_fderiv
  have hline := hfull.hasWeakLineDerivOn (cuspWeakComparisonQDirection i)
  apply hline.congr_ae_deriv
  apply (MeasureTheory.ae_restrict_iff' hD.measurableSet).2
  filter_upwards [hu.ae_differentiableAt_of_mem (μ := volume) hD] with x hx hxD
  let e : Pos d := EuclideanSpace.single i 1
  let qslice : Pos d → ℝ := fun q => u (Phase.mk q x.p)
  have hphase : DifferentiableAt ℝ u x := hx hxD
  have hqmapCont : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hqmap : DifferentiableAt ℝ (fun q : Pos d => Phase.mk q x.p) x.q :=
    (hqmapCont.differentiable (by norm_num)).differentiableAt
  have hq : DifferentiableAt ℝ qslice x.q := hphase.comp x.q hqmap
  have hcoord (t : ℝ) : Phase.mk (x.q + t • e) x.p =
      x + t • cuspWeakComparisonQDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakComparisonQDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ u x (cuspWeakComparisonQDirection i) =
      fderiv ℝ qslice x.q e := by
    have h₁ : HasDerivAt (fun t : ℝ => u (x + t • cuspWeakComparisonQDirection i))
        (fderiv ℝ u x (cuspWeakComparisonQDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
        (fderiv ℝ qslice x.q e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
      have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
          (x.q + (0 : ℝ) • e) := by simpa using hq.hasFDerivAt
      exact hq0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => u (x + t • cuspWeakComparisonQDirection i)) =
        fun t => qslice (x.q + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradQ (fun z => u z.2) (0, x) i =
      fderiv ℝ qslice x.q e := by
    change gradient qslice x.q i = _
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left
  exact (hlineEq.trans hgradcoord.symm)

set_option maxHeartbeats 400000 in
-- This is the momentum-coordinate version of the preceding product-Lp transfer.
private theorem cuspWeakComparisonPLineDerivative {d : ℕ} {D : Set (Phase d)}
    (hD : IsOpen D) {u : Phase d → ℝ} (hu : LocallyLipschitzOn D u) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u
      (fun x => GKEK.gradP (fun z => u z.2) (0, x) i)
      (cuspWeakComparisonPDirection i) := by
  have hfull : TauCeti.HasWeakFDerivOn volume ⟨D, hD⟩ u (fderiv ℝ u) :=
    hu.hasWeakFDerivOn_fderiv
  have hline := hfull.hasWeakLineDerivOn (cuspWeakComparisonPDirection i)
  apply hline.congr_ae_deriv
  apply (MeasureTheory.ae_restrict_iff' hD.measurableSet).2
  filter_upwards [hu.ae_differentiableAt_of_mem (μ := volume) hD] with x hx hxD
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => u (Phase.mk x.q p)
  have hphase : DifferentiableAt ℝ u x := hx hxD
  have hpmapCont : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hpmap : DifferentiableAt ℝ (fun p : Pos d => Phase.mk x.q p) x.p :=
    (hpmapCont.differentiable (by norm_num)).differentiableAt
  have hp : DifferentiableAt ℝ pslice x.p := hphase.comp x.p hpmap
  have hcoord (t : ℝ) : Phase.mk x.q (x.p + t • e) =
      x + t • cuspWeakComparisonPDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakComparisonPDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ u x (cuspWeakComparisonPDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt (fun t : ℝ => u (x + t • cuspWeakComparisonPDirection i))
        (fderiv ℝ u x (cuspWeakComparisonPDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => u (x + t • cuspWeakComparisonPDirection i)) =
        fun t => pslice (x.p + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradP (fun z => u z.2) (0, x) i =
      fderiv ℝ pslice x.p e := by
    change gradient pslice x.p i = _
    calc
      gradient pslice x.p i = inner ℝ (gradient pslice x.p) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ pslice x.p e := inner_gradient_left
  exact (hlineEq.trans hgradcoord.symm)

/- A locally Lipschitz multiplier need not be globally Lipschitz on the testing domain.  The
localization theorem lets us use the product rule on a compactly contained subdomain. -/
private theorem cuspWeakComparisonLocallyLipschitzMultiplierLine {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {u u' ψ ψ' : Phase d → ℝ}
    (v : Phase d) (hu : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u u' v)
    (hψ : LocallyLipschitzOn D ψ)
    (hψ' : ∀ᵐ x ∂(volume.restrict D), lineDeriv ℝ ψ x v = ψ' x) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ (fun x => ψ x * u x)
      (fun x => ψ x * u' x + ψ' x * u x) v := by
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVΩ
  have hVD : (V : Set (Phase d)) ⊆ D := subset_closure.trans hVΩ
  have huV := hu.mono hVD
  obtain ⟨C, hC⟩ := (hψ.mono hVΩ).exists_lipschitzOnWith_of_compact hVc
  have hmult := huV.lipschitzOnWith_smul (hC.mono subset_closure)
  apply hmult.congr_ae_deriv
  have hψ'V : ∀ᵐ x ∂(volume.restrict (V : Set (Phase d))),
      lineDeriv ℝ ψ x v = ψ' x :=
    hψ'.filter_mono (ae_mono (Measure.restrict_mono_set volume hVD))
  filter_upwards [hψ'V] with x hx
  simp only [smul_eq_mul, hx]

private theorem cuspWeakComparisonPConstantFactorLine {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {a b b' : Phase d → ℝ}
    (v : Phase d) (ha : LocallyIntegrableOn a D volume)
    (hb : LocallyLipschitzOn D b)
    (haLine : ∀ x ∈ D, HasLineDerivAt ℝ a 0 x v)
    (hbLine : ∀ x ∈ D, HasLineDerivAt ℝ b (b' x) x v) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ (fun x => a x * b x)
      (fun x => a x * b' x) v := by
  have hzero : LocallyIntegrableOn (fun _ : Phase d => (0 : ℝ)) D volume :=
    locallyIntegrableOn_zero
  have haWeak : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ a (fun _ => 0) v :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt ha hzero haLine
  have hbDeriv : ∀ᵐ x ∂(volume.restrict D), lineDeriv ℝ b x v = b' x := by
    filter_upwards [ae_restrict_mem hD.measurableSet] with x hx
    exact (hbLine x hx).lineDeriv
  have hp := cuspWeakComparisonLocallyLipschitzMultiplierLine hD v haWeak hb hbDeriv
  have hEq : (fun x => b x * a x) =ᵐ[volume.restrict D] fun x => a x * b x :=
    Filter.Eventually.of_forall fun x => by ring
  have hDer : ∀ x, b x * 0 + b' x * a x = a x * b' x := by
    intro x
    ring
  exact (hp.congr_ae hEq).congr_ae_deriv (ae_of_all _ hDer)

private theorem cuspWeakComparisonTestQLineDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    lineDeriv ℝ φ x (cuspWeakComparisonQDirection i) =
      GKEK.gradQ (fun z => φ z.2) (0, x) i := by
  let e : Pos d := EuclideanSpace.single i 1
  let qslice : Pos d → ℝ := fun q => φ (Phase.mk q x.p)
  have hphase : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hqmapCont : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hqmap : DifferentiableAt ℝ (fun q : Pos d => Phase.mk q x.p) x.q :=
    (hqmapCont.differentiable (by norm_num)).differentiableAt
  have hq : DifferentiableAt ℝ qslice x.q := hphase.comp x.q hqmap
  have hcoord (t : ℝ) : Phase.mk (x.q + t • e) x.p =
      x + t • cuspWeakComparisonQDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakComparisonQDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ φ x (cuspWeakComparisonQDirection i) =
      fderiv ℝ qslice x.q e := by
    have h₁ : HasDerivAt (fun t : ℝ => φ (x + t • cuspWeakComparisonQDirection i))
        (fderiv ℝ φ x (cuspWeakComparisonQDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
        (fderiv ℝ qslice x.q e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
      have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
          (x.q + (0 : ℝ) • e) := by simpa using hq.hasFDerivAt
      exact hq0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => φ (x + t • cuspWeakComparisonQDirection i)) =
        fun t => qslice (x.q + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradQ (fun z => φ z.2) (0, x) i =
      fderiv ℝ qslice x.q e := by
    change gradient qslice x.q i = _
    calc
      gradient qslice x.q i = inner ℝ (gradient qslice x.q) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ qslice x.q e := inner_gradient_left
  rw [(hphase.lineDeriv_eq_fderiv), hlineEq, hgradcoord]

private theorem cuspWeakComparisonMomentumTestQDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i j : Fin d) (x : Phase d) :
    lineDeriv ℝ (fun y => y.p i * φ y) x (cuspWeakComparisonQDirection j) =
      x.p i * GKEK.gradQ (fun z => φ z.2) (0, x) j := by
  let v := cuspWeakComparisonQDirection j
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hφline : HasLineDerivAt ℝ φ (fderiv ℝ φ x v) x v := by
    exact hφd.hasFDerivAt.hasLineDerivAt v
  have hcoord : ∀ t : ℝ, (x + t • v).p i = x.p i := by
    intro t
    simp [v, cuspWeakComparisonQDirection, Phase.p, Phase.mk,
      WithLp.ofLp_add, WithLp.ofLp_smul]
  have hcoordLine : HasDerivAt (fun t : ℝ => (x + t • v).p i) 0 0 := by
    rw [show (fun t : ℝ => (x + t • v).p i) = fun _ => x.p i from funext hcoord]
    exact hasDerivAt_const 0 (x.p i)
  have hprod := hcoordLine.mul hφline
  have hprodLine : HasLineDerivAt ℝ (fun y => y.p i * φ y)
      (x.p i * fderiv ℝ φ x v) x v := by
    change HasDerivAt
      ((fun t : ℝ => (x + t • v).p i) * (fun t => φ (x + t • v))) _ 0
    simpa [hcoord 0] using hprod
  have hgrad : fderiv ℝ φ x v =
      GKEK.gradQ (fun z => φ z.2) (0, x) j := by
    rw [← hφd.lineDeriv_eq_fderiv]
    exact cuspWeakComparisonTestQLineDerivative φ hφ j x
  rw [hgrad] at hprodLine
  exact hprodLine.lineDeriv

private theorem cuspWeakComparisonTestPLineDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    lineDeriv ℝ φ x (cuspWeakComparisonPDirection i) =
      GKEK.gradP (fun z => φ z.2) (0, x) i := by
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  have hphase : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hpmapCont : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hpmap : DifferentiableAt ℝ (fun p : Pos d => Phase.mk x.q p) x.p :=
    (hpmapCont.differentiable (by norm_num)).differentiableAt
  have hp : DifferentiableAt ℝ pslice x.p := hphase.comp x.p hpmap
  have hcoord (t : ℝ) : Phase.mk x.q (x.p + t • e) =
      x + t • cuspWeakComparisonPDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakComparisonPDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ φ x (cuspWeakComparisonPDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt (fun t : ℝ => φ (x + t • cuspWeakComparisonPDirection i))
        (fderiv ℝ φ x (cuspWeakComparisonPDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => φ (x + t • cuspWeakComparisonPDirection i)) =
        fun t => pslice (x.p + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradP (fun z => φ z.2) (0, x) i =
      fderiv ℝ pslice x.p e := by
    change gradient pslice x.p i = _
    calc
      gradient pslice x.p i = inner ℝ (gradient pslice x.p) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ pslice x.p e := inner_gradient_left
  rw [(hphase.lineDeriv_eq_fderiv), hlineEq, hgradcoord]

private theorem cuspWeakComparisonMomentumTestPDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    lineDeriv ℝ (fun y => y.p i * φ y) x (cuspWeakComparisonPDirection i) =
      φ x + x.p i * GKEK.gradP (fun z => φ z.2) (0, x) i := by
  let v := cuspWeakComparisonPDirection i
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hφline : HasLineDerivAt ℝ φ (fderiv ℝ φ x v) x v :=
    hφd.hasFDerivAt.hasLineDerivAt v
  have hcoord : ∀ t : ℝ, (x + t • v).p i = x.p i + t := by
    intro t
    simp [v, cuspWeakComparisonPDirection, Phase.p, Phase.mk,
      WithLp.ofLp_add, WithLp.ofLp_smul]
  have hcoordLine : HasDerivAt (fun t : ℝ => (x + t • v).p i) 1 0 := by
    have hbase : HasDerivAt (fun t : ℝ => x.p i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.p i)
    have hcurve := hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoord)
    exact hcurve
  have hprod := hcoordLine.mul hφline
  have hprodLine : HasLineDerivAt ℝ (fun y => y.p i * φ y)
      (φ x + x.p i * fderiv ℝ φ x v) x v := by
    change HasDerivAt
      ((fun t : ℝ => (x + t • v).p i) * (fun t => φ (x + t • v))) _ 0
    simpa [hcoord 0] using hprod
  have hgrad : fderiv ℝ φ x v =
      GKEK.gradP (fun z => φ z.2) (0, x) i := by
    rw [← hφd.lineDeriv_eq_fderiv]
    exact cuspWeakComparisonTestPLineDerivative φ hφ i x
  rw [hgrad] at hprodLine
  exact hprodLine.lineDeriv

private theorem cuspWeakComparisonMomentumCoordinateContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun x : Phase d => x.p i) := by
  change ContDiff ℝ ∞ (fun x : Phase d =>
    EuclideanSpace.proj (𝕜 := ℝ) i x.p)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    WithLp.contDiff_ofLp.snd)

private theorem cuspWeakComparisonMomentumTestIsPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (fun x => x.p i * φ x) := by
  exact ⟨(cuspWeakComparisonMomentumCoordinateContDiff i).mul hφ.1, hφ.2.mul_left⟩

private theorem cuspWeakComparisonTestLapP {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, fderiv ℝ
        (fun p : Pos d => GKEK.gradP (fun z => φ z.2) (0, Phase.mk x.q p) i)
        x.p (EuclideanSpace.single i 1) := by
  let f : Pos d → ℝ := fun p => φ (Phase.mk x.q p)
  change Δ f x.p = _
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [EuclideanSpace.basisFun_apply, iteratedFDeriv_two_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have hf : ContDiff ℝ ∞ f := by
    dsimp [f]
    exact hφ.comp (WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id))
  have hi' :
      fderiv ℝ (fun p : Pos d => GKEK.gradP (fun z => φ z.2)
        (0, Phase.mk x.q p) i) x.p (EuclideanSpace.single i 1) =
        fderiv ℝ (fun p : Pos d => gradient f p i) x.p (EuclideanSpace.single i 1) := by
    rfl
  rw [hi']
  have hgradFun : (fun p : Pos d => gradient f p i) =
      fun p => fderiv ℝ f p (EuclideanSpace.single i 1) := by
    funext p
    calc
      gradient f p i = inner ℝ (gradient f p) (EuclideanSpace.single i 1) := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ f p (EuclideanSpace.single i 1) := inner_gradient_left
  rw [hgradFun]
  have hfderivCD : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (m := 1) (by simp)
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ f) x.p :=
    (hfderivCD.differentiable (by norm_num)).differentiableAt
  have heval : fderiv ℝ (fun p : Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
      x.p (EuclideanSpace.single i 1) =
      fderiv ℝ (fderiv ℝ f) x.p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
    rw [fderiv_clm_apply hfderiv (differentiableAt_const (EuclideanSpace.single i 1))]
    simp
  rw [heval]
  rfl

private theorem cuspWeakComparisonTestLapPAsFrozenGrad {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, GKEK.gradP
        (fun z => GKEK.gradP (fun w => φ w.2) (0, z.2) i) (0, x) i := by
  rw [cuspWeakComparisonTestLapP φ hφ x]
  apply Finset.sum_congr rfl
  intro i hi
  let g : Pos d → ℝ := fun p =>
    GKEK.gradP (fun w => φ w.2) (0, Phase.mk x.q p) i
  change fderiv ℝ g x.p (EuclideanSpace.single i 1) = gradient g x.p i
  calc
    fderiv ℝ g x.p (EuclideanSpace.single i 1) =
        inner ℝ (gradient g x.p) (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = gradient g x.p i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem cuspWeakComparisonTestGradPContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakComparisonPDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakComparisonTestPLineDerivative φ hφ i x).symm
  rw [heq]
  have hmap : ContDiff ℝ ∞ (fun x : Phase d => (x, cuspWeakComparisonPDirection i)) :=
    contDiff_id.prodMk contDiff_const
  exact (hφ.contDiff_fderiv_apply (m := ∞) (by simp)).comp hmap

private theorem cuspWeakComparisonTestGradPIsPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest
      (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) := by
  refine ⟨cuspWeakComparisonTestGradPContDiff φ hφ.1 i, ?_⟩
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakComparisonPDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakComparisonTestPLineDerivative φ hφ.1 i x).symm
  rw [heq]
  exact hφ.2.fderiv_apply (𝕜 := ℝ) (cuspWeakComparisonPDirection i)

private theorem cuspWeakComparisonTestGradQIsPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest
      (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakComparisonQDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakComparisonTestQLineDerivative φ hφ.1 i x).symm
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  · rw [heq]
    exact hφ.2.fderiv_apply (𝕜 := ℝ) (cuspWeakComparisonQDirection i)

private theorem cuspWeakComparisonTestGradPTsupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakComparisonPDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakComparisonTestPLineDerivative φ hφ.1 i x).symm
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakComparisonPDirection i)

private theorem cuspWeakComparisonTestGradQTsupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakComparisonQDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakComparisonTestQLineDerivative φ hφ.1 i x).symm
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakComparisonQDirection i)

private theorem cuspWeakComparisonWeakLineSetIntegral {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {u u' : Phase d → ℝ} (v : Phase d)
    (hline : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u u' v)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (hφD : tsupport φ ⊆ D) :
    ∫ x in D, lineDeriv ℝ φ x v * u x ∂volume =
      -∫ x in D, φ x * u' x ∂volume := by
  let ψ : TestFunction ⟨D, hD⟩ ℝ (⊤ : ℕ∞) := ⟨φ, hφ.1, hφ.2, hφD⟩
  have hleft : ∫ x in D, lineDeriv ℝ φ x v * u x ∂volume =
      ∫ x, lineDeriv ℝ φ x v * u x ∂volume := by
    exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (w := u) ψ v
  have hright : ∫ x in D, φ x * u' x ∂volume =
      ∫ x, φ x * u' x ∂volume := by
    exact TauCeti.setIntegral_smul_eq_integral_smul
      (μ := volume) (w := u') ψ
  calc
    ∫ x in D, lineDeriv ℝ φ x v * u x ∂volume =
        ∫ x, lineDeriv ℝ φ x v * u x ∂volume := hleft
    _ = -∫ x, φ x * u' x ∂volume := by
          simpa only [ψ, TestFunction.coe_mk, smul_eq_mul] using
            hline.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    _ = -∫ x in D, φ x * u' x ∂volume := by
          rw [← hright]

private theorem cuspWeakComparisonTestLapPLineDerivatives {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, lineDeriv ℝ
        (fun y => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakComparisonPDirection i) := by
  rw [cuspWeakComparisonTestLapPAsFrozenGrad φ hφ x]
  apply Finset.sum_congr rfl
  intro i hi
  exact (cuspWeakComparisonTestPLineDerivative
    (fun y => GKEK.gradP (fun z => φ z.2) (0, y) i)
    (cuspWeakComparisonTestGradPContDiff φ hφ i) i x).symm

private theorem cuspWeakComparisonTerminalBall {d : ℕ} (U : Pos d → ℝ) (lam : ℝ)
    (q : Pos d) (A : Set (Phase d)) (hA : GKEK.IsTerminal U lam q A) :
    ∃ r : ℝ, 0 < r ∧ Metric.ball (Phase.mk q 0) r ⊆ A := by
  rcases hA.1 with ⟨θ, R, hθ, hR, hAeq⟩
  refine ⟨R / (2 + |θ|), div_pos hR (by positivity), ?_⟩
  intro x hx
  rw [hAeq, GKEK.tiltedEllipsoid]
  have hs : ‖x - Phase.mk q 0‖ < R / (2 + |θ|) := by
    simpa [dist_eq_norm] using Metric.mem_ball.mp hx
  have hq : ‖x.q - q‖ ≤ ‖x - Phase.mk q 0‖ := by
    have h := WithLp.norm_fst_le (Pos d) (x - Phase.mk q 0)
    simpa [GKEK.Phase.q, GKEK.Phase.mk] using h
  have hp : ‖x.p‖ ≤ ‖x - Phase.mk q 0‖ := by
    have h := WithLp.norm_snd_le (Pos d) (x - Phase.mk q 0)
    simpa [GKEK.Phase.p, GKEK.Phase.mk] using h
  have hqR : ‖x.q - q‖ < R / (2 + |θ|) := lt_of_le_of_lt hq hs
  have hpR : ‖x.p‖ < R / (2 + |θ|) := lt_of_le_of_lt hp hs
  have hsecond : ‖x.p + θ • (x.q - q)‖ ≤
      (1 + |θ|) * ‖x - Phase.mk q 0‖ := by
    calc
      ‖x.p + θ • (x.q - q)‖ ≤ ‖x.p‖ + ‖θ • (x.q - q)‖ := norm_add_le _ _
      _ = ‖x.p‖ + |θ| * ‖x.q - q‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖x - Phase.mk q 0‖ + |θ| * ‖x - Phase.mk q 0‖ :=
        add_le_add hp (mul_le_mul_of_nonneg_left hq (abs_nonneg θ))
      _ = (1 + |θ|) * ‖x - Phase.mk q 0‖ := by ring
  have hsquare : (2 + |θ|) ^ 2 * ‖x - Phase.mk q 0‖ ^ 2 < R ^ 2 := by
    have hden : 0 < 2 + |θ| := by positivity
    have hmul : ‖x - Phase.mk q 0‖ * (2 + |θ|) < R := (lt_div_iff₀ hden).mp hs
    have hmul' : (2 + |θ|) * ‖x - Phase.mk q 0‖ < R := by nlinarith [hmul]
    have hnonneg : 0 ≤ (2 + |θ|) * ‖x - Phase.mk q 0‖ := by positivity
    have hRnn : 0 ≤ R := le_of_lt hR
    have := (sq_lt_sq₀ hnonneg hRnn).2 hmul'
    simpa [mul_pow] using this
  have hcoeff : 1 + (1 + |θ|) ^ 2 ≤ (2 + |θ|) ^ 2 := by
    nlinarith [sq_nonneg |θ|, abs_nonneg θ]
  have hq2 : ‖x.q - q‖ ^ 2 ≤ ‖x - Phase.mk q 0‖ ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hq
  have hsecond2 : ‖x.p + θ • (x.q - q)‖ ^ 2 ≤
      ((1 + |θ|) * ‖x - Phase.mk q 0‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hsecond
  change ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤ R ^ 2
  apply le_of_lt
  calc
    ‖x.q - q‖ ^ 2 + ‖x.p + θ • (x.q - q)‖ ^ 2 ≤
        ‖x - Phase.mk q 0‖ ^ 2 +
          ((1 + |θ|) * ‖x - Phase.mk q 0‖) ^ 2 := add_le_add hq2 hsecond2
    _ ≤ (2 + |θ|) ^ 2 * ‖x - Phase.mk q 0‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x - Phase.mk q 0‖), hcoeff]
    _ < R ^ 2 := hsquare

/-- Source-side data for the Wells selector used in the weak comparison step in the proof of
Proposition (sh:prop:branches): its global weak momentum gradient and homogeneous exterior equation.
-/
theorem cuspTubeWeakComparisonSelectorData {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb)
    (lam γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) :
    ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) G ∧
      GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) 0 := by
  classical
  obtain ⟨c, hc, C, hconf0⟩ := hstand.coercive
  let C₀ : ℝ := max C 0
  have hconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, hc, C₀, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  have hqa_min : IsLocalMin U qa := by
    have hmem : qa ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hqb_min : IsLocalMin U qb := by
    have hmem : qb ∈ {q | IsLocalMin U q} := by rw [hstand.minima]; simp
    exact hmem
  have hminima : ∀ q, IsLocalMin U q → q = qa ∨ q = qb := by
    intro q hq
    have hmem : q ∈ ({qa, qb} : Set (Pos d)) := by
      rw [← hstand.minima]
      exact hq
    simpa using hmem
  have hconfWells : ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q := by
    refine ⟨c, C₀, hc, le_max_right _ _, ?_⟩
    intro q
    have hC : C ≤ C₀ := le_max_left _ _
    dsimp [C₀]
    linarith [hconf0 q]
  obtain ⟨hkCont, hCont, hpointCont, hstationaryCont,
      hrangeCont, hcontinuousCont, hholderCont, hExteriorCont⟩ :=
    GKEK.Internal.Capacity.kineticContinuity hd U hstand.lip hstand.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hstand.ne hAB
  obtain ⟨A', B', hAeq, hBeq, hpack⟩ :=
    GKEK.Internal.Capacity.energyTheorem hd U hstand.lip hstand.nonneg hconf
      γ ε hγ hε qa qb lam A B hA hB hstand.ne hAB
  rcases hpack with
    ⟨hAB', hk, hkStar, h, hStar, μA, μB, ηA, ηB, G,
      hpoint, hrange, hstationary, hcontinuous, hholder,
      hfiniteA, hfiniteB, hfiniteηA, hfiniteηB,
      hfrontA, hfrontB, hfrontηA, hfrontηB,
      hpairForward, hpairAdjoint,
      hcontA, hcontB, hcontηA, hcontηB,
      hsourceMassEq, hWeakGrad, hGMem, hmassEnergy, hExterior,
      hboundaryA, hboundaryB, hpositive⟩
  obtain ⟨rA, hrA, hAball⟩ := cuspWeakComparisonTerminalBall U lam qa A hA
  obtain ⟨rB, hrB, hBball⟩ := cuspWeakComparisonTerminalBall U lam qb B hB
  have hA_ball : Metric.ball (Phase.mk qa 0) rA ⊆ A'.1 := by rw [hAeq]; exact hAball
  have hB_ball : Metric.ball (Phase.mk qb 0) rB ⊆ B'.1 := by rw [hBeq]; exact hBball
  have hA_well : A'.1 ⊆ GKEK.well U lam (Phase.mk qa 0) := by rw [hAeq]; exact hA.2
  have hB_well : B'.1 ⊆ GKEK.well U lam (Phase.mk qb 0) := by rw [hBeq]; exact hB.2
  have hstationaryCont' : ∀ k,
      GKEK.WeakNegativeGeneratorEquationOn .forward Set.univ U γ ε (hkCont k).1
        (fun x => k.1 * A'.1.indicator (fun _ => (1 : ℝ)) x -
          k.1 * (interior A'.1 ∪ interior B'.1).indicator (fun _ => (1 : ℝ)) x *
            (hkCont k).1 x) := by
    intro k
    simpa only [← hAeq, ← hBeq] using hstationaryCont k
  have hselected := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    (by omega : 0 < d) U hstand.lip hstand.nonneg hconfWells qa qb hqa_min hqb_min
    hstand.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .forward hk h (fun k => (hstationary k).1)
      (fun x => (hpoint x).1)
  have hselectedCont := GKEK.Internal.Wells.potentialSelectionCapacityIdentification
    (by omega : 0 < d) U hstand.lip hstand.nonneg hconfWells qa qb hqa_min hqb_min
    hstand.ne hminima γ ε lam rA rB hγ hε hrA hrB A' B' hAB' hA_ball hB_ball
    hA_well hB_well .forward hkCont hCont hstationaryCont' hpointCont
  have hselectedEq : GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = h := by
    funext x
    have hx := hselected x
    rw [← hAeq, ← hBeq]
    exact hx
  have hselectedContEq :
      GKEK.Internal.Wells.selectedForwardPotential U γ ε A B = hCont := by
    funext x
    have hx := hselectedCont x
    rw [← hAeq, ← hBeq]
    exact hx
  refine ⟨G, ?_, ?_⟩
  · simpa only [hselectedEq] using hWeakGrad
  · rw [hselectedContEq]
    change GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε hCont
      (fun _ => (0 : ℝ))
    exact hExteriorCont

set_option linter.style.longLine false in
set_option maxHeartbeats 400000 in
-- The shared tube geometry has a large dependent target; this packages its fixed barriers.
/-- Partial support for the weak comparison step in the proof of Proposition (sh:prop:branches):
construct one centerline and fixed positive longitudinal and transverse barrier coefficients before
the nested `K` choices. The remaining comparison argument is not part of this helper. -/
theorem cuspTubeWeakComparisonBarrierCoefficients {d : ℕ}
    (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ)
    (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb)
    (hstand : GKEK.Standing U qa qb)
    (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (lam : ℝ) (hlam : lam < geo.height) (hlevel : GKEK.IsLevel U qa qb lam)
    (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A)
    (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) :
    ∃ δ₀ c₀ C₀ ε₀ c₂ thetaStar, ∃ Ebar : ℝ → ℝ → ℝ,
      ∃ (Cparallel Cperp : ℝ),
        0 < Cparallel ∧ 0 < Cperp ∧
        0 < δ₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < ε₀ ∧ 0 < c₂ ∧ 0 < thetaStar ∧
        2 * thetaStar ≤ c₂ ∧
        (∀ ε ∈ Ioo 0 ε₀,
          Ebar ε 0 = ε * P ^ 2 / 2 ∧
            ∀ t ∈ Icc 0 δ₀,
              HasDerivAt (Ebar ε)
                (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) -
                  Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t) ∧
        (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀,
          c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧
            2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) ∧
        Filter.Tendsto
          (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
          (nhdsWithin 0 (Ioo 0 δ₀)) (nhds 0) := by
  classical
  obtain ⟨δ₀, c₀, C₀, ε₀, c₂, thetaStar, Ebar,
      hδ₀, hc₀, hC₀, _, hε₀, hc₂, htheta, htheta₂, hcurve, hspeed,
      hwidth, hexit, hKcalibration⟩ :=
    cuspTubeGeometry hd U qa qb geo hstand lam hlam hlevel A B hA hB hAB force
      hsharp γ P hγ hP
  obtain ⟨Cparallel, hCparallel, _⟩ :=
    cuspLongitudinalBarrierConstruction hd U qa qb geo hstand hsharp force lam γ P hlam
      hlevel A B hA hB hAB hγ hP δ₀ c₀ C₀ ε₀ c₂ thetaStar Ebar hδ₀ hc₀ hC₀ hε₀
      hc₂ htheta hcurve hspeed hwidth (by
        refine ⟨htheta₂, hexit, ?_⟩
        intro K hK
        obtain ⟨δK, hδK, hδKle, hδ⟩ := hKcalibration K hK
        refine ⟨δK, hδK, hδKle, ?_⟩
        intro δ hδmem
        obtain ⟨εδ, hεδ, hεdata⟩ := hδ δ hδmem
        let εsmall : ℝ := min ε₀ εδ / 2
        have hminpos : 0 < min ε₀ εδ := lt_min hε₀ hεδ
        have hεsmallpos : 0 < εsmall := by dsimp [εsmall]; positivity
        have hεsmalllt : εsmall < min ε₀ εδ := by
          dsimp [εsmall]
          nlinarith [hminpos]
        have hεsmallle : εsmall ≤ min ε₀ εδ := le_of_lt hεsmalllt
        have hεsmallleεδ : εsmall ≤ εδ := le_trans hεsmallle (min_le_right ε₀ εδ)
        have hεsmallmem : εsmall ∈ Ioo 0 (min ε₀ εδ) :=
          ⟨hεsmallpos, hεsmalllt⟩
        obtain ⟨hεf, hbody⟩ := hεdata εsmall hεsmallmem
        obtain ⟨_, _, hthetaSmall, _, _, _, _, _, _, _, _, _, _, _, _, hExitBoundary⟩ := hbody
        refine ⟨εsmall, hεsmallpos, hεf, ?_⟩
        intro ε hε
        have hεsource : ε ∈ Ioo 0 (min ε₀ εδ) := by
          refine ⟨hε.1, ?_⟩
          exact lt_of_lt_of_le hε.2 (min_le_min le_rfl hεsmallleεδ)
        obtain ⟨_, hbody⟩ := hεdata ε hεsource
        obtain ⟨_, _, hthetaSmall, _, _, _, _, _, _, _, _, _, _, _, _, hExitBoundary⟩ := hbody
        exact ⟨hthetaSmall, hExitBoundary⟩)
  obtain ⟨Cperp, hCperp, _⟩ :=
    cuspTransverseBarrierSuperSolution hd U qa qb geo hstand force γ c₀ C₀ hγ hc₀ hC₀
  exact ⟨δ₀, c₀, C₀, ε₀, c₂, thetaStar, Ebar, Cparallel, Cperp,
    hCparallel, hCperp, hδ₀, hc₀, hC₀, hε₀, hc₂, htheta, htheta₂,
    hcurve, hspeed, hwidth⟩

private theorem cuspWeakComparisonTubeInterior {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} (U : Pos d → ℝ)
    (hU : LocallyLipschitz U) {qa qb : Pos d}
    (geo : CuspGeometrySeparation hd U qa qb)
    (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y))
    (A B : Set (Phase d)) (γ ε K δ δ₀ θ Cparallel Cperp c₀ C₀ : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hK : 1 ≤ K) (hδ : 0 < δ)
    (hδδ₀ : δ < δ₀) (hδa : δ < force.positive.controls.a₁)
    (hθ : 0 < θ) (hCparallel : 0 < Cparallel) (hc₀ : 0 < c₀) (_hC₀ : 0 < C₀)
    (Ebar : ℝ → ℝ) (hcurve : ∀ t ∈ Icc 0 δ₀,
      HasDerivAt Ebar
        (γ * (ε / Real.sqrt (2 * (Ebar t + geo.unstable t)) -
          Real.sqrt (2 * (Ebar t + geo.unstable t)))) t)
    (hspeed : ∀ t ∈ Icc 0 δ₀,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar t + geo.unstable t) ∧
        2 * (Ebar t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t))
    (hcompact : IsCompact (closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ)))
    (hpos : ∀ z ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      0 < (WithLp.ofLp z.2).1 ∧
        c₀ / 2 * (ε + geo.unstable (WithLp.ofLp z.1).1) ≤ (WithLp.ofLp z.2).1 ^ 2 ∧
        (WithLp.ofLp z.2).1 ^ 2 ≤ 2 * C₀ * (ε + geo.unstable (WithLp.ofLp z.1).1))
    (havoid : ∀ z ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 ∉ A ∪ B)
    (hfront : ∀ z ∈ frontier (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
          Ebar (WithLp.ofLp z.1).1| = θ * (ε + geo.unstable (WithLp.ofLp z.1).1) ∨
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
            (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
          K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) ∨
        (WithLp.ofLp z.1).1 = 0 ∨ (WithLp.ofLp z.1).1 = δ)
    (hBparallelNN : ∀ z ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      0 ≤ cuspLongitudinalBarrier geo.unstable force.positive.controls.F
        force.positive.controls.k Cparallel force.positive.controls.C_R
        force.positive.controls.b ε θ K δ Ebar (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1)
    (hBparallelFace : ∀ z ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      |(WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable (WithLp.ofLp z.1).1 -
          Ebar (WithLp.ofLp z.1).1| = θ * (ε + geo.unstable (WithLp.ofLp z.1).1) →
        1 ≤ cuspLongitudinalBarrier geo.unstable force.positive.controls.F
          force.positive.controls.k Cparallel force.positive.controls.C_R
          force.positive.controls.b ε θ K δ Ebar (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1)
    (hBparallelAE : ∀ᵐ z ∂(volume.restrict (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ)),
      GKEK.generator U γ ε
        (fun w : ℝ × Phase d => cuspLongitudinalBarrier geo.unstable
          force.positive.controls.F force.positive.controls.k Cparallel
          force.positive.controls.C_R force.positive.controls.b ε θ K δ Ebar
          (WithLp.ofLp (geo.chart w.2.q)).1
          (WithLp.ofLp (geo.chart.linearIsometryEquiv w.2.p)).1)
        (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ 0)
    (_hCperp : 0 < Cperp)
    (hBperpNN : ∀ z ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      0 ≤ cuspTransverseBarrier
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
        geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2)
    (hBperpFace : ∀ z ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 =
        K * (ε + force.positive.controls.k (WithLp.ofLp z.1).1) →
      1 ≤ cuspTransverseBarrier
        (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
        geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
        (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2)
    (hBperpAE : ∀ᵐ z ∂(volume.restrict (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ)),
      GKEK.generator U γ ε
        (fun w : ℝ × Phase d => cuspTransverseBarrier
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
          geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
          (WithLp.ofLp (geo.chart w.2.q)).1 (WithLp.ofLp (geo.chart w.2.q)).2
          (WithLp.ofLp (geo.chart.linearIsometryEquiv w.2.p)).2)
        (0, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ 0)
    (h : Phase d → ℝ) (hhcont : Continuous h)
    (hhrange : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hhG : ∃ G, GKEK.HasWeakMomentumGradientOn Set.univ h G)
    (hhEq : GKEK.WeakNegativeGeneratorEquationOn .forward (A ∪ B)ᶜ U γ ε h 0)
    (Kδ : Set (Phase d)) (hM0 : 0 ≤ sSup (h '' Kδ))
    (hM : ∀ z ∈ closure (cuspTube
      (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ),
      (WithLp.ofLp z.1).1 = δ →
        h (cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
          (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ sSup (h '' Kδ)) :
    ∀ z ∈ cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
      geo.unstable force.positive.controls.k Ebar ε θ K δ,
      h (cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
        (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤
        sSup (h '' Kδ) +
          cuspLongitudinalBarrier geo.unstable force.positive.controls.F
            force.positive.controls.k Cparallel force.positive.controls.C_R
            force.positive.controls.b ε θ K δ Ebar (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1 +
          cuspTransverseBarrier
            (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
            geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
            (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2 := by
  classical
  let Y := cuspTransverseWell geo.transverse geo.saddleRadius
  let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
  let tube := cuspTube Y Q geo.unstable force.positive.controls.k Ebar ε θ K δ
  let chartPt := fun z : Chart (d - 1) × Chart (d - 1) =>
    cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
      (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2
  let Bpar := fun z : Chart (d - 1) × Chart (d - 1) =>
    cuspLongitudinalBarrier geo.unstable force.positive.controls.F force.positive.controls.k
      Cparallel force.positive.controls.C_R force.positive.controls.b ε θ K δ Ebar
      (WithLp.ofLp z.1).1 (WithLp.ofLp z.2).1
  let Bperp := fun z : Chart (d - 1) × Chart (d - 1) =>
    cuspTransverseBarrier
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
      geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp
      (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).2
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hGcont : Continuous geo.transverse :=
    continuousOn_univ.mp (geo.transverse_convex.continuousOn isOpen_univ)
  have hWLL : LocallyLipschitz (cuspPlaneData geo.chart U geo.height
      geo.unstable geo.transverse).potential := by
    have hcoord : LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
        geo.chart.symm (WithLp.toLp 2 ((0 : ℝ), y))) := by
      have h1 : LipschitzWith 1
          (fun y : EuclideanSpace ℝ (Fin (d - 1)) => ((0 : ℝ), y)) := by
        simpa using (LipschitzWith.const (0 : ℝ)).prodMk LipschitzWith.id
      exact ((AffineIsometryEquiv.lipschitzWith geo.chart.symm).comp
        ((WithLp.prod_lipschitzWith_toLp 2 ℝ _).comp h1)).locallyLipschitz
    have hG' : LocallyLipschitz geo.transverse := geo.transverse_convex.locallyLipschitz
    have hsum : LocallyLipschitz (fun y : EuclideanSpace ℝ (Fin (d - 1)) =>
        geo.transverse y +
          (U (geo.chart.symm (WithLp.toLp 2 ((0 : ℝ), y))) -
            (geo.height - geo.unstable 0 + geo.transverse y))) :=
      hG'.add ((hU.comp hcoord).sub ((LocallyLipschitz.const _).add hG'))
    simpa [cuspPlaneData, cuspRemainder] using hsum
  obtain ⟨e, he_apply, he_symm, he_mp⟩ := cuspWeakComparisonChartEquiv geo.chart
  have hchartPt : chartPt = e := funext fun z => (he_apply z).symm
  have hcoord : ∀ z, cuspPhaseCoordinates geo.chart (e z) = z := fun z =>
    (he_symm (e z)).symm.trans (e.symm_apply_apply z)
  have hYopen : IsOpen Y := isOpen_lt hGcont continuous_const
  have hQcont : Continuous (fun z : EuclideanSpace ℝ (Fin (d - 1)) ×
      EuclideanSpace ℝ (Fin (d - 1)) => Q z.1 z.2) :=
    (hWLL.continuous.comp continuous_fst).add
      (((continuous_norm.comp continuous_snd).pow 2).div_const 2)
  have hkcont : ContinuousOn force.positive.controls.k (Ioo 0 δ) :=
    force.positive.controls.k_locally_lipschitz.continuousOn.mono
      (fun t ht => ⟨ht.1.le, lt_trans ht.2 hδa⟩)
  have hEcont : ContinuousOn Ebar (Ioo 0 δ) := fun t ht =>
    (hcurve t ⟨ht.1.le, (ht.2.trans hδδ₀).le⟩).continuousAt.continuousWithinAt
  have htubeOpen : IsOpen tube := cuspTubeIsOpen hYopen hQcont hfcont hkcont hEcont
  have hR : δ < min δ₀ force.positive.controls.a₁ := lt_min hδδ₀ hδa
  have hR₀ : min δ₀ force.positive.controls.a₁ ≤ δ₀ := min_le_left _ _
  have hRa : min δ₀ force.positive.controls.a₁ ≤ force.positive.controls.a₁ :=
    min_le_right _ _
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hq1 : Continuous (fun x : Phase d => (WithLp.ofLp (geo.chart x.q)).1) :=
    continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 ℝ _).comp
      (geo.chart.continuous.comp (WithLp.continuous_fst 2 _ _)))
  let V : Set (Phase d) := {x | (WithLp.ofLp (geo.chart x.q)).1 ∈
    Ioo 0 (min δ₀ force.positive.controls.a₁)}
  have hVopen : IsOpen V := isOpen_Ioo.preimage hq1
  have hq1coord : ∀ z, (WithLp.ofLp (geo.chart (e z).q)).1 = (WithLp.ofLp z.1).1 := by
    intro z
    have hz := congrArg (fun c => (WithLp.ofLp c.1).1) (hcoord z)
    simpa [cuspPhaseCoordinates] using hz
  have hp1coord : ∀ z,
      (WithLp.ofLp (geo.chart.linearIsometryEquiv (e z).p)).1 = (WithLp.ofLp z.2).1 := by
    intro z
    have hz := congrArg (fun c => (WithLp.ofLp c.2).1) (hcoord z)
    simpa [cuspPhaseCoordinates] using hz
  have hΩopen : IsOpen (e '' tube) := e.isOpenMap _ htubeOpen
  have hΩV : e '' tube ⊆ V := by
    rintro _ ⟨z, hz, rfl⟩
    change (WithLp.ofLp (geo.chart (e z).q)).1 ∈ Ioo 0 (min δ₀ force.positive.controls.a₁)
    rw [hq1coord]
    exact ⟨hz.1, lt_trans hz.2.1 hR⟩
  have hΩD : e '' tube ⊆ (A ∪ B)ᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' := havoid z (subset_closure hz)
    rw [he_apply z]
    exact hz'
  obtain ⟨hBparLL, hBparC2, hBparGradLL⟩ := cuspLongitudinalBarrierRegularity
    geo.chart force.positive.controls geo.unstable_convex geo.unstable_nonneg
    hγ hε hθ hK0 hCparallel hδ hR hRa hc₀
    (fun t ht => hcurve t ⟨ht.1.le, ht.2.le.trans hR₀⟩)
    (fun t ht => (hspeed t ⟨ht.1.le, ht.2.le.trans hR₀⟩).1)
  obtain ⟨hBperpLL, hBperpC2, hBperpGradLL⟩ := cuspTransverseBarrierRegularity
    geo.chart force.positive.controls geo.unstable_convex geo.unstable_nonneg hWLL
    (C := Cperp) hε hK0 hδ hR hRa
  obtain ⟨hBparGrad, hBparEq, hBparMem⟩ := cuspWeakBarrierGeneratorData
    hVopen hBparLL hBparC2 hBparGradLL hU hγ hε
  obtain ⟨hBperpGrad, hBperpEq, hBperpMem⟩ := cuspWeakBarrierGeneratorData
    hVopen hBperpLL hBperpC2 hBperpGradLL hU hγ hε
  let B₁ : Phase d → ℝ := fun x => cuspLongitudinalBarrier geo.unstable
    force.positive.controls.F force.positive.controls.k Cparallel force.positive.controls.C_R
    force.positive.controls.b ε θ K δ Ebar
    (WithLp.ofLp (geo.chart x.q)).1
    (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1
  let B₂ : Phase d → ℝ := fun x => cuspTransverseBarrier
    (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential geo.unstable
    force.positive.controls.k force.positive.controls.J ε K δ Cperp
    (WithLp.ofLp (geo.chart x.q)).1 (WithLp.ofLp (geo.chart x.q)).2
    (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).2
  have hq2coord : ∀ z, (WithLp.ofLp (geo.chart (e z).q)).2 = (WithLp.ofLp z.1).2 := by
    intro z
    have hz := congrArg (fun c => (WithLp.ofLp c.1).2) (hcoord z)
    simpa [cuspPhaseCoordinates] using hz
  have hp2coord : ∀ z,
      (WithLp.ofLp (geo.chart.linearIsometryEquiv (e z).p)).2 = (WithLp.ofLp z.2).2 := by
    intro z
    have hz := congrArg (fun c => (WithLp.ofLp c.2).2) (hcoord z)
    simpa [cuspPhaseCoordinates] using hz
  have hB1eq : ∀ z, B₁ (e z) = Bpar z := by
    intro z
    simp only [B₁, Bpar, hq1coord, hp1coord]
  have hB2eq : ∀ z, B₂ (e z) = Bperp z := by
    intro z
    simp only [B₂, Bperp, hq1coord, hq2coord, hp2coord]
  obtain ⟨G, hhGrad⟩ := hhG
  obtain ⟨hzGrad, hzEq⟩ := cuspWeakBarrierDifference hΩopen hΩV hΩD hU hγ hε
    (sSup (h '' Kδ)) hhGrad hBparGrad hBperpGrad hhEq hBparEq hBperpEq
  have hcompactΩ : IsCompact (closure (e '' tube)) := by
    rw [← e.image_closure]
    exact hcompact.image e.continuous
  have hΩpos : ∀ x ∈ e '' tube, 0 < (WithLp.ofLp (geo.chart x.q)).1 := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hq1coord]
    exact hz.1
  have hqle : ∀ z ∈ closure tube, (WithLp.ofLp z.1).1 ≤ δ := by
    intro z hz
    have hcl : IsClosed {z : Chart (d - 1) × Chart (d - 1) |
        (WithLp.ofLp z.1).1 ≤ δ} :=
      isClosed_le (continuous_fst.comp
        ((WithLp.prod_continuous_ofLp 2 ℝ _).comp continuous_fst)) continuous_const
    exact closure_minimal (fun z (hz : z ∈ tube) => hz.2.1.le) hcl hz
  have hslab : ∀ x ∈ closure (e '' tube),
      (WithLp.ofLp (geo.chart x.q)).1 ≤ δ ∧
        0 < (WithLp.ofLp (geo.chart.linearIsometryEquiv x.p)).1 := by
    intro x hx
    rw [← e.image_closure] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rw [hq1coord, hp1coord]
    exact ⟨hqle z hz, (hpos z hz).1⟩
  have hzcont : ContinuousOn (fun x => h x - sSup (h '' Kδ) - B₁ x - B₂ x) V :=
    (((hhcont.continuousOn.sub continuousOn_const).sub hBparLL.continuousOn).sub
      hBperpLL.continuousOn)
  have hf : GKEK.LocallyMemLpOn volume (e '' tube)
      (fun x => -GKEK.generator U γ ε (fun w => B₁ w.2) (0, x) +
        -GKEK.generator U γ ε (fun w => B₂ w.2) (0, x)) := by
    intro K hK hKΩ
    exact (hBparMem K hK (hKΩ.trans hΩV)).add (hBperpMem K hK (hKΩ.trans hΩV))
  have hmap := he_mp.restrict_image_emb e.measurableEmbedding tube
  have hfnn : ∀ᵐ x ∂(volume.restrict (e '' tube)),
      0 ≤ -GKEK.generator U γ ε (fun w => B₁ w.2) (0, x) +
        -GKEK.generator U γ ε (fun w => B₂ w.2) (0, x) := by
    have h1 : ∀ᵐ z ∂(volume.restrict tube),
        0 ≤ -GKEK.generator U γ ε (fun w => B₁ w.2) (0, e z) +
          -GKEK.generator U γ ε (fun w => B₂ w.2) (0, e z) := by
      filter_upwards [hBparallelAE, hBperpAE] with z h1 h2
      rw [← he_apply z] at h1 h2
      linarith
    have h2 := (e.measurableEmbedding.ae_map_iff (μ := volume.restrict tube)
      (p := fun x => 0 ≤ -GKEK.generator U γ ε (fun w => B₁ w.2) (0, x) +
        -GKEK.generator U γ ε (fun w => B₂ w.2) (0, x))).2 h1
    rwa [hmap.map_eq] at h2
  have hboundary : ∀ x ∈ frontier (e '' tube),
      0 < (WithLp.ofLp (geo.chart x.q)).1 →
        (fun x => h x - sSup (h '' Kδ) - B₁ x - B₂ x) x ≤ 0 := by
    intro x hx hq
    rw [← e.image_frontier] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    have hzcl : z ∈ closure tube := frontier_subset_closure hz
    change h (e z) - sSup (h '' Kδ) - B₁ (e z) - B₂ (e z) ≤ 0
    rw [hB1eq, hB2eq]
    have hwrange := (hhrange (e z)).2
    have hpar := hBparallelNN z hzcl
    have hperp := hBperpNN z hzcl
    rw [hq1coord] at hq
    rcases hfront z hz with hface | hface | hleft | hright
    · have hface' := hBparallelFace z hzcl hface
      linarith
    · have hface' := hBperpFace z hzcl hface
      linarith
    · exact absurd hleft hq.ne'
    · have hM := hM z hzcl hright
      rw [← he_apply z] at hM
      linarith
  have hz0 := cuspCompareOnTruncatedSlab hU geo.chart hγ hε hR hΩopen hcompactΩ
    hΩpos hslab hzGrad hzcont hzEq hf hfnn hboundary
  intro z hz
  have hz' := hz0 (e z) ⟨z, hz, rfl⟩
  change h (e z) - sSup (h '' Kδ) - B₁ (e z) - B₂ (e z) ≤ 0 at hz'
  rw [hB1eq, hB2eq] at hz'
  have hpoint : e z = chartPt z := he_apply z
  rw [hpoint] at hz'
  dsimp [chartPt, Bpar, Bperp] at hz' ⊢
  linarith
private theorem cuspWeakComparisonProfileActionPos {d : ℕ}
    {hd : Module.finrank ℝ (Pos d) = (d - 1) + 1} {U : Pos d → ℝ}
    {qa qb : Pos d} {geo : CuspGeometrySeparation hd U qa qb}
    (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) atTop) {δ : ℝ} (hδ : 0 < δ) :
    0 < cuspProfileAction geo.unstable δ := by
  have hevent : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
      1 < geo.unstable t / t ^ 2 := hsharp.eventually (Ioi_mem_atTop 1)
  have hδmem : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) := by
    refine mem_nhdsWithin.2 ⟨Iio δ, isOpen_Iio, hδ, ?_⟩
    intro t ht
    exact ⟨ht.2, ht.1⟩
  obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (Filter.inter_mem hevent hδmem)
  have htpos : 0 < t := ht.2.1
  have htlt : t < δ := ht.2.2
  have hft : 0 < geo.unstable t := by
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    have hmul : t ^ 2 < geo.unstable t := (one_lt_div ht2).1 ht.1
    linarith
  have hfcont : Continuous geo.unstable :=
    continuousOn_univ.mp (geo.unstable_convex.continuousOn isOpen_univ)
  have hfsqrtcont : Continuous (fun s : ℝ => Real.sqrt (geo.unstable s)) :=
    Real.continuous_sqrt.comp hfcont
  let μ := volume.restrict (Icc (0 : ℝ) δ)
  have hfi : Integrable (fun s : ℝ => Real.sqrt (geo.unstable s)) μ := by
    change IntegrableOn (fun s : ℝ => Real.sqrt (geo.unstable s)) (Icc 0 δ) volume
    exact hfsqrtcont.continuousOn.integrableOn_compact isCompact_Icc
  have hposOn : ∀ s ∈ Ioo t δ, 0 < geo.unstable s := by
    intro s hs
    have hspos : 0 < s := lt_trans htpos hs.1
    have hts : t / s ≤ 1 := (div_le_one hspos).2 (le_of_lt hs.1)
    have hwa : 0 ≤ t / s := div_nonneg (le_of_lt htpos) (le_of_lt hspos)
    have hwb : 0 ≤ 1 - t / s := sub_nonneg.mpr hts
    have hconv := geo.unstable_convex.2 (Set.mem_univ s) (Set.mem_univ 0)
      hwa hwb (by ring)
    simp only [smul_eq_mul] at hconv
    have hinterp : t / s * s + (1 - t / s) * 0 = t := by
      field_simp [ne_of_gt hspos]
      ring
    rw [hinterp, geo.unstable_zero, mul_zero, add_zero] at hconv
    have hmult : 0 < t / s := div_pos htpos hspos
    by_contra hnot
    have hs0 : geo.unstable s = 0 := le_antisymm (le_of_not_gt hnot)
      (geo.unstable_nonneg s)
    rw [hs0, mul_zero] at hconv
    linarith
  have hsub : Ioo t δ ⊆ Function.support (fun s : ℝ => Real.sqrt (geo.unstable s)) := by
    intro s hs
    simp only [Function.mem_support, ne_eq]
    exact (Real.sqrt_pos.2 (hposOn s hs)).ne'
  have hmeasure : 0 < μ (Function.support (fun s : ℝ => Real.sqrt (geo.unstable s))) := by
    have hmeasureIoo : 0 < μ (Ioo t δ) := by
      rw [Measure.restrict_apply measurableSet_Ioo]
      have hIoo_sub : Ioo t δ ⊆ Icc 0 δ := by
        intro s hs
        exact ⟨le_of_lt (lt_trans htpos hs.1), le_of_lt hs.2⟩
      rw [inter_eq_left.mpr hIoo_sub, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    exact lt_of_lt_of_le hmeasureIoo (measure_mono hsub)
  have hintegral : 0 < ∫ s : ℝ, Real.sqrt (geo.unstable s) ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun _ => Real.sqrt_nonneg _) hfi).2 hmeasure
  change 0 < ∫ s in Icc (0 : ℝ) δ, Real.sqrt (geo.unstable s) ∂volume
  exact hintegral

set_option linter.style.longLine false in
/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches): the
fixed-barrier comparison estimate on every sufficiently small truncated tube. -/
theorem cuspTubeWeakComparison {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1) (U : Pos d → ℝ) (qa qb : Pos d) (geo : CuspGeometrySeparation hd U qa qb) (hstand : GKEK.Standing U qa qb) (hsharp : Filter.Tendsto (fun t : ℝ => geo.unstable t / t ^ 2) (nhdsWithin 0 (Ioi 0)) atTop) (force : CuspGeneralForceData geo.radius geo.transverseDomain geo.unstable geo.transverse (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)) (lam : ℝ) (hlam : lam < geo.height) (hlevel : GKEK.IsLevel U qa qb lam) (A B : Set (Phase d)) (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) : ∃ δ₀ c₀ C₀ ε₀ c₂ thetaStar, ∃ Ebar : ℝ → ℝ → ℝ, ∃ Cparallel Cperp, 0 < Cparallel ∧ 0 < Cperp ∧ 0 < δ₀ ∧ 0 < c₀ ∧ 0 < C₀ ∧ 0 < ε₀ ∧ 0 < c₂ ∧ 0 < thetaStar ∧ 2 * thetaStar ≤ c₂ ∧ (∀ ε ∈ Ioo 0 ε₀, Ebar ε 0 = ε * P ^ 2 / 2 ∧ (∀ t ∈ Icc 0 δ₀, HasDerivAt (Ebar ε) (γ * (ε / Real.sqrt (2 * (Ebar ε t + geo.unstable t)) - Real.sqrt (2 * (Ebar ε t + geo.unstable t)))) t) ∧ (∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀, c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧ 2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t)) ∧ Filter.Tendsto (fun δ => thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) (nhdsWithin 0 (Ioo 0 δ₀)) (nhds 0) ∧ (∀ δ ∈ Ioc 0 δ₀, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ ∀ ε ∈ Ioo 0 (min ε₀ εδ), Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ) ∧ (∀ K, 1 ≤ K → CuspOrderedLimitZero force.positive.controls.a₁ (fun ε δ => cuspLongitudinalBarrier geo.unstable force.positive.controls.F force.positive.controls.k Cparallel force.positive.controls.C_R force.positive.controls.b ε (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ (Ebar ε) 0 (Real.sqrt ε * P))) ∧ CuspOrderedLimitZero force.positive.controls.a₁ (fun ε δ => ∫ t in Ioc 0 δ, (ε + force.positive.controls.J t ^ 2) / (Real.sqrt (ε + geo.unstable t) * (ε + force.positive.controls.k t) ) ∂volume) ∧ ∀ K, 1 < K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧ ∀ δ ∈ Ioo 0 δK, ∃ εδ Kδ levelδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧ IsCompact Kδ ∧ Kδ.Nonempty ∧ Disjoint Kδ (A ∪ B) ∧ (∀ x ∈ Kδ, 0 < (WithLp.ofLp (geo.chart x.q)).1 ∧ (WithLp.ofLp (geo.chart x.q)).1 < geo.radius ∧ (WithLp.ofLp (geo.chart x.q)).2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) ∧ max lam (geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) < levelδ ∧ levelδ < geo.height ∧ GKEK.IsLevel U qa qb levelδ ∧ (∀ ε ∈ Ioo 0 (min ε₀ εδ), ∀ x ∈ Kδ, ham U x < levelδ) ∧ (let Wb := connectedComponentIn {x : Phase d | ham U x < levelδ} (Phase.mk qb 0); let Wa := connectedComponentIn {x : Phase d | ham U x < levelδ} (Phase.mk qa 0); Kδ ⊆ Wb ∧ ∃ Va Vta Vb Vtb : Set (Phase d), IsOpen Va ∧ IsOpen Vta ∧ IsOpen Vb ∧ IsOpen Vtb ∧ Bornology.IsBounded Va ∧ Bornology.IsBounded Vta ∧ Bornology.IsBounded Vb ∧ Bornology.IsBounded Vtb ∧ A ⊆ Vta ∧ B ⊆ Vtb ∧ Kδ ⊆ Vb ∧ closure Va ⊆ Vta ∧ closure Vb ⊆ Vtb ∧ closure Vta ⊆ Wa ∧ closure Vtb ⊆ Wb ∧ (∀ x ∈ Vta, ham U x < levelδ) ∧ (∀ x ∈ Vtb, ham U x < levelδ) ∧ ∃ lam₀ : ℝ, lam₀ = max (sSup (Set.image (fun x => ham U x) Vta)) (sSup (Set.image (fun x => ham U x) Vtb)) ∧ lam₀ < levelδ ∧ ∃ lift : Phase d → ℝ, ContDiff ℝ ∞ lift ∧ HasCompactSupport lift ∧ (∀ x, 0 ≤ lift x ∧ lift x ≤ 1) ∧ (∀ x ∈ Vta, lift x = 1) ∧ (∀ x ∈ Vtb, lift x = 0) ∧ (∀ x ∈ connectedComponentIn {x : Phase d | ham U x ≤ levelδ} (Phase.mk qa 0), lift x = 1) ∧ (∀ x ∈ connectedComponentIn {x : Phase d | ham U x ≤ levelδ} (Phase.mk qb 0), lift x = 0) ∧ ∃ Klift, IsCompact Klift ∧ Klift ⊆ {x | levelδ < ham U x} ∧ ∀ n : ℕ, 0 < n → tsupport (fun x => iteratedFDeriv ℝ n lift x) ⊆ Klift) ∧ (∀ ε ∈ Ioo 0 (min ε₀ εδ), thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧ let θ := thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ; let Q := (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy; let Y := cuspTransverseWell geo.transverse geo.saddleRadius; let tube := cuspTube Y Q geo.unstable force.positive.controls.k (Ebar ε) ε θ K δ; let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B; let exitCoords : Set (Chart (d - 1) × Chart (d - 1)) := {z | z ∈ closure tube ∧ (WithLp.ofLp z.1).1 = δ}; let exitFace : Set (Phase d) := (fun z : Chart (d - 1) × Chart (d - 1) => cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) '' exitCoords; exitFace ⊆ Kδ ∧ Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ ∧ (∀ T, 0 ≤ T → T < K → ∀ y v, y ∈ Y → Q y v ≤ T * ε → ∃ z ∈ closure tube, (WithLp.ofLp z.1).2 = y ∧ (WithLp.ofLp z.2).2 = v ∧ (WithLp.ofLp z.1).1 = 0 ∧ (WithLp.ofLp z.2).1 = Real.sqrt ε * P) ∧ let Bparallel := fun z : Chart (d - 1) × Chart (d - 1) => let q := WithLp.ofLp z.1; let p := WithLp.ofLp z.2; cuspLongitudinalBarrier geo.unstable force.positive.controls.F force.positive.controls.k Cparallel force.positive.controls.C_R force.positive.controls.b ε θ K δ (Ebar ε) q.1 p.1; let Bperp := fun z : Chart (d - 1) × Chart (d - 1) => let q := WithLp.ofLp z.1; let p := WithLp.ofLp z.2; cuspTransverseBarrier (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential geo.unstable force.positive.controls.k force.positive.controls.J ε K δ Cperp q.1 q.2 p.2; Continuous h ∧ (∀ x, 0 ≤ h x ∧ h x ≤ 1) ∧ (∀ x ∈ A, h x = 1) ∧ (∀ x ∈ B, h x = 0) ∧ IsCompact (closure tube) ∧ K * (ε + force.positive.controls.k δ) < 7 * geo.saddleRadius / 16 ∧ let transProj := (fun z : Chart (d - 1) × Chart (d - 1) => ((WithLp.ofLp z.1).2, (WithLp.ofLp z.2).2)) '' closure tube; let transContainer := {y | geo.transverse y ≤ geo.saddleRadius / 2} ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin (d - 1))) (Real.sqrt (7 * geo.saddleRadius / 8)); IsCompact transProj ∧ transProj ⊆ Y ×ˢ Set.univ ∧ IsCompact (closure Y) ∧ IsCompact transContainer ∧ transContainer ⊆ Y ×ˢ Set.univ ∧ transProj ⊆ transContainer ∧ closure Y ⊆ geo.transverseDomain ∧ closure ((fun z : Chart (d - 1) × Chart (d - 1) => (WithLp.ofLp z.1).2) '' closure tube) ⊆ closure Y ∧ (∀ z ∈ closure tube, cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 ∉ A ∪ B) ∧ (∀ x ∈ exitFace, let q := WithLp.ofLp (geo.chart x.q); let p := WithLp.ofLp (geo.chart.linearIsometryEquiv x.p); q.1 = δ ∧ q.2 ∈ closure Y ∧ q.2 ∈ geo.transverseDomain ∧ x.q ∉ closure geo.separatingDomain ∧ Real.sqrt (c₀ * geo.unstable δ / 2) ≤ p.1 ∧ |p.1 ^ 2 / 2 - geo.unstable δ - Ebar ε δ| ≤ θ * (ε + geo.unstable δ) ∧ Q q.2 p.2 ≤ K * (ε + force.positive.controls.k δ) ∧ ham U x = geo.height + (p.1 ^ 2 / 2 - geo.unstable δ) + Q q.2 p.2 + cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse δ q.2 ∧ ham U x ≤ geo.height - c₂ * γ * cuspProfileAction geo.unstable δ / 2) ∧ ∀ z ∈ tube, h (cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤ sSup (h '' Kδ) + Bparallel z + Bperp z) ∧ Filter.Tendsto (fun ε => sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ)) (nhdsWithin 0 (Ioo 0 (min ε₀ εδ))) (nhds 0)) := by
  classical
  have hdpos : 0 < d := by
    by_contra hnot
    have hd0 : d = 0 := Nat.eq_zero_of_not_pos hnot
    subst d
    exact hstand.ne (Subsingleton.elim _ _)
  have hd1 : 1 ≤ d := Nat.succ_le_iff.mpr hdpos
  obtain ⟨δ₀, c₀, C₀, ε₀, c₂, thetaStar, Ebar,
      hδ₀, hc₀, hC₀, _, hε₀, hc₂, htheta, htheta₂, hcurve, hspeed,
      hwidth, hexitLoss, hKcalibration⟩ :=
    cuspTubeGeometry hd U qa qb geo hstand lam hlam hlevel A B hA hB hAB force
      hsharp γ P hγ hP
  have hcalibration : 2 * thetaStar ≤ c₂ ∧
      (∀ δ ∈ Ioc 0 δ₀, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧
        ∀ ε ∈ Ioo 0 (min ε₀ εδ),
          Ebar ε δ ≤ -2 * c₂ * γ * cuspProfileAction geo.unstable δ) ∧
      ∀ K, 1 ≤ K → ∃ δK, 0 < δK ∧ δK ≤ min δ₀ force.positive.controls.a₁ ∧
        ∀ δ ∈ Ioo 0 δK, ∃ εδ, 0 < εδ ∧ εδ ≤ geo.unstable δ ∧
          ∀ ε ∈ Ioo 0 (min ε₀ εδ),
            thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ ≤ c₀ / 4 ∧
              ∀ z ∈ closure (cuspTube (cuspTransverseWell geo.transverse geo.saddleRadius)
                (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
                geo.unstable force.positive.controls.k (Ebar ε) ε
                (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ),
                (WithLp.ofLp z.1).1 = δ →
                  (WithLp.ofLp z.2).1 ^ 2 / 2 - geo.unstable δ ≤
                    -c₂ * γ * cuspProfileAction geo.unstable δ := by
    refine ⟨htheta₂, hexitLoss, ?_⟩
    intro K hK
    obtain ⟨δK, hδK, hδKle, hδ⟩ := hKcalibration K hK
    refine ⟨δK, hδK, hδKle, ?_⟩
    intro δ hδmem
    obtain ⟨εδ, hεδ, hεdata⟩ := hδ δ hδmem
    let εsmall : ℝ := min ε₀ εδ / 2
    have hminpos : 0 < min ε₀ εδ := lt_min hε₀ hεδ
    have hεsmallpos : 0 < εsmall := by dsimp [εsmall]; positivity
    have hεsmalllt : εsmall < min ε₀ εδ := by
      dsimp [εsmall]
      nlinarith [hminpos]
    have hεsmallle : εsmall ≤ min ε₀ εδ := le_of_lt hεsmalllt
    have hεsmallleεδ : εsmall ≤ εδ := le_trans hεsmallle (min_le_right ε₀ εδ)
    have hεsmallmem : εsmall ∈ Ioo 0 (min ε₀ εδ) :=
      ⟨hεsmallpos, hεsmalllt⟩
    obtain ⟨hεf, hbody⟩ := hεdata εsmall hεsmallmem
    obtain ⟨_, _, hthetaSmall, _, _, _, _, _, _, _, _, _, _, _, _, hExitBoundary⟩ := hbody
    refine ⟨εsmall, hεsmallpos, hεf, ?_⟩
    intro ε hε
    have hεsource : ε ∈ Ioo 0 (min ε₀ εδ) := by
      refine ⟨hε.1, ?_⟩
      exact lt_of_lt_of_le hε.2 (min_le_min le_rfl hεsmallleεδ)
    obtain ⟨_, hbody⟩ := hεdata ε hεsource
    obtain ⟨_, _, hthetaSmall, _, _, _, _, _, _, _, _, _, _, _, _, hExitBoundary⟩ := hbody
    exact ⟨hthetaSmall, hExitBoundary⟩
  obtain ⟨Cparallel, hCparallel, hLongitudinal⟩ :=
    cuspLongitudinalBarrierConstruction hd U qa qb geo hstand hsharp force lam γ P hlam
      hlevel A B hA hB hAB hγ hP δ₀ c₀ C₀ ε₀ c₂ thetaStar Ebar hδ₀ hc₀ hC₀ hε₀
      hc₂ htheta hcurve hspeed hwidth hcalibration
  obtain ⟨Cperp, hCperp, hTransverse⟩ :=
    cuspTransverseBarrierSuperSolution hd U qa qb geo hstand force γ c₀ C₀ hγ hc₀ hC₀
  have hsqrtSpeed : ∀ ε ∈ Ioo 0 ε₀, ∀ t ∈ Icc 0 δ₀,
      c₀ * (ε + geo.unstable t) ≤ 2 * (Ebar ε t + geo.unstable t) ∧
        2 * (Ebar ε t + geo.unstable t) ≤ C₀ * (ε + geo.unstable t) ∧
          0 < Real.sqrt (2 * (Ebar ε t + geo.unstable t)) := by
    intro ε hε t ht
    have hs := hspeed ε hε t ht
    refine ⟨hs.1, hs.2, Real.sqrt_pos.2 ?_⟩
    have hsum : 0 < ε + geo.unstable t :=
      add_pos_of_pos_of_nonneg hε.1 (geo.unstable_nonneg t)
    nlinarith [hc₀, hs.1]
  have hlongLimit := cuspLongitudinalEntranceLimit geo.transverseDomain geo.transverse
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)
      geo.unstable geo.unstable_convex geo.unstable_nonneg geo.unstable_zero hsharp
      force.positive P γ δ₀ c₀ C₀ ε₀ thetaStar Cparallel hP hγ hδ₀ hc₀ hC₀ hε₀
      htheta hCparallel Ebar hcurve hsqrtSpeed
  have ha1pos := force.positive.controls.a₁_pos
  have hdelta1 : 0 < force.positive.controls.a₁ / 2 ∧
      force.positive.controls.a₁ / 2 < force.positive.controls.a₁ := by
    constructor <;> linarith
  have htransLimit := cuspTransverseEntranceBound (a₀ := geo.radius)
      geo.transverseDomain geo.transverse
      (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).potential
      geo.unstable geo.unstable_convex geo.unstable_nonneg geo.unstable_zero hsharp
      (fun s y => cuspMixedRemainder geo.chart U geo.height geo.unstable geo.transverse s y)
      (force := force.positive) (δ₁ := force.positive.controls.a₁ / 2) hdelta1.1 hdelta1.2
  have hExitEstimate := cuspExitEstimate hd U qa qb geo hstand hsharp force lam hlam hlevel
      A B hA hB hAB γ P hγ hP δ₀ c₀ C₀ ε₀ c₂ thetaStar Ebar hδ₀ hc₀ hC₀ hε₀ hc₂
      htheta hcurve hspeed hwidth hcalibration
  have hFlatness := cuspExitFlatness hd U qa qb geo hstand hsharp force lam hlam hlevel
      A B hA hB hAB γ P hγ hP δ₀ c₀ C₀ ε₀ c₂ thetaStar Ebar hδ₀ hc₀ hC₀ hε₀ hc₂
      htheta hcurve hspeed hwidth hcalibration hExitEstimate
  refine ⟨δ₀, c₀, C₀, ε₀, c₂, thetaStar, Ebar, Cparallel, Cperp, ?_⟩
  refine ⟨hCparallel, ?_⟩
  refine ⟨hCperp, ?_⟩
  refine ⟨hδ₀, ?_⟩
  refine ⟨hc₀, ?_⟩
  refine ⟨hC₀, ?_⟩
  refine ⟨hε₀, ?_⟩
  refine ⟨hc₂, ?_⟩
  refine ⟨htheta, ?_⟩
  refine ⟨htheta₂, ?_⟩
  intro ε hε
  have hcurveε := hcurve ε hε
  refine ⟨hcurveε.1, ?_⟩
  refine ⟨hcurveε.2, ?_⟩
  refine ⟨hspeed, ?_⟩
  refine ⟨hwidth, ?_⟩
  refine ⟨hexitLoss, ?_⟩
  refine ⟨hlongLimit.2, ?_⟩
  refine ⟨htransLimit.1, ?_⟩
  intro K hK
  have hKone : 1 ≤ K := by linarith
  obtain ⟨δKflat, hδKflat, hδKflatle, hFlatAt⟩ := hFlatness K hKone
  obtain ⟨δKlong, hδKlong, hδKlongle, hLongAt⟩ := hLongitudinal K hKone
  obtain ⟨δKgeom, hδKgeom, hδKgeomle, hGeomAt⟩ := hKcalibration K hKone
  let δK := min δKflat (min δKlong δKgeom)
  have hδKpos : 0 < δK := by dsimp [δK]; positivity
  have hδKle : δK ≤ min δ₀ force.positive.controls.a₁ := by
    dsimp [δK]
    exact le_trans (min_le_left _ _) hδKflatle
  refine ⟨δK, hδKpos, hδKle, ?_⟩
  intro δ hδ
  have hδflat : δ ∈ Ioo 0 δKflat := ⟨hδ.1, lt_of_lt_of_le hδ.2 (by
    dsimp [δK]
    exact min_le_left _ _)⟩
  have hδlong : δ ∈ Ioo 0 δKlong := ⟨hδ.1, lt_of_lt_of_le hδ.2 (by
    dsimp [δK]
    exact le_trans (min_le_right _ _) (min_le_left _ _))⟩
  have hδgeom : δ ∈ Ioo 0 δKgeom := ⟨hδ.1, lt_of_lt_of_le hδ.2 (by
    dsimp [δK]
    exact le_trans (min_le_right _ _) (min_le_right _ _))⟩
  obtain ⟨εflat, Kδ, levelδ, hεflatpos, hεflatle, hKcompact, hKnonempty,
      hKdisjoint, hKgeom, hlevelGap, hlevelTop, hIsLevel, hKbelow,
      hFlatTail⟩ := hFlatAt δ hδflat
  have hWpackage := hFlatTail.1
  have hRest := hFlatTail.2
  rcases hWpackage with ⟨hKintoWb, Va, Vta, Vb, Vtb, hVaOpen, hVtaOpen,
    hVbOpen, hVtbOpen, hVaBound, hVtaBound, hVbBound, hVtbBound, hAVta,
    hBVtb, hKVb, hclVaVta, hclVbVtb, hclVtaWa, hclVtbWb, hVtaBelow,
    hVtbBelow, lam₀, hlam₀eq, hlam₀, lift, hliftSmooth, hliftCompact,
    hliftRange, hVtaLift, hVtbLift, hliftQa, hliftQb, Klift, hKliftCompact,
    hKliftHigh, hKliftDeriv, hNestedTail⟩
  obtain ⟨εlong, hεlongpos, hεlongle, hLongData⟩ := hLongAt δ hδlong
  obtain ⟨εgeom, hεgeompos, hGeomData⟩ := hGeomAt δ hδgeom
  have hδltδ₀ : δ < δ₀ :=
    lt_of_lt_of_le hδ.2 (le_trans hδKle (min_le_left _ _))
  have hδlta : δ < force.positive.controls.a₁ :=
    lt_of_lt_of_le hδ.2 (le_trans hδKle (min_le_right _ _))
  obtain ⟨εloss, hεlosspos, hεlossle, hEbarLoss⟩ :=
    hcalibration.2.1 δ ⟨hδ.1, hδltδ₀.le⟩
  let εδ := min (min εflat εlong) (min εgeom εloss)
  have hεδpos : 0 < εδ := by dsimp [εδ]; positivity
  have hεδle : εδ ≤ geo.unstable δ := by
    dsimp [εδ]
    exact le_trans (min_le_left _ _) (le_trans (min_le_left _ _) hεflatle)
  have hεδflat : εδ ≤ εflat := by
    dsimp [εδ]
    exact le_trans (min_le_left _ _) (min_le_left _ _)
  have hεδlong : εδ ≤ εlong := by
    dsimp [εδ]
    exact le_trans (min_le_left _ _) (min_le_right _ _)
  have hεδgeom : εδ ≤ εgeom := by
    dsimp [εδ]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hεδloss : εδ ≤ εloss := by
    dsimp [εδ]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hεflatMem (ε : ℝ) (hε : ε ∈ Ioo 0 (min ε₀ εδ)) :
      ε ∈ Ioo 0 (min ε₀ εflat) := by
    exact ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_min le_rfl hεδflat)⟩
  have hεlongMem (ε : ℝ) (hε : ε ∈ Ioo 0 (min ε₀ εδ)) :
      ε ∈ Ioo 0 (min ε₀ εlong) := by
    exact ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_min le_rfl hεδlong)⟩
  have hεgeomMem (ε : ℝ) (hε : ε ∈ Ioo 0 (min ε₀ εδ)) :
      ε ∈ Ioo 0 (min ε₀ εgeom) := by
    exact ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_min le_rfl hεδgeom)⟩
  have hεlossMem (ε : ℝ) (hε : ε ∈ Ioo 0 (min ε₀ εδ)) :
      ε ∈ Ioo 0 (min ε₀ εloss) := by
    exact ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_min le_rfl hεδloss)⟩
  refine ⟨εδ, Kδ, levelδ, hεδpos, hεδle, hKcompact, hKnonempty,
    hKdisjoint, hKgeom, hlevelGap, hlevelTop, hIsLevel, ?_, ?_, ?_⟩
  · intro ε hε x hx
    exact hKbelow x hx
  · dsimp
    refine ⟨hKintoWb, Va, Vta, Vb, Vtb, hVaOpen, hVtaOpen, hVbOpen,
      hVtbOpen, hVaBound, hVtaBound, hVbBound, hVtbBound, hAVta, hBVtb,
      hKVb, hclVaVta, hclVbVtb, hclVtaWa, hclVtbWb, hVtaBelow, hVtbBelow,
      lam₀, hlam₀eq, hlam₀, lift, hliftSmooth, hliftCompact, hliftRange,
      hVtaLift, hVtbLift, hliftQa, hliftQb, Klift, hKliftCompact,
      hKliftHigh, hKliftDeriv⟩
  · refine ⟨?_, ?_⟩
    · intro ε hε
      have hεflat := hεflatMem ε hε
      have hεlong := hεlongMem ε hε
      have hεgeom := hεgeomMem ε hε
      have hεloss := hεlossMem ε hε
      have hε₀mem : ε ∈ Ioo 0 ε₀ :=
        ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      have hselector := hRest ε hε₀mem
      rcases hselector with ⟨hhcont, hhrange, hhA, hhB⟩
      have hcurveε := hcurve ε hε₀mem
      have hspeedε := hspeed ε hε₀mem
      have hFlatEps := hNestedTail.1 ε hεflat
      rcases hFlatEps with ⟨hθflat, hFaceCompact, hFaceNonempty,
        hFaceSubset, hFacePoint⟩
      have hLossε := hEbarLoss ε hεloss
      have hLongEps := hLongData ε hεlong
      rcases hLongEps with ⟨hθlong, hLongBody⟩
      rcases hLongBody with ⟨hLongCompact, hLongWidth, hLongGeom⟩
      rcases hLongGeom with ⟨hLongProjCompact, hLongProjY, hLongYproj,
        hLongYdomain, hLongPosBounds, hLongAvoid, hBparallelNN,
        hBparallelFace, hEntrance, hBparallelAE⟩
      have hGeomEps := hGeomData ε hεgeom
      have hGeomBody := hGeomEps.2
      rcases hGeomBody with ⟨hGeomCompact, hGeomWidth, hθgeom, hGeomRest⟩
      rcases hGeomRest with ⟨hGeomProjCompact, hGeomProjY, hYcompact,
        hContainerCompact, hContainerY, hProjContainer, hYdomain,
        hYproj, hAvoid, hCoordinateBounds, hfront, hEntranceGeom,
        hExitProfile⟩
      have hActionPos := cuspWeakComparisonProfileActionPos hsharp hδ.1
      have hUnstablePos : 0 < geo.unstable δ := by
        -- The sharp profile has a positive interior value, while convexity and the zero
        -- value at the saddle propagate positivity to every later point.
        have hsmall : ∀ᶠ t : ℝ in nhdsWithin 0 (Ioi 0),
            1 < geo.unstable t / t ^ 2 := hsharp.eventually (Ioi_mem_atTop 1)
        have hδnear : Ioo (0 : ℝ) δ ∈ nhdsWithin 0 (Ioi 0) := by
          refine mem_nhdsWithin.2 ⟨Iio δ, isOpen_Iio, hδ.1, ?_⟩
          intro t ht
          exact ⟨ht.2, ht.1⟩
        obtain ⟨t, ht⟩ := Filter.nonempty_of_mem (Filter.inter_mem hsmall hδnear)
        have htpos : 0 < t := ht.2.1
        have hft : 0 < geo.unstable t := by
          have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
          have := (one_lt_div ht2).1 ht.1
          linarith
        have hsecant := geo.unstable_convex.secant_mono
          (a := 0) (x := t) (y := δ) (Set.mem_univ 0) (Set.mem_univ t)
          (Set.mem_univ δ) (by positivity) (ne_of_gt hδ.1) (le_of_lt ht.2.2)
        have hratio : geo.unstable t / t ≤ geo.unstable δ / δ := by
          simpa [geo.unstable_zero] using hsecant
        have hratioPos : 0 < geo.unstable t / t := div_pos hft htpos
        have hδratio : 0 < geo.unstable δ / δ := hratioPos.trans_le hratio
        exact (div_pos_iff_of_pos_right hδ.1).mp hδratio
      have hθpos : 0 <
          thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ := by
        exact div_pos (mul_pos (mul_pos htheta hγ) hActionPos) hUnstablePos
      have hδδ₀' := hδltδ₀
      have hδa' := hδlta
      have htransverse := hTransverse ε K δ
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
        hε.1 hKone hδ.1 hδa' hθpos hθlong (Ebar ε)
        (fun t ht => hspeedε t ⟨ht.1, le_trans ht.2 hδltδ₀.le⟩)
      rcases htransverse with ⟨hBperpNN, hBperpFace, hBperpAE⟩
      have hselectorWeak := cuspTubeWeakComparisonSelectorData
        hd1 U qa qb hstand lam γ ε hγ hε.1 A B hA hB hAB
      rcases hselectorWeak with ⟨G, hhG, hhEq⟩
      have hM0 : 0 ≤ sSup
          ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ) := by
        have hbdd : BddAbove
            ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ) := by
          refine ⟨1, ?_⟩
          rintro y ⟨x, hx, rfl⟩
          exact (hhrange x).2
        obtain ⟨x, hx⟩ := hKnonempty
        exact le_trans (hhrange x).1
          (le_csSup hbdd (mem_image_of_mem _ hx))
      have hM : ∀ z ∈ closure (cuspTube
          (cuspTransverseWell geo.transverse geo.saddleRadius)
          (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
          geo.unstable force.positive.controls.k (Ebar ε) ε
          (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ),
          (WithLp.ofLp z.1).1 = δ →
            GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
                (cuspChartPhase geo.chart (WithLp.ofLp z.1).1 (WithLp.ofLp z.1).2
                  (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2) ≤
              sSup ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ) := by
        intro z hz hq
        have hxexit : cuspChartPhase geo.chart (WithLp.ofLp z.1).1
            (WithLp.ofLp z.1).2 (WithLp.ofLp z.2).1 (WithLp.ofLp z.2).2 ∈
              (fun w : Chart (d - 1) × Chart (d - 1) =>
                cuspChartPhase geo.chart (WithLp.ofLp w.1).1 (WithLp.ofLp w.1).2
                  (WithLp.ofLp w.2).1 (WithLp.ofLp w.2).2) ''
                {w | w ∈ closure (cuspTube
                  (cuspTransverseWell geo.transverse geo.saddleRadius)
                  (cuspPlaneData geo.chart U geo.height geo.unstable geo.transverse).energy
                  geo.unstable force.positive.controls.k (Ebar ε) ε
                  (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ) K δ) ∧
                  (WithLp.ofLp w.1).1 = δ} := by
          exact ⟨z, ⟨hz, hq⟩, rfl⟩
        have hxK := hFaceSubset hxexit
        have hImageBound : BddAbove
            ((GKEK.Internal.Wells.selectedForwardPotential U γ ε A B) '' Kδ) := by
          refine ⟨1, ?_⟩
          rintro y ⟨x, hx, rfl⟩
          exact (hhrange x).2
        exact le_csSup hImageBound
          (mem_image_of_mem _ hxK)
      have hcomparison := cuspWeakComparisonTubeInterior U hstand.lip geo force A B
        γ ε K δ δ₀
        (thetaStar * γ * cuspProfileAction geo.unstable δ / geo.unstable δ)
        Cparallel Cperp c₀ C₀ hγ hε.1 hKone hδ.1 hδδ₀' hδa' hθpos hCparallel
        hc₀ hC₀
        (Ebar ε) hcurveε.2 hspeedε
        hLongCompact hLongPosBounds hAvoid hfront hBparallelNN hBparallelFace
        hBparallelAE hCperp hBperpNN hBperpFace hBperpAE
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)
        hhcont hhrange ⟨G, hhG⟩ hhEq Kδ hM0 hM
      refine ⟨hθlong, hFaceSubset, hLossε, hEntrance, ?_⟩
      refine ⟨hhcont, hhrange, hhA, hhB, hGeomCompact, hGeomWidth, ?_⟩
      refine ⟨hGeomProjCompact, hGeomProjY, hYcompact, hContainerCompact,
        hContainerY, hProjContainer, hYdomain, hYproj, hAvoid, hFacePoint,
        ?_⟩
      exact hcomparison
    · have hfilter : nhdsWithin (0 : ℝ) (Ioo 0 (min ε₀ εδ)) ≤
          nhdsWithin 0 (Ioo 0 (min ε₀ εflat)) := by
        apply nhdsWithin_mono
        intro ε hε
        exact hεflatMem ε hε
      exact hNestedTail.2.mono_left hfilter


end GKEK.Internal.Cusp

end
