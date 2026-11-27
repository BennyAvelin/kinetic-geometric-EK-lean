/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Frozen.Defs.gradQ
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-! Support for the weak comparison step in the proof of Proposition (sh:prop:branches), used in the
weak comparison. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace GKEK.Internal.Cusp

private noncomputable def cuspWeakBarrierQDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk (EuclideanSpace.single i 1) 0

private theorem cuspWeakBarrierQLineDerivative {d : ℕ} {V : Set (Phase d)}
    (hV : IsOpen V) {u : Phase d → ℝ} (hu : LocallyLipschitzOn V u) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ u
      (fun x => GKEK.gradQ (fun z => u z.2) (0, x) i)
      (cuspWeakBarrierQDirection i) := by
  have hfull : TauCeti.HasWeakFDerivOn volume ⟨V, hV⟩ u (fderiv ℝ u) :=
    hu.hasWeakFDerivOn_fderiv
  have hline := hfull.hasWeakLineDerivOn (cuspWeakBarrierQDirection i)
  apply hline.congr_ae_deriv
  apply (MeasureTheory.ae_restrict_iff' hV.measurableSet).2
  filter_upwards [hu.ae_differentiableAt_of_mem (μ := volume) hV] with x hx hxV
  let e : Pos d := EuclideanSpace.single i 1
  let qslice : Pos d → ℝ := fun q => u (Phase.mk q x.p)
  have hphase : DifferentiableAt ℝ u x := hx hxV
  have hqmapCont : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hqmap : DifferentiableAt ℝ (fun q : Pos d => Phase.mk q x.p) x.q :=
    (hqmapCont.differentiable (by norm_num)).differentiableAt
  have hq : DifferentiableAt ℝ qslice x.q := hphase.comp x.q hqmap
  have hcoord (t : ℝ) : Phase.mk (x.q + t • e) x.p =
      x + t • cuspWeakBarrierQDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierQDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ u x (cuspWeakBarrierQDirection i) =
      fderiv ℝ qslice x.q e := by
    have h₁ : HasDerivAt (fun t : ℝ => u (x + t • cuspWeakBarrierQDirection i))
        (fderiv ℝ u x (cuspWeakBarrierQDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
        (fderiv ℝ qslice x.q e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
      have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
          (x.q + (0 : ℝ) • e) := by simpa using hq.hasFDerivAt
      exact hq0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => u (x + t • cuspWeakBarrierQDirection i)) =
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
  exact hlineEq.trans hgradcoord.symm

private theorem cuspWeakBarrierTestQLineDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    lineDeriv ℝ φ x (cuspWeakBarrierQDirection i) =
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
      x + t • cuspWeakBarrierQDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierQDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ φ x (cuspWeakBarrierQDirection i) =
      fderiv ℝ qslice x.q e := by
    have h₁ : HasDerivAt (fun t : ℝ => φ (x + t • cuspWeakBarrierQDirection i))
        (fderiv ℝ φ x (cuspWeakBarrierQDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => qslice (x.q + t • e))
        (fderiv ℝ qslice x.q e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.q + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.q
      have hq0 : HasFDerivAt qslice (fderiv ℝ qslice x.q)
          (x.q + (0 : ℝ) • e) := by simpa using hq.hasFDerivAt
      exact hq0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => φ (x + t • cuspWeakBarrierQDirection i)) =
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
  rw [hphase.lineDeriv_eq_fderiv, hlineEq, hgradcoord]

private theorem cuspWeakBarrierMomentumTestQDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i j : Fin d) (x : Phase d) :
    lineDeriv ℝ (fun y => y.p i * φ y) x (cuspWeakBarrierQDirection j) =
      x.p i * GKEK.gradQ (fun z => φ z.2) (0, x) j := by
  let v := cuspWeakBarrierQDirection j
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hφline : HasLineDerivAt ℝ φ (fderiv ℝ φ x v) x v :=
    hφd.hasFDerivAt.hasLineDerivAt v
  have hcoord : ∀ t : ℝ, (x + t • v).p i = x.p i := by
    intro t
    simp [v, cuspWeakBarrierQDirection, Phase.p, Phase.mk,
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
  have hgrad : fderiv ℝ φ x v = GKEK.gradQ (fun z => φ z.2) (0, x) j := by
    rw [← hφd.lineDeriv_eq_fderiv]
    exact cuspWeakBarrierTestQLineDerivative φ hφ j x
  rw [hgrad] at hprodLine
  exact hprodLine.lineDeriv

private theorem cuspWeakBarrierMomentumCoordinateContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun x : Phase d => x.p i) := by
  change ContDiff ℝ ∞ (fun x : Phase d =>
    EuclideanSpace.proj (𝕜 := ℝ) i x.p)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    WithLp.contDiff_ofLp.snd)

private theorem cuspWeakBarrierMomentumCoordinateContinuous {d : ℕ} (i : Fin d) :
    Continuous (fun x : Phase d => x.p i) := by
  change Continuous (fun x : Phase d => EuclideanSpace.proj (𝕜 := ℝ) i x.p)
  exact (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
    (WithLp.continuous_snd 2 (Pos d) (Pos d))

private theorem cuspWeakBarrierMomentumTestIsPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (fun x => x.p i * φ x) := by
  exact ⟨(cuspWeakBarrierMomentumCoordinateContDiff i).mul hφ.1, hφ.2.mul_left⟩

private theorem cuspWeakBarrierTestGradQContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierQDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakBarrierTestQLineDerivative φ hφ.1 i x).symm
  rw [heq]
  exact (hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private theorem cuspWeakBarrierTestGradQTsupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradQ (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradQ (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierQDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakBarrierTestQLineDerivative φ hφ.1 i x).symm
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakBarrierQDirection i)

private theorem cuspWeakBarrierWeakLineSetIntegral {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {u u' : Phase d → ℝ} (v : Phase d)
    (hline : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ u u' v)
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (hφV : tsupport φ ⊆ V) :
    ∫ x in V, lineDeriv ℝ φ x v * u x ∂volume =
      -∫ x in V, φ x * u' x ∂volume := by
  let ψ : TestFunction ⟨V, hV⟩ ℝ (⊤ : ℕ∞) := ⟨φ, hφ.1, hφ.2, hφV⟩
  have hleft : ∫ x in V, lineDeriv ℝ φ x v * u x ∂volume =
      ∫ x, lineDeriv ℝ φ x v * u x ∂volume := by
    exact TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (μ := volume) (w := u) ψ v
  have hright : ∫ x in V, φ x * u' x ∂volume =
      ∫ x, φ x * u' x ∂volume := by
    exact TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := u') ψ
  calc
    ∫ x in V, lineDeriv ℝ φ x v * u x ∂volume =
        ∫ x, lineDeriv ℝ φ x v * u x ∂volume := hleft
    _ = -∫ x, φ x * u' x ∂volume := by
          simpa only [ψ, TestFunction.coe_mk, smul_eq_mul] using
            hline.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    _ = -∫ x in V, φ x * u' x ∂volume := by rw [← hright]

private theorem cuspWeakBarrierTransportLeftIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B) {φ : Phase d → ℝ} (hφ : GKEK.IsPhaseTest φ)
    (hφV : tsupport φ ⊆ V) (i : Fin d) :
    IntegrableOn (fun x => B x * (x.p i * GKEK.gradQ (fun z => φ z.2) (0, x) i))
      V volume := by
  let K : Set (Phase d) := tsupport φ
  have hK : IsCompact K := hφ.2.isCompact
  have hlocB : LocallyIntegrableOn B V volume :=
    hB.continuousOn.locallyIntegrableOn hV.measurableSet
  have hfactor : Continuous (fun x => x.p i * GKEK.gradQ (fun z => φ z.2) (0, x) i) :=
    (cuspWeakBarrierMomentumCoordinateContinuous i).mul
      (cuspWeakBarrierTestGradQContDiff φ hφ i).continuous
  have hloc : LocallyIntegrableOn
      (fun x => B x * (x.p i * GKEK.gradQ (fun z => φ z.2) (0, x) i)) V volume :=
    hlocB.mul_continuousOn hfactor.continuousOn hV.isLocallyClosed
  have hintK : IntegrableOn
      (fun x => B x * (x.p i * GKEK.gradQ (fun z => φ z.2) (0, x) i)) K volume :=
    hloc.integrableOn_compact_subset hφV hK
  have hsupp : Function.support
      (fun x => B x * (x.p i * GKEK.gradQ (fun z => φ z.2) (0, x) i)) ⊆ K := by
    intro x hx
    by_contra hxK
    have hxgrad : x ∉ Function.support
        (fun y => GKEK.gradQ (fun z => φ z.2) (0, y) i) := by
      intro hy
      exact hxK ((cuspWeakBarrierTestGradQTsupport φ hφ i)
        (subset_tsupport _ hy))
    have hgrad : GKEK.gradQ (fun z => φ z.2) (0, x) i = 0 := by
      by_contra hne
      exact hxgrad (by simpa [Function.mem_support] using hne)
    exact (Function.mem_support.mp hx) (by simp [hgrad])
  exact (hintK.mono_set (Set.inter_subset_right.trans hsupp)).of_inter_support
    hV.measurableSet

private theorem cuspWeakBarrierTransportRightIntegrable {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    {φ : Phase d → ℝ} (hφ : GKEK.IsPhaseTest φ)
    (hφV : tsupport φ ⊆ V) (i : Fin d)
    (hline : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ B
      (fun x => GKEK.gradQ (fun z => B z.2) (0, x) i)
      (cuspWeakBarrierQDirection i)) :
    IntegrableOn
      (fun x => x.p i * GKEK.gradQ (fun z => B z.2) (0, x) i * φ x) V volume := by
  let K : Set (Phase d) := tsupport φ
  have hK : IsCompact K := hφ.2.isCompact
  have hgradLoc : LocallyIntegrableOn
      (fun x => GKEK.gradQ (fun z => B z.2) (0, x) i) V volume :=
    hline.locallyIntegrableOn_deriv
  have hfactor : Continuous (fun x : Phase d => x.p i * φ x) :=
    (cuspWeakBarrierMomentumCoordinateContinuous i).mul hφ.1.continuous
  have hloc0 : LocallyIntegrableOn
      (fun x => GKEK.gradQ (fun z => B z.2) (0, x) i * (x.p i * φ x)) V volume :=
    hgradLoc.mul_continuousOn hfactor.continuousOn hV.isLocallyClosed
  have hloc : LocallyIntegrableOn
      (fun x => x.p i * GKEK.gradQ (fun z => B z.2) (0, x) i * φ x) V volume :=
    hloc0.congr (Filter.Eventually.of_forall fun x => by ring)
  have hlocK : IntegrableOn
      (fun x => x.p i * GKEK.gradQ (fun z => B z.2) (0, x) i * φ x) K volume :=
    hloc.integrableOn_compact_subset hφV hK
  have hsupp : Function.support
      (fun x => x.p i * GKEK.gradQ (fun z => B z.2) (0, x) i * φ x) ⊆ K := by
    intro x hx
    by_contra hxK
    have hφzero : φ x = 0 := by
      by_contra hne
      exact hxK ((subset_tsupport φ) (by simpa [Function.mem_support] using hne))
    exact (Function.mem_support.mp hx) (by simp [hφzero])
  exact (hlocK.mono_set (Set.inter_subset_right.trans hsupp)).of_inter_support
    hV.measurableSet

private theorem cuspWeakBarrierInnerCoordinateSum {d : ℕ} (v w : Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches) (the weak
comparison argument): integration by parts moves the transport derivative from a smooth compact test
to a locally Lipschitz barrier. -/
theorem cuspWeakBarrierTransportPairing {d : ℕ} {V : Set (Phase d)} (hV : IsOpen V)
    {B : Phase d → ℝ} (hB : LocallyLipschitzOn V B) {φ : Phase d → ℝ}
    (hφ : GKEK.IsPhaseTest φ) (hφV : tsupport φ ⊆ V) :
    (∫ x in V, B x * inner ℝ x.p (GKEK.gradQ (fun w => φ w.2) (0, x)) ∂volume) =
      -(∫ x in V, inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)) * φ x ∂volume) := by
  let leftTerm : Fin d → Phase d → ℝ := fun i x =>
    B x * (x.p i * GKEK.gradQ (fun w => φ w.2) (0, x) i)
  let rightTerm : Fin d → Phase d → ℝ := fun i x =>
    x.p i * GKEK.gradQ (fun w => B w.2) (0, x) i * φ x
  have hline : ∀ i : Fin d, TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ B
      (fun x => GKEK.gradQ (fun w => B w.2) (0, x) i) (cuspWeakBarrierQDirection i) :=
    fun i => cuspWeakBarrierQLineDerivative hV hB i
  have hleftInt : ∀ i, IntegrableOn (leftTerm i) V volume := by
    intro i
    simpa only [leftTerm] using cuspWeakBarrierTransportLeftIntegrable hV hB hφ hφV i
  have hrightInt : ∀ i, IntegrableOn (rightTerm i) V volume := by
    intro i
    simpa only [rightTerm] using cuspWeakBarrierTransportRightIntegrable
      hV hφ hφV i (hline i)
  have hcoord : ∀ i : Fin d, (∫ x in V, leftTerm i x ∂volume) =
      -(∫ x in V, rightTerm i x ∂volume) := by
    intro i
    have htest := cuspWeakBarrierMomentumTestIsPhaseTest φ hφ i
    have htestV : tsupport (fun x => x.p i * φ x) ⊆ V := by
      exact (tsupport_mul_subset_right).trans hφV
    have hibp := cuspWeakBarrierWeakLineSetIntegral hV (cuspWeakBarrierQDirection i) (hline i)
      (fun x => x.p i * φ x) htest htestV
    calc
      ∫ x in V, leftTerm i x ∂volume =
          ∫ x in V, lineDeriv ℝ (fun x => x.p i * φ x) x
            (cuspWeakBarrierQDirection i) * B x ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [leftTerm]
        rw [cuspWeakBarrierMomentumTestQDerivative φ hφ.1 i i x]
        ring
      _ = -(∫ x in V, (x.p i * φ x) *
          GKEK.gradQ (fun w => B w.2) (0, x) i ∂volume) := hibp
      _ = -(∫ x in V, rightTerm i x ∂volume) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp [rightTerm]
        ring
  have hleftSum (x : Phase d) :
      B x * inner ℝ x.p (GKEK.gradQ (fun w => φ w.2) (0, x)) =
        ∑ i : Fin d, leftTerm i x := by
    rw [cuspWeakBarrierInnerCoordinateSum]
    simp only [leftTerm, Finset.mul_sum]
  have hrightSum (x : Phase d) :
      inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)) * φ x =
        ∑ i : Fin d, rightTerm i x := by
    rw [cuspWeakBarrierInnerCoordinateSum]
    simp only [rightTerm, Finset.sum_mul]
  calc
    ∫ x in V, B x * inner ℝ x.p (GKEK.gradQ (fun w => φ w.2) (0, x)) ∂volume =
        ∑ i : Fin d, ∫ x in V, leftTerm i x ∂volume := by
      rw [integral_congr_ae (ae_of_all _ hleftSum), integral_finsetSum]
      intro i hi
      exact hleftInt i
    _ = ∑ i : Fin d, -(∫ x in V, rightTerm i x ∂volume) := by
      exact Finset.sum_congr rfl fun i _ => hcoord i
    _ = -(∑ i : Fin d, ∫ x in V, rightTerm i x ∂volume) := by
      rw [Finset.sum_neg_distrib]
    _ = -(∫ x in V, inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)) * φ x ∂volume) := by
      congr 1
      symm
      calc
        ∫ x in V, inner ℝ x.p (GKEK.gradQ (fun w => B w.2) (0, x)) * φ x ∂volume =
            ∫ x in V, ∑ i : Fin d, rightTerm i x ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with x
          exact hrightSum x
        _ = ∑ i : Fin d, ∫ x in V, rightTerm i x ∂volume := by
          rw [integral_finsetSum]
          intro i hi
          exact hrightInt i

end GKEK.Internal.Cusp
