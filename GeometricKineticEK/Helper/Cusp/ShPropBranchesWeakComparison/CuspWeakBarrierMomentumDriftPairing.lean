/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Frozen.Defs.gradP
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Momentum drift pairing for the cusp weak comparison

The weak comparison step in the proof of Proposition (sh:prop:branches). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace GKEK.Internal.Cusp

private noncomputable def cuspWeakBarrierPDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

private theorem cuspWeakBarrierGradientCoord {d : ℕ} (f : Pos d → ℝ) (p : Pos d)
    (i : Fin d) : gradient f p i = fderiv ℝ f p (EuclideanSpace.single i 1) := by
  calc
    gradient f p i = inner ℝ (gradient f p) (EuclideanSpace.single i 1) := by
      rw [EuclideanSpace.inner_single_right]
      simp
    _ = fderiv ℝ f p (EuclideanSpace.single i 1) := inner_gradient_left

private theorem cuspWeakBarrierTestPLineDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    lineDeriv ℝ φ x (cuspWeakBarrierPDirection i) =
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
      x + t • cuspWeakBarrierPDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierPDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ φ x (cuspWeakBarrierPDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt (fun t : ℝ => φ (x + t • cuspWeakBarrierPDirection i))
        (fderiv ℝ φ x (cuspWeakBarrierPDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => φ (x + t • cuspWeakBarrierPDirection i)) =
        fun t => pslice (x.p + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradP (fun z => φ z.2) (0, x) i =
      fderiv ℝ pslice x.p e := by
    change gradient pslice x.p i = _
    exact cuspWeakBarrierGradientCoord pslice x.p i
  rw [(hphase.lineDeriv_eq_fderiv), hlineEq, hgradcoord]

private theorem cuspWeakBarrierTestGradPAsFDeriv {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierPDirection i) := by
  funext x
  rw [← (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]
  exact (cuspWeakBarrierTestPLineDerivative φ hφ i x).symm

private theorem cuspWeakBarrierTestGradPSupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  rw [cuspWeakBarrierTestGradPAsFDeriv φ hφ i]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakBarrierPDirection i)

private theorem cuspWeakBarrierMomentumCoordinateContDiff {d : ℕ} (i : Fin d) :
    ContDiff ℝ ∞ (fun x : Phase d => x.p i) := by
  change ContDiff ℝ ∞ (fun x : Phase d => EuclideanSpace.proj (𝕜 := ℝ) i x.p)
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp
    WithLp.contDiff_ofLp.snd)

private theorem cuspWeakBarrierMomentumTestPDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    lineDeriv ℝ (fun y => y.p i * φ y) x (cuspWeakBarrierPDirection i) =
      φ x + x.p i * GKEK.gradP (fun z => φ z.2) (0, x) i := by
  let v := cuspWeakBarrierPDirection i
  have hφd : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hφline : HasLineDerivAt ℝ φ (fderiv ℝ φ x v) x v :=
    hφd.hasFDerivAt.hasLineDerivAt v
  have hcoord : ∀ t : ℝ, (x + t • v).p i = x.p i + t := by
    intro t
    simp [v, cuspWeakBarrierPDirection, Phase.p, Phase.mk,
      WithLp.ofLp_add, WithLp.ofLp_smul]
  have hcoordLine : HasDerivAt (fun t : ℝ => (x + t • v).p i) 1 0 := by
    have hbase : HasDerivAt (fun t : ℝ => x.p i + t) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add (x.p i)
    exact hbase.congr_of_eventuallyEq (Filter.Eventually.of_forall hcoord)
  have hprod := hcoordLine.mul hφline
  have hprodLine : HasLineDerivAt ℝ (fun y => y.p i * φ y)
      (φ x + x.p i * fderiv ℝ φ x v) x v := by
    change HasDerivAt
      ((fun t : ℝ => (x + t • v).p i) * (fun t => φ (x + t • v))) _ 0
    simpa [hcoord 0] using hprod
  have hgrad : fderiv ℝ φ x v = GKEK.gradP (fun z => φ z.2) (0, x) i := by
    rw [← hφd.lineDeriv_eq_fderiv]
    exact cuspWeakBarrierTestPLineDerivative φ hφ i x
  rw [hgrad] at hprodLine
  exact hprodLine.lineDeriv

private theorem cuspWeakBarrierMomentumTestIsPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (fun x => x.p i * φ x) := by
  exact ⟨(cuspWeakBarrierMomentumCoordinateContDiff i).mul hφ.1,
    hφ.2.mul_left⟩

private theorem cuspWeakBarrierGradientBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hU : LocallyLipschitz U) (K : Set (Pos d))
    (hK : IsCompact K) : ∃ C : ℝ, ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  let L : {x // x ∈ K} → NNReal := fun x => Classical.choose (hU (x : Pos d))
  let T : {x // x ∈ K} → Set (Pos d) := fun x =>
    Classical.choose (Classical.choose_spec (hU (x : Pos d)))
  have hT (x : {x // x ∈ K}) : T x ∈ 𝓝 (x : Pos d) := by
    exact (Classical.choose_spec (Classical.choose_spec (hU (x : Pos d)))).1
  have hLipT (x : {x // x ∈ K}) : LipschitzOnWith (L x) U (T x) :=
    (Classical.choose_spec (Classical.choose_spec (hU (x : Pos d)))).2
  let r : {x // x ∈ K} → ℝ := fun x => Classical.choose (Metric.mem_nhds_iff.mp (hT x))
  have hr (x : {x // x ∈ K}) : 0 < r x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).1
  have hball (x : {x // x ∈ K}) : Metric.ball (x : Pos d) (r x) ⊆ T x :=
    (Classical.choose_spec (Metric.mem_nhds_iff.mp (hT x))).2
  have hbound (x : {x // x ∈ K}) (y : Pos d)
      (hy : y ∈ Metric.ball (x : Pos d) (r x)) : ‖gradient U y‖ ≤ (L x : ℝ) := by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitzOn ℝ (Metric.isOpen_ball.mem_nhds hy)
      ((hLipT x).mono (hball x))
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover
    (fun x : {x // x ∈ K} => Metric.ball (x : Pos d) (r x))
    (fun _ => Metric.isOpen_ball) (by
      intro q hq
      exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (hr ⟨q, hq⟩)⟩)
  refine ⟨∑ x ∈ S, (L x : ℝ), fun q hq => ?_⟩
  rcases Set.mem_iUnion₂.mp (hS hq) with ⟨x, hxS, hqx⟩
  calc
    ‖gradient U q‖ ≤ (L x : ℝ) := hbound x q hqx
    _ ≤ ∑ x ∈ S, (L x : ℝ) :=
      Finset.single_le_sum (fun y hy => NNReal.coe_nonneg _) hxS

private theorem cuspWeakBarrierPhaseQContinuous {d : ℕ} :
    Continuous (Phase.q : Phase d → Pos d) := by
  change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
  exact continuous_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).continuous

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
  have hbound (x : Phase d) (hx : x ∈ K) : |a x| ≤ C' := by
    have hq : x.q ∈ Phase.q '' K := ⟨x, hx, rfl⟩
    have hnorm := hC x.q hq
    have hcoord : |gradient U x.q i| ≤ ‖gradient U x.q‖ := by
      rw [← Real.norm_eq_abs]
      calc
        ‖gradient U x.q i‖ = |inner ℝ (gradient U x.q) (EuclideanSpace.single i 1)| := by
          congr 1
          rw [EuclideanSpace.inner_single_right]
          simp
        _ ≤ ‖gradient U x.q‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ :=
          abs_real_inner_le_norm _ _
        _ = ‖gradient U x.q‖ := by simp
    exact (hcoord.trans hnorm).trans (le_max_left C 0)
  have hIntK : IntegrableOn a K volume := by
    refine IntegrableOn.of_bound hK.measure_lt_top haMeas.aestronglyMeasurable C' ?_
    exact (ae_restrict_iff' hK.measurableSet).2
      (Filter.Eventually.of_forall fun x hx => hbound x hx)
  have hIntW : IntegrableOn a (W : Set (Phase d)) volume :=
    hIntK.mono_set subset_closure
  exact hIntW.locallyIntegrableOn

private theorem cuspWeakBarrierPLineDerivativeAt {d : ℕ}
    {f : Phase d → ℝ} {x : Phase d} (hf : DifferentiableAt ℝ f x) (i : Fin d) :
    lineDeriv ℝ f x (cuspWeakBarrierPDirection i) =
      GKEK.gradP (fun z => f z.2) (0, x) i := by
  let e : Pos d := EuclideanSpace.single i 1
  let pslice : Pos d → ℝ := fun p => f (Phase.mk x.q p)
  have hpmapCont : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hpmap : DifferentiableAt ℝ (fun p : Pos d => Phase.mk x.q p) x.p :=
    (hpmapCont.differentiable (by norm_num)).differentiableAt
  have hp : DifferentiableAt ℝ pslice x.p := hf.comp x.p hpmap
  have hcoord (t : ℝ) : Phase.mk x.q (x.p + t • e) =
      x + t • cuspWeakBarrierPDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierPDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ f x (cuspWeakBarrierPDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt (fun t : ℝ => f (x + t • cuspWeakBarrierPDirection i))
        (fderiv ℝ f x (cuspWeakBarrierPDirection i)) 0 :=
      hf.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => f (x + t • cuspWeakBarrierPDirection i)) =
        fun t => pslice (x.p + t • e) := by
      funext t
      exact (hcoord t).symm ▸ rfl
    rw [hfun] at h₁
    exact h₁.unique h₂
  have hgradcoord : GKEK.gradP (fun z => f z.2) (0, x) i =
      fderiv ℝ pslice x.p e := by
    change gradient pslice x.p i = _
    calc
      gradient pslice x.p i = inner ℝ (gradient pslice x.p) e := by
        rw [EuclideanSpace.inner_single_right]
        simp
      _ = fderiv ℝ pslice x.p e := inner_gradient_left
  rw [hf.lineDeriv_eq_fderiv, hlineEq, hgradcoord]

private theorem cuspWeakBarrierPLineDerivativeAE {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B) (i : Fin d) :
    ∀ᵐ x ∂(volume.restrict V),
      lineDeriv ℝ B x (cuspWeakBarrierPDirection i) =
        GKEK.gradP (fun z => B z.2) (0, x) i := by
  apply (ae_restrict_iff' hV.measurableSet).2
  filter_upwards [hB.ae_differentiableAt_of_mem (μ := volume) hV] with x hx hxV
  exact cuspWeakBarrierPLineDerivativeAt (hx hxV) i

private theorem cuspWeakBarrierLocallyLipschitzMultiplierLine {d : ℕ}
    {D : Set (Phase d)} (hD : IsOpen D) {u u' ψ ψ' : Phase d → ℝ}
    (v : Phase d) (hu : TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u u' v)
    (hψ : LocallyLipschitzOn D ψ)
    (hψ' : ∀ᵐ x ∂(volume.restrict D), lineDeriv ℝ ψ x v = ψ' x) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ (fun x => ψ x * u x)
      (fun x => ψ x * u' x + ψ' x * u x) v := by
  rw [TauCeti.hasWeakLineDerivOn_iff_forall_isCompact_closure]
  intro W hWc hWD
  have hclosureD : (W : Set (Phase d)) ⊆ D := subset_closure.trans hWD
  have huW := hu.mono hclosureD
  obtain ⟨C, hC⟩ := (hψ.mono hWD).exists_lipschitzOnWith_of_compact hWc
  have hmult := huW.lipschitzOnWith_smul (hC.mono subset_closure)
  apply hmult.congr_ae_deriv
  have hψ'W : ∀ᵐ x ∂(volume.restrict (W : Set (Phase d))),
      lineDeriv ℝ ψ x v = ψ' x :=
    hψ'.filter_mono (ae_mono (Measure.restrict_mono_set volume hclosureD))
  filter_upwards [hψ'W] with x hx
  simp only [smul_eq_mul, hx]

private theorem cuspWeakBarrierWeakLineSetIntegral {d : ℕ}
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
    exact TauCeti.setIntegral_smul_eq_integral_smul (μ := volume) (w := u') ψ
  calc
    ∫ x in D, lineDeriv ℝ φ x v * u x ∂volume =
        ∫ x, lineDeriv ℝ φ x v * u x ∂volume := hleft
    _ = -∫ x, φ x * u' x ∂volume := by
      simpa only [ψ, TestFunction.coe_mk, smul_eq_mul] using
        hline.integral_lineDeriv_smul_eq_neg_integral_smul ψ
    _ = -∫ x in D, φ x * u' x ∂volume := by rw [← hright]

set_option maxHeartbeats 400000 in
-- Weak Leibniz and local-integrability elaboration expands dependent measure-theory definitions.
-- This headroom is scoped to this single helper.
private theorem cuspWeakBarrierDriftPairingForTest {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B a : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B) (i : Fin d) (ha : LocallyIntegrableOn a V volume)
    (haLine : ∀ x ∈ V, HasLineDerivAt ℝ a 0 x (cuspWeakBarrierPDirection i))
    {ψ : Phase d → ℝ} (hψ : GKEK.IsPhaseTest ψ) (hψV : tsupport ψ ⊆ V) :
    (∫ x in V, a x * B x * GKEK.gradP (fun z => ψ z.2) (0, x) i ∂volume) =
      -(∫ x in V, a x * GKEK.gradP (fun z => B z.2) (0, x) i * ψ x ∂volume) ∧
    Integrable (fun x => a x * B x * GKEK.gradP (fun z => ψ z.2) (0, x) i)
      (volume.restrict V) ∧
    Integrable (fun x => a x * GKEK.gradP (fun z => B z.2) (0, x) i * ψ x)
      (volume.restrict V) := by
  classical
  let v := cuspWeakBarrierPDirection i
  have haZero : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ a (fun _ => 0) v :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt ha locallyIntegrableOn_zero haLine
  have hBderivAE : ∀ᵐ x ∂(volume.restrict V),
      lineDeriv ℝ B x v = GKEK.gradP (fun z => B z.2) (0, x) i :=
    cuspWeakBarrierPLineDerivativeAE hV hB i
  have habLine := cuspWeakBarrierLocallyLipschitzMultiplierLine hV v haZero hB hBderivAE
  have habLine' : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩
      (fun x => a x * B x) (fun x => a x * GKEK.gradP (fun z => B z.2) (0, x) i) v := by
    have hmulEq : (fun x => B x * a x) =ᵐ[volume.restrict V]
        fun x => a x * B x := Filter.Eventually.of_forall fun x => by ring
    have hderEq : (fun x => B x * 0 +
        GKEK.gradP (fun z => B z.2) (0, x) i * a x) =ᵐ[volume.restrict V]
        fun x => a x * GKEK.gradP (fun z => B z.2) (0, x) i :=
      Filter.Eventually.of_forall fun x => by ring
    exact (habLine.congr_ae hmulEq).congr_ae_deriv hderEq
  have habLoc : LocallyIntegrableOn (fun x => a x * B x) V volume :=
    ha.mul_continuousOn hB.continuousOn hV.isLocallyClosed
  have hderLoc := habLine'.locallyIntegrableOn_deriv
  have hgradψCont : Continuous (fun x => GKEK.gradP (fun z => ψ z.2) (0, x) i) := by
    rw [cuspWeakBarrierTestGradPAsFDeriv ψ hψ.1 i]
    exact ((hψ.1.contDiff_fderiv_apply (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const)).continuous
  have hgradψSupp : tsupport (fun x => GKEK.gradP (fun z => ψ z.2) (0, x) i) ⊆ tsupport ψ :=
    cuspWeakBarrierTestGradPSupport ψ hψ.1 i
  have hgradψCompact : HasCompactSupport
      (fun x => GKEK.gradP (fun z => ψ z.2) (0, x) i) :=
    hψ.2.isCompact.of_isClosed_subset (isClosed_tsupport _) hgradψSupp
  have hleftGlobal : Integrable
      (fun x => GKEK.gradP (fun z => ψ z.2) (0, x) i * (a x * B x)) volume :=
    habLoc.integrable_smul_left_of_hasCompactSupport hgradψCont hgradψCompact
      (hgradψSupp.trans hψV)
  have hleftInt : Integrable
      (fun x => a x * B x * GKEK.gradP (fun z => ψ z.2) (0, x) i)
      (volume.restrict V) := by
    exact (hleftGlobal.mono_measure Measure.restrict_le_self).congr
      (Filter.Eventually.of_forall fun x => by ring)
  have hrightGlobal : Integrable
      (fun x => ψ x * (a x * GKEK.gradP (fun z => B z.2) (0, x) i)) volume :=
    hderLoc.integrable_smul_left_of_hasCompactSupport hψ.1.continuous hψ.2 hψV
  have hrightInt : Integrable
      (fun x => a x * GKEK.gradP (fun z => B z.2) (0, x) i * ψ x)
      (volume.restrict V) := by
    exact (hrightGlobal.mono_measure Measure.restrict_le_self).congr
      (Filter.Eventually.of_forall fun x => by ring)
  have hpair := cuspWeakBarrierWeakLineSetIntegral hV v habLine' ψ hψ hψV
  refine ⟨?_, hleftInt, hrightInt⟩
  calc
    ∫ x in V, a x * B x * GKEK.gradP (fun z => ψ z.2) (0, x) i ∂volume =
        ∫ x in V, lineDeriv ℝ ψ x v * (a x * B x) ∂volume := by
          apply setIntegral_congr_fun hV.measurableSet
          intro x hx
          change a x * B x * GKEK.gradP (fun z => ψ z.2) (0, x) i =
            lineDeriv ℝ ψ x (cuspWeakBarrierPDirection i) * (a x * B x)
          rw [← cuspWeakBarrierTestPLineDerivative ψ hψ.1 i x]
          ring
    _ = -∫ x in V, ψ x * (a x * GKEK.gradP (fun z => B z.2) (0, x) i) ∂volume := hpair
    _ = -(∫ x in V, a x * GKEK.gradP (fun z => B z.2) (0, x) i * ψ x ∂volume) := by
          congr 1
          apply setIntegral_congr_fun hV.measurableSet
          intro x hx
          ring

private theorem cuspWeakBarrierInnerCoordinateSum {d : ℕ} (v w : Pos d) :
    inner ℝ v w = ∑ i : Fin d, v i * w i := by
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem cuspWeakBarrierInnerDriftSplit {d : ℕ} (v w z : Pos d) (γ : ℝ) :
    inner ℝ (v + γ • w) z =
      (∑ i : Fin d, v i * z i) + γ * (∑ i : Fin d, w i * z i) := by
  rw [cuspWeakBarrierInnerCoordinateSum]
  simp only [PiLp.add_apply, PiLp.smul_apply]
  calc
    (∑ i : Fin d, (v i + γ * w i) * z i) =
        ∑ i : Fin d, (v i * z i + γ * (w i * z i)) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum]

private theorem cuspWeakBarrierMomentumDriftPairingCore {d : ℕ}
    {V : Set (Phase d)} (hV : IsOpen V) {B : Phase d → ℝ}
    (hB : LocallyLipschitzOn V B) {U : Pos d → ℝ} (hU : LocallyLipschitz U)
    {γ : ℝ} (_hγ : 0 < γ) {φ : Phase d → ℝ} (hφ : GKEK.IsPhaseTest φ)
    (hφV : tsupport φ ⊆ V) :
    (∫ x in V, B x * (inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun w => φ w.2) (0, x)) + γ * (d : ℝ) * φ x) ∂volume) =
    -(∫ x in V, inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun w => B w.2) (0, x)) * φ x ∂volume) := by
  classical
  let leftConfig : Fin d → Phase d → ℝ := fun i x =>
    gradient U x.q i * B x * GKEK.gradP (fun z => φ z.2) (0, x) i
  let rightConfig : Fin d → Phase d → ℝ := fun i x =>
    gradient U x.q i * GKEK.gradP (fun z => B z.2) (0, x) i * φ x
  let leftFriction : Fin d → Phase d → ℝ := fun i x =>
    B x * (x.p i * GKEK.gradP (fun z => φ z.2) (0, x) i + φ x)
  let rightFriction : Fin d → Phase d → ℝ := fun i x =>
    GKEK.gradP (fun z => B z.2) (0, x) i * (x.p i * φ x)
  have hA : ∀ i : Fin d,
      (∫ x in V, leftConfig i x ∂volume) = -(∫ x in V, rightConfig i x ∂volume) ∧
      Integrable (leftConfig i) (volume.restrict V) ∧
      Integrable (rightConfig i) (volume.restrict V) := by
    intro i
    let a : Phase d → ℝ := fun x => gradient U x.q i
    have haLoc : LocallyIntegrableOn a V volume :=
      cuspWeakBarrierGradientComponentLocallyIntegrable hV U hU i
    have haLine (x : Phase d) (hx : x ∈ V) :
        HasLineDerivAt ℝ a 0 x (cuspWeakBarrierPDirection i) := by
      have hpath : (fun t : ℝ => a (x + t • cuspWeakBarrierPDirection i)) =
          fun _ => a x := by
        funext t
        simp [a, cuspWeakBarrierPDirection, Phase.q, Phase.mk]
      change HasDerivAt (fun t : ℝ => a (x + t • cuspWeakBarrierPDirection i)) 0 0
      rw [hpath]
      simpa using (hasDerivAt_const (0 : ℝ) (a x))
    have hp := cuspWeakBarrierDriftPairingForTest hV hB i haLoc haLine hφ hφV
    simpa only [leftConfig, rightConfig, a] using hp
  have hBderiv : ∀ i : Fin d,
      (∫ x in V, leftFriction i x ∂volume) = -(∫ x in V, rightFriction i x ∂volume) ∧
      Integrable (leftFriction i) (volume.restrict V) ∧
      Integrable (rightFriction i) (volume.restrict V) := by
    intro i
    let a : Phase d → ℝ := fun _ => 1
    have haLoc : LocallyIntegrableOn a V volume := locallyIntegrableOn_const 1
    have haLine (x : Phase d) (hx : x ∈ V) :
        HasLineDerivAt ℝ a 0 x (cuspWeakBarrierPDirection i) := by
      change HasDerivAt (fun t : ℝ => (1 : ℝ)) 0 0
      exact hasDerivAt_const (0 : ℝ) (1 : ℝ)
    have htest : GKEK.IsPhaseTest (fun x => x.p i * φ x) :=
      cuspWeakBarrierMomentumTestIsPhaseTest φ hφ i
    have htestV : tsupport (fun x => x.p i * φ x) ⊆ V :=
      tsupport_mul_subset_right.trans hφV
    have hp := cuspWeakBarrierDriftPairingForTest hV hB i haLoc haLine htest htestV
    have hderiv (x : Phase d) :
        GKEK.gradP (fun z => z.2.p i * φ z.2) (0, x) i =
          φ x + x.p i * GKEK.gradP (fun z => φ z.2) (0, x) i := by
      calc
        GKEK.gradP (fun z => z.2.p i * φ z.2) (0, x) i =
            lineDeriv ℝ (fun y => y.p i * φ y) x (cuspWeakBarrierPDirection i) :=
          (cuspWeakBarrierTestPLineDerivative (fun y => y.p i * φ y)
            (cuspWeakBarrierMomentumTestIsPhaseTest φ hφ i).1 i x).symm
        _ = φ x + x.p i * GKEK.gradP (fun z => φ z.2) (0, x) i :=
          cuspWeakBarrierMomentumTestPDerivative φ hφ.1 i x
    have hleft : (∫ x in V, leftFriction i x ∂volume) =
        ∫ x in V, a x * B x * GKEK.gradP (fun z => z.2.p i * φ z.2) (0, x) i ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [leftFriction]
      rw [hderiv x]
      simp only [a, one_mul]
      ring
    have hright : (∫ x in V, rightFriction i x ∂volume) =
        ∫ x in V, a x * GKEK.gradP (fun z => B z.2) (0, x) i * (x.p i * φ x)
          ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with x
      dsimp [rightFriction]
      simp only [a, one_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hleft, hright]
      simpa [a] using hp.1
    · exact hp.2.1.congr (Filter.Eventually.of_forall fun x => by
        dsimp [leftFriction]
        rw [hderiv x]
        simp only [a, one_mul]
        ring)
    · exact hp.2.2.congr (Filter.Eventually.of_forall fun x => by
        dsimp [rightFriction]
        simp only [a, one_mul])
  let ν := volume.restrict V
  have hleftConfigInt : ∀ i, Integrable (leftConfig i) ν := fun i => (hA i).2.1
  have hrightConfigInt : ∀ i, Integrable (rightConfig i) ν := fun i => (hA i).2.2
  have hleftFrictionInt : ∀ i, Integrable (leftFriction i) ν := fun i => (hBderiv i).2.1
  have hrightFrictionInt : ∀ i, Integrable (rightFriction i) ν := fun i => (hBderiv i).2.2
  have hleftConfigSum : Integrable (fun x => ∑ i : Fin d, leftConfig i x) ν :=
    integrable_finsetSum _ (fun i _ => hleftConfigInt i)
  have hrightConfigSum : Integrable (fun x => ∑ i : Fin d, rightConfig i x) ν :=
    integrable_finsetSum _ (fun i _ => hrightConfigInt i)
  have hleftFrictionSum : Integrable (fun x => ∑ i : Fin d, leftFriction i x) ν :=
    integrable_finsetSum _ (fun i _ => hleftFrictionInt i)
  have hrightFrictionSum : Integrable (fun x => ∑ i : Fin d, rightFriction i x) ν :=
    integrable_finsetSum _ (fun i _ => hrightFrictionInt i)
  have hleftAllInt : Integrable
      (fun x => (∑ i : Fin d, leftConfig i x) + γ * ∑ i : Fin d, leftFriction i x) ν :=
    hleftConfigSum.add (hleftFrictionSum.const_mul γ)
  have hrightAllInt : Integrable
      (fun x => (∑ i : Fin d, rightConfig i x) + γ * ∑ i : Fin d, rightFriction i x) ν :=
    hrightConfigSum.add (hrightFrictionSum.const_mul γ)
  have hleftPoint (x : Phase d) :
      B x * (inner ℝ (gradient U x.q + γ • x.p)
        (GKEK.gradP (fun w => φ w.2) (0, x)) + γ * (d : ℝ) * φ x) =
      (∑ i : Fin d, leftConfig i x) + γ * ∑ i : Fin d, leftFriction i x := by
    have hconfig : B x * ((∑ i : Fin d, gradient U x.q i *
        GKEK.gradP (fun w => φ w.2) (0, x) i) + γ *
        (∑ i : Fin d, x.p i * GKEK.gradP (fun w => φ w.2) (0, x) i)) =
        (∑ i : Fin d, leftConfig i x) + γ *
          (B x * ∑ i : Fin d, x.p i * GKEK.gradP (fun w => φ w.2) (0, x) i) := by
      calc
        _ = B x * (∑ i : Fin d, gradient U x.q i *
            GKEK.gradP (fun w => φ w.2) (0, x) i) +
            γ * (B x * ∑ i : Fin d, x.p i * GKEK.gradP (fun w => φ w.2) (0, x) i) := by ring
        _ = (∑ i : Fin d, B x * (gradient U x.q i *
            GKEK.gradP (fun w => φ w.2) (0, x) i)) +
            γ * (∑ i : Fin d, B x * (x.p i * GKEK.gradP (fun w => φ w.2) (0, x) i)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
        _ = _ := by
              apply congrArg₂ (fun a b : ℝ => a + b)
              · apply Finset.sum_congr rfl
                intro i hi
                dsimp [leftConfig]
                ring
              · apply congrArg (fun t : ℝ => γ * t)
                rw [Finset.mul_sum]
    have hfriction : (∑ i : Fin d, leftFriction i x) =
        B x * (∑ i : Fin d, x.p i * GKEK.gradP (fun w => φ w.2) (0, x) i) +
          (d : ℝ) * (B x * φ x) := by
      calc
        _ = ∑ i : Fin d,
            (B x * (x.p i * GKEK.gradP (fun w => φ w.2) (0, x) i) + B x * φ x) := by
              apply Finset.sum_congr rfl
              intro i hi
              dsimp [leftFriction]
              ring
        _ = (∑ i : Fin d, B x * (x.p i *
            GKEK.gradP (fun w => φ w.2) (0, x) i)) +
            ∑ i : Fin d, B x * φ x := Finset.sum_add_distrib
        _ = _ := by
              rw [← Finset.mul_sum]
              simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    calc
      _ = B x * ((∑ i : Fin d, gradient U x.q i *
            GKEK.gradP (fun w => φ w.2) (0, x) i) + γ *
            (∑ i : Fin d, x.p i * GKEK.gradP (fun w => φ w.2) (0, x) i)) +
            γ * ((d : ℝ) * (B x * φ x)) := by
              rw [cuspWeakBarrierInnerDriftSplit]
              ring
      _ = (∑ i : Fin d, leftConfig i x) + γ *
            (B x * (∑ i : Fin d, x.p i *
              GKEK.gradP (fun w => φ w.2) (0, x) i) + (d : ℝ) * (B x * φ x)) := by
              rw [hconfig]
              ring
      _ = _ := by rw [hfriction]
  have hrightPoint (x : Phase d) :
      inner ℝ (gradient U x.q + γ • x.p)
          (GKEK.gradP (fun w => B w.2) (0, x)) * φ x =
        (∑ i : Fin d, rightConfig i x) + γ * ∑ i : Fin d, rightFriction i x := by
    rw [cuspWeakBarrierInnerDriftSplit]
    dsimp [rightConfig, rightFriction]
    calc
      _ = (∑ i : Fin d, gradient U x.q i *
            GKEK.gradP (fun w => B w.2) (0, x) i) * φ x +
            γ * ((∑ i : Fin d, x.p i * GKEK.gradP (fun w => B w.2) (0, x) i) * φ x) := by ring
      _ = (∑ i : Fin d, gradient U x.q i *
            GKEK.gradP (fun w => B w.2) (0, x) i * φ x) +
            γ * (∑ i : Fin d, x.p i * GKEK.gradP (fun w => B w.2) (0, x) i * φ x) := by
              rw [Finset.sum_mul, Finset.sum_mul]
      _ = _ := by
            apply congrArg₂ (fun a b : ℝ => a + b)
            · apply Finset.sum_congr rfl
              intro i hi
              rfl
            · apply congrArg (fun t : ℝ => γ * t)
              apply Finset.sum_congr rfl
              intro i hi
              ring
  have hleftIntegral :
      (∫ x in V, B x * (inner ℝ (gradient U x.q + γ • x.p)
        (GKEK.gradP (fun w => φ w.2) (0, x)) + γ * (d : ℝ) * φ x) ∂volume) =
      (∑ i : Fin d, ∫ x in V, leftConfig i x ∂volume) +
        γ * (∑ i : Fin d, ∫ x in V, leftFriction i x ∂volume) := by
    change (∫ x, B x * (inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun w => φ w.2) (0, x)) + γ * (d : ℝ) * φ x) ∂ν) = _
    calc
      _ = ∫ x, (∑ i : Fin d, leftConfig i x) +
          γ * (∑ i : Fin d, leftFriction i x) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hleftPoint
      _ = (∫ x, ∑ i : Fin d, leftConfig i x ∂ν) +
          γ * (∫ x, ∑ i : Fin d, leftFriction i x ∂ν) := by
        rw [integral_add hleftConfigSum (hleftFrictionSum.const_mul γ), integral_const_mul]
      _ = (∑ i : Fin d, ∫ x in V, leftConfig i x ∂volume) +
          γ * (∑ i : Fin d, ∫ x in V, leftFriction i x ∂volume) := by
        rw [integral_finsetSum Finset.univ (fun i hi => hleftConfigInt i),
          integral_finsetSum Finset.univ (fun i hi => hleftFrictionInt i)]
  have hrightIntegral :
      (∫ x in V, inner ℝ (gradient U x.q + γ • x.p)
        (GKEK.gradP (fun w => B w.2) (0, x)) * φ x ∂volume) =
      (∑ i : Fin d, ∫ x in V, rightConfig i x ∂volume) +
        γ * (∑ i : Fin d, ∫ x in V, rightFriction i x ∂volume) := by
    change (∫ x, inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun w => B w.2) (0, x)) * φ x ∂ν) = _
    calc
      _ = ∫ x, (∑ i : Fin d, rightConfig i x) +
          γ * (∑ i : Fin d, rightFriction i x) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall hrightPoint
      _ = (∫ x, ∑ i : Fin d, rightConfig i x ∂ν) +
          γ * (∫ x, ∑ i : Fin d, rightFriction i x ∂ν) := by
        rw [integral_add hrightConfigSum (hrightFrictionSum.const_mul γ), integral_const_mul]
      _ = (∑ i : Fin d, ∫ x in V, rightConfig i x ∂volume) +
          γ * (∑ i : Fin d, ∫ x in V, rightFriction i x ∂volume) := by
        rw [integral_finsetSum Finset.univ (fun i hi => hrightConfigInt i),
          integral_finsetSum Finset.univ (fun i hi => hrightFrictionInt i)]
  have hcfgSum :
      (∑ i : Fin d, ∫ x in V, leftConfig i x ∂volume) =
      -(∑ i : Fin d, ∫ x in V, rightConfig i x ∂volume) := by
    calc
      _ = ∑ i : Fin d, -(∫ x in V, rightConfig i x ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hA i).1
      _ = _ := by rw [Finset.sum_neg_distrib]
  have hfricSum :
      (∑ i : Fin d, ∫ x in V, leftFriction i x ∂volume) =
      -(∑ i : Fin d, ∫ x in V, rightFriction i x ∂volume) := by
    calc
      _ = ∑ i : Fin d, -(∫ x in V, rightFriction i x ∂volume) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hBderiv i).1
      _ = _ := by rw [Finset.sum_neg_distrib]
  calc
    _ = (∑ i : Fin d, ∫ x in V, leftConfig i x ∂volume) +
        γ * (∑ i : Fin d, ∫ x in V, leftFriction i x ∂volume) := hleftIntegral
    _ = -(∫ x in V, inner ℝ (gradient U x.q + γ • x.p)
        (GKEK.gradP (fun w => B w.2) (0, x)) * φ x ∂volume) := by
      calc
        _ = -( (∑ i : Fin d, ∫ x in V, rightConfig i x ∂volume) +
            γ * (∑ i : Fin d, ∫ x in V, rightFriction i x ∂volume)) := by
              rw [hcfgSum, hfricSum]
              ring
        _ = _ := by rw [← hrightIntegral]

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches): momentum
integration by parts transfers the configuration force and the linear friction drift from the test
function onto the locally Lipschitz barrier. -/
theorem cuspWeakBarrierMomentumDriftPairing {d : ℕ} {V : Set (Phase d)} (hV : IsOpen V)
    {B : Phase d → ℝ} (hB : LocallyLipschitzOn V B) {U : Pos d → ℝ}
    (hU : LocallyLipschitz U) {γ : ℝ} (hγ : 0 < γ) {φ : Phase d → ℝ}
    (hφ : GKEK.IsPhaseTest φ) (hφV : tsupport φ ⊆ V) :
    (∫ x in V, B x * (inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun w => φ w.2) (0, x)) + γ * (d : ℝ) * φ x) ∂volume) =
    -(∫ x in V, inner ℝ (gradient U x.q + γ • x.p)
      (GKEK.gradP (fun w => B w.2) (0, x)) * φ x ∂volume) := by
  exact cuspWeakBarrierMomentumDriftPairingCore hV hB hU hγ hφ hφV

end GKEK.Internal.Cusp

end
