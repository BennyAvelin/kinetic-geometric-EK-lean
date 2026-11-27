/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.MomentumSobolev
public import GeometricKineticEK.Frozen.Defs.gradP
public import GeometricKineticEK.Frozen.Defs.lapP
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-! Support for the weak comparison step in the proof of Proposition (sh:prop:branches). The source
is the momentum diffusion integration by parts in the weak comparison argument. -/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff Laplacian

namespace GKEK.Internal.Cusp

local instance instCuspWeakBarrierMomentumDiffusionPhaseBoundedSMul {d : ℕ} :
    IsBoundedSMul ℝ (Phase d) :=
  IsBoundedSMul.of_norm_smul_le (fun r x => norm_smul_le r x)

local instance instCuspWeakBarrierMomentumDiffusionPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (Phase d) := IsBoundedSMul.continuousSMul

private noncomputable def cuspWeakBarrierMomentumDirection {d : ℕ} (i : Fin d) : Phase d :=
  Phase.mk 0 (EuclideanSpace.single i 1)

set_option maxHeartbeats 400000 in
-- Transfer the weak Fréchet derivative to the momentum coordinate on product phase space.
private theorem cuspWeakBarrierMomentumLineDerivative {d : ℕ} {D : Set (Phase d)}
    (hD : IsOpen D) {u : Phase d → ℝ} (hu : LocallyLipschitzOn D u) (i : Fin d) :
    TauCeti.HasWeakLineDerivOn volume ⟨D, hD⟩ u
      (fun x => GKEK.gradP (fun z => u z.2) (0, x) i)
      (cuspWeakBarrierMomentumDirection i) := by
  have hfull : TauCeti.HasWeakFDerivOn volume ⟨D, hD⟩ u (fderiv ℝ u) :=
    hu.hasWeakFDerivOn_fderiv
  have hline := hfull.hasWeakLineDerivOn (cuspWeakBarrierMomentumDirection i)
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
      x + t • cuspWeakBarrierMomentumDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierMomentumDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ u x (cuspWeakBarrierMomentumDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt (fun t : ℝ => u (x + t • cuspWeakBarrierMomentumDirection i))
        (fderiv ℝ u x (cuspWeakBarrierMomentumDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => u (x + t • cuspWeakBarrierMomentumDirection i)) =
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

private theorem cuspWeakBarrierTestPLineDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    lineDeriv ℝ φ x (cuspWeakBarrierMomentumDirection i) =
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
      x + t • cuspWeakBarrierMomentumDirection i := by
    apply WithLp.ofLp_injective
    apply Prod.ext <;>
      simp [cuspWeakBarrierMomentumDirection, GKEK.Phase.mk, GKEK.Phase.q,
        GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hlineEq : fderiv ℝ φ x (cuspWeakBarrierMomentumDirection i) =
      fderiv ℝ pslice x.p e := by
    have h₁ : HasDerivAt (fun t : ℝ => φ (x + t • cuspWeakBarrierMomentumDirection i))
        (fderiv ℝ φ x (cuspWeakBarrierMomentumDirection i)) 0 :=
      hphase.hasFDerivAt.hasLineDerivAt _
    have h₂ : HasDerivAt (fun t : ℝ => pslice (x.p + t • e))
        (fderiv ℝ pslice x.p e) 0 := by
      have hbase : HasDerivAt (fun t : ℝ => x.p + t • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
      have hp0 : HasFDerivAt pslice (fderiv ℝ pslice x.p)
          (x.p + (0 : ℝ) • e) := by simpa using hp.hasFDerivAt
      exact hp0.comp_hasDerivAt 0 hbase
    have hfun : (fun t : ℝ => φ (x + t • cuspWeakBarrierMomentumDirection i)) =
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
  rw [hphase.lineDeriv_eq_fderiv, hlineEq, hgradcoord]

private theorem cuspWeakBarrierPhasePartialLineDerivative {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) (x : Phase d) :
    GKEK.phaseMomentumPartial φ i x =
      lineDeriv ℝ φ x (cuspWeakBarrierMomentumDirection i) := by
  calc
    GKEK.phaseMomentumPartial φ i x = GKEK.gradP (fun z => φ z.2) (0, x) i := by
      change fderiv ℝ (fun p : Pos d => φ (Phase.mk x.q p)) x.p
          (EuclideanSpace.single i 1) =
        gradient (fun p : Pos d => φ (Phase.mk x.q p)) x.p i
      rw [← inner_gradient_left, EuclideanSpace.inner_single_right]
      simp
    _ = lineDeriv ℝ φ x (cuspWeakBarrierMomentumDirection i) :=
      (cuspWeakBarrierTestPLineDerivative φ hφ i x).symm

private theorem cuspWeakBarrierTestGradPContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierMomentumDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakBarrierTestPLineDerivative φ hφ i x).symm
  rw [heq]
  have hmap : ContDiff ℝ ∞
      (fun x : Phase d => (x, cuspWeakBarrierMomentumDirection i)) :=
    contDiff_id.prodMk contDiff_const
  exact (hφ.contDiff_fderiv_apply (m := ∞) (by simp)).comp hmap

private theorem cuspWeakBarrierTestGradPIsPhaseTest {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    GKEK.IsPhaseTest (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) := by
  refine ⟨cuspWeakBarrierTestGradPContDiff φ hφ.1 i, ?_⟩
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierMomentumDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakBarrierTestPLineDerivative φ hφ.1 i x).symm
  rw [heq]
  exact hφ.2.fderiv_apply (𝕜 := ℝ) (cuspWeakBarrierMomentumDirection i)

private theorem cuspWeakBarrierTestGradPTsupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : GKEK.IsPhaseTest φ) (i : Fin d) :
    tsupport (fun x => GKEK.gradP (fun z => φ z.2) (0, x) i) ⊆ tsupport φ := by
  have heq : (fun x : Phase d => GKEK.gradP (fun z => φ z.2) (0, x) i) =
      fun x => fderiv ℝ φ x (cuspWeakBarrierMomentumDirection i) := by
    funext x
    have hdiff : DifferentiableAt ℝ φ x := hφ.1.differentiable (by simp) x
    rw [← hdiff.lineDeriv_eq_fderiv]
    exact (cuspWeakBarrierTestPLineDerivative φ hφ.1 i x).symm
  rw [heq]
  exact tsupport_fderiv_apply_subset ℝ (cuspWeakBarrierMomentumDirection i)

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
  have hi' :
      fderiv ℝ (fun p : Pos d => GKEK.gradP (fun z => u z.2)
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

private theorem cuspWeakBarrierTestLapPAsFrozenGrad {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, GKEK.gradP
        (fun z => GKEK.gradP (fun w => φ w.2) (0, z.2) i) (0, x) i := by
  have hf : ContDiff ℝ 2 (fun p : Pos d => φ (Phase.mk x.q p)) :=
    (hφ.comp (WithLp.contDiff_toLp.comp
      (contDiff_const.prodMk contDiff_id))).of_le (by norm_num)
  rw [cuspWeakBarrierLapPAsSumFDeriv hf]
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

private theorem cuspWeakBarrierTestLapPLineDerivatives {d : ℕ}
    (φ : Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (x : Phase d) :
    GKEK.lapP (fun z => φ z.2) (0, x) =
      ∑ i : Fin d, lineDeriv ℝ
        (fun y => GKEK.gradP (fun z => φ z.2) (0, y) i) x
        (cuspWeakBarrierMomentumDirection i) := by
  rw [cuspWeakBarrierTestLapPAsFrozenGrad φ hφ x]
  apply Finset.sum_congr rfl
  intro i hi
  exact (cuspWeakBarrierTestPLineDerivative
    (fun y => GKEK.gradP (fun z => φ z.2) (0, y) i)
    (cuspWeakBarrierTestGradPContDiff φ hφ i) i x).symm

private theorem cuspWeakBarrierMomentumTrace {d : ℕ} {V : Set (Phase d)}
    {B : Phase d → ℝ}
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    {x : Phase d} (hx : x ∈ V) :
    GKEK.lapP (fun z => B z.2) (0, x) =
      ∑ i : Fin d, GKEK.gradP
        (fun z => GKEK.gradP (fun w => B w.2) (0, z.2) i) (0, x) i := by
  let f : Pos d → ℝ := fun p => B (Phase.mk x.q p)
  have hf : ContDiff ℝ 2 f := by
    exact hB₂ x hx
  rw [cuspWeakBarrierLapPAsSumFDeriv hf]
  apply Finset.sum_congr rfl
  intro i hi
  let g : Pos d → ℝ := fun p => GKEK.gradP (fun w => B w.2) (0, Phase.mk x.q p) i
  change fderiv ℝ g x.p (EuclideanSpace.single i 1) = gradient g x.p i
  calc
    fderiv ℝ g x.p (EuclideanSpace.single i 1) =
        inner ℝ (gradient g x.p) (EuclideanSpace.single i 1) := inner_gradient_left.symm
    _ = gradient g x.p i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem cuspWeakBarrierLocallyMemLpOnOfLocallyLipschitz {d : ℕ}
    {V : Set (Phase d)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Phase d → E} (hf : LocallyLipschitzOn V f) :
    GKEK.LocallyMemLpOn volume V f := by
  intro K hK hKV
  have hfK : ContinuousOn f K := hf.continuousOn.mono hKV
  have hmeas : AEStronglyMeasurable f (volume.restrict K) :=
    hfK.aestronglyMeasurable_of_isCompact hK hK.measurableSet
  rw [MeasureTheory.memLp_two_iff_integrable_sq_norm hmeas]
  change IntegrableOn (fun x => ‖f x‖ ^ 2) K volume
  exact (hfK.norm.pow 2).integrableOn_compact hK

private theorem cuspWeakBarrierCoordinateLocallyLipschitz {d : ℕ}
    {V : Set (Phase d)} {G : Phase d → Pos d}
    (hG : LocallyLipschitzOn V G) (i : Fin d) :
    LocallyLipschitzOn V (fun x => G x i) := by
  intro x hx
  obtain ⟨C, s, hs, hLip⟩ := hG hx
  let π : Pos d →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).toContinuousLinearMap
  refine ⟨‖π‖₊ * C, s, hs, ?_⟩
  change LipschitzOnWith (‖π‖₊ * C) (fun y => π (G y)) s
  exact π.lipschitzWith.comp_lipschitzOnWith hLip

private theorem cuspWeakBarrierMomentumWeakGradient {d : ℕ} {V : Set (Phase d)}
    (hV : IsOpen V) {B : Phase d → ℝ} (hB : LocallyLipschitzOn V B)
    (hG : LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x))) :
    GKEK.HasWeakMomentumGradientOn V B (fun x => GKEK.gradP (fun w => B w.2) (0, x)) := by
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  have hGcoord : ∀ i, LocallyLipschitzOn V (fun x => G x i) := by
    intro i
    exact cuspWeakBarrierCoordinateLocallyLipschitz hG i
  have hBLoc : LocallyIntegrableOn B V volume :=
    hB.continuousOn.locallyIntegrableOn hV.measurableSet
  refine ⟨hV, hG.continuousOn.aestronglyMeasurable hV.measurableSet,
    cuspWeakBarrierLocallyMemLpOnOfLocallyLipschitz hB,
    cuspWeakBarrierLocallyMemLpOnOfLocallyLipschitz hG, ?_⟩
  intro φ hφ hφV i
  have hlineB := cuspWeakBarrierMomentumLineDerivative hV hB i
  have hpair := cuspWeakBarrierWeakLineSetIntegral hV
    (cuspWeakBarrierMomentumDirection i) hlineB φ hφ hφV
  calc
    ∫ x in V, B x * GKEK.phaseMomentumPartial φ i x ∂volume =
        ∫ x in V, lineDeriv ℝ φ x (cuspWeakBarrierMomentumDirection i) * B x ∂volume := by
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      change B x * GKEK.phaseMomentumPartial φ i x = _
      rw [cuspWeakBarrierPhasePartialLineDerivative φ hφ.1 i x]
      ring
    _ = -∫ x in V, φ x * G x i ∂volume := by
      simpa only [G] using hpair
    _ = -∫ x in V, G x i * φ x ∂volume := by
      congr 1
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      ring

set_option maxHeartbeats 400000 in
-- The proof performs two weak integrations by parts and sums the coordinate identities.
private theorem cuspWeakBarrierDiffusionPairing {d : ℕ} {V : Set (Phase d)}
    (hV : IsOpen V) {B : Phase d → ℝ} (hB : LocallyLipschitzOn V B)
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hGlocal : LocallyLipschitzOn V
      (fun x => GKEK.gradP (fun w => B w.2) (0, x))) {φ : Phase d → ℝ}
    (hφ : GKEK.IsPhaseTest φ) (hφV : tsupport φ ⊆ V) :
    (∫ x in V, B x * GKEK.lapP (fun w => φ w.2) (0, x) ∂volume) =
      ∫ x in V, GKEK.lapP (fun w => B w.2) (0, x) * φ x ∂volume := by
  let ψ : Fin d → Phase d → ℝ := fun i x => GKEK.gradP (fun z => φ z.2) (0, x) i
  let H : Fin d → Phase d → ℝ := fun i x =>
    GKEK.gradP (fun z => GKEK.gradP (fun w => B w.2) (0, z.2) i) (0, x) i
  let G : Phase d → Pos d := fun x => GKEK.gradP (fun w => B w.2) (0, x)
  have hψtest (i : Fin d) : GKEK.IsPhaseTest (ψ i) := by
    exact cuspWeakBarrierTestGradPIsPhaseTest φ hφ i
  have hψsupport (i : Fin d) : tsupport (ψ i) ⊆ V := by
    exact (cuspWeakBarrierTestGradPTsupport φ hφ i).trans hφV
  have hχtest (i : Fin d) : GKEK.IsPhaseTest (fun x =>
      GKEK.gradP (fun z => (ψ i) z.2) (0, x) i) := by
    exact cuspWeakBarrierTestGradPIsPhaseTest (ψ i) (hψtest i) i
  have hχsupport (i : Fin d) : tsupport (fun x =>
      GKEK.gradP (fun z => (ψ i) z.2) (0, x) i) ⊆ V := by
    exact (cuspWeakBarrierTestGradPTsupport (ψ i) (hψtest i) i).trans (hψsupport i)
  have hBLoc : LocallyIntegrableOn B V volume :=
    hB.continuousOn.locallyIntegrableOn hV.measurableSet
  have hGcoord (i : Fin d) : LocallyLipschitzOn V (fun x => G x i) :=
    cuspWeakBarrierCoordinateLocallyLipschitz hGlocal i
  have hlineG (i : Fin d) : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ (G · i) (H i)
      (cuspWeakBarrierMomentumDirection i) := by
    have hraw := cuspWeakBarrierMomentumLineDerivative hV (hGcoord i) i
    simpa [G, H] using hraw
  have hlineB (i : Fin d) : TauCeti.HasWeakLineDerivOn volume ⟨V, hV⟩ B (G · i)
      (cuspWeakBarrierMomentumDirection i) := by
    simpa [G] using cuspWeakBarrierMomentumLineDerivative hV hB i
  have hleftIntegrable (i : Fin d) :
      Integrable (fun x => lineDeriv ℝ (ψ i) x (cuspWeakBarrierMomentumDirection i) * B x)
        (volume.restrict V) := by
    have hχint : Integrable
        (fun x => (GKEK.gradP (fun z => (ψ i) z.2) (0, x) i) * B x) volume :=
      hBLoc.integrable_smul_left_of_hasCompactSupport
        (hχtest i).1.continuous (hχtest i).2 (hχsupport i)
    have hχintV := hχint.mono_measure (μ := volume.restrict V) (ν := volume)
      Measure.restrict_le_self
    refine hχintV.congr ?_
    filter_upwards with x
    rw [cuspWeakBarrierTestPLineDerivative (ψ i) (hψtest i).1 i x]
  have hrightIntegrable (i : Fin d) :
      Integrable (fun x => H i x * φ x) (volume.restrict V) := by
    have hHloc : LocallyIntegrableOn (H i) V volume := (hlineG i).locallyIntegrableOn_deriv
    have hHint : Integrable (fun x => φ x * H i x) volume :=
      hHloc.integrable_smul_left_of_hasCompactSupport hφ.1.continuous hφ.2 hφV
    have hHintV := hHint.mono_measure (μ := volume.restrict V) (ν := volume)
      Measure.restrict_le_self
    refine hHintV.congr ?_
    filter_upwards with x
    ring
  have hfirst (i : Fin d) :
      ∫ x in V, lineDeriv ℝ (ψ i) x (cuspWeakBarrierMomentumDirection i) * B x ∂volume =
        -∫ x in V, (ψ i) x * G x i ∂volume := by
    simpa [G] using cuspWeakBarrierWeakLineSetIntegral hV
      (cuspWeakBarrierMomentumDirection i) (hlineB i) (ψ i) (hψtest i) (hψsupport i)
  have hsecond (i : Fin d) :
      ∫ x in V, (ψ i) x * G x i ∂volume =
        -∫ x in V, φ x * H i x ∂volume := by
    have hpair := cuspWeakBarrierWeakLineSetIntegral hV
      (cuspWeakBarrierMomentumDirection i) (hlineG i) φ hφ hφV
    calc
      ∫ x in V, (ψ i) x * G x i ∂volume =
          ∫ x in V, lineDeriv ℝ φ x (cuspWeakBarrierMomentumDirection i) * G x i ∂volume := by
        apply setIntegral_congr_fun hV.measurableSet
        intro x hx
        change GKEK.gradP (fun z => φ z.2) (0, x) i * G x i = _
        rw [← cuspWeakBarrierTestPLineDerivative φ hφ.1 i x]
      _ = -∫ x in V, φ x * H i x ∂volume := by
        simpa [H, G] using hpair
  have hterm (i : Fin d) :
      ∫ x in V, lineDeriv ℝ (ψ i) x (cuspWeakBarrierMomentumDirection i) * B x ∂volume =
        ∫ x in V, H i x * φ x ∂volume := by
    calc
      _ = -∫ x in V, (ψ i) x * G x i ∂volume := hfirst i
      _ = -(-∫ x in V, φ x * H i x ∂volume) := by rw [hsecond i]
      _ = ∫ x in V, H i x * φ x ∂volume := by
        rw [neg_neg]
        apply setIntegral_congr_fun hV.measurableSet
        intro x hx
        ring
  have hleftSum :
      ∫ x in V, B x * GKEK.lapP (fun w => φ w.2) (0, x) ∂volume =
        ∑ i : Fin d, ∫ x in V,
          lineDeriv ℝ (ψ i) x (cuspWeakBarrierMomentumDirection i) * B x ∂volume := by
    calc
      _ = ∫ x, ∑ i : Fin d,
          (lineDeriv ℝ (ψ i) x (cuspWeakBarrierMomentumDirection i) * B x)
          ∂(volume.restrict V) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [cuspWeakBarrierTestLapPLineDerivatives φ hφ.1 x]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ∑ i : Fin d, ∫ x,
          lineDeriv ℝ (ψ i) x (cuspWeakBarrierMomentumDirection i) * B x
          ∂(volume.restrict V) := by
        rw [integral_finsetSum Finset.univ (by
          intro i hi
          exact hleftIntegrable i)]
  have hrightSum :
      ∫ x in V, (∑ i : Fin d, H i x) * φ x ∂volume =
        ∑ i : Fin d, ∫ x in V, H i x * φ x ∂volume := by
    calc
      _ = ∫ x, ∑ i : Fin d, (H i x * φ x) ∂(volume.restrict V) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [Finset.sum_mul]
      _ = ∑ i : Fin d, ∫ x, H i x * φ x ∂(volume.restrict V) := by
        rw [integral_finsetSum Finset.univ (by
          intro i hi
          exact hrightIntegrable i)]
  calc
    ∫ x in V, B x * GKEK.lapP (fun w => φ w.2) (0, x) ∂volume =
        ∑ i : Fin d, ∫ x in V,
          lineDeriv ℝ (ψ i) x (cuspWeakBarrierMomentumDirection i) * B x ∂volume := hleftSum
    _ = ∑ i : Fin d, ∫ x in V, H i x * φ x ∂volume := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hterm i
    _ = ∫ x in V, (∑ i : Fin d, H i x) * φ x ∂volume := hrightSum.symm
    _ = ∫ x in V, GKEK.lapP (fun w => B w.2) (0, x) * φ x ∂volume := by
      apply setIntegral_congr_fun hV.measurableSet
      intro x hx
      change (∑ i : Fin d, H i x) * φ x =
        GKEK.lapP (fun w => B w.2) (0, x) * φ x
      rw [cuspWeakBarrierMomentumTrace hB₂ hx]

/-- Proves the weak comparison step in the proof of Proposition (sh:prop:branches): the frozen
momentum gradient is the weak momentum gradient, and the momentum Laplacian satisfies the
compact-test integration-by-parts identity. -/
theorem cuspWeakBarrierMomentumDiffusion {d : ℕ} {V : Set (Phase d)} (hV : IsOpen V)
    {B : Phase d → ℝ} (hB : LocallyLipschitzOn V B)
    (hB₂ : ∀ x ∈ V, ContDiff ℝ 2 (fun p : Pos d => B (Phase.mk x.q p)))
    (hG : LocallyLipschitzOn V (fun x => GKEK.gradP (fun w => B w.2) (0, x))) :
    GKEK.HasWeakMomentumGradientOn V B (fun x => GKEK.gradP (fun w => B w.2) (0, x)) ∧
      ∀ φ, GKEK.IsPhaseTest φ → tsupport φ ⊆ V →
        (∫ x in V, B x * GKEK.lapP (fun w => φ w.2) (0, x) ∂volume) =
          ∫ x in V, GKEK.lapP (fun w => B w.2) (0, x) * φ x ∂volume := by
  refine ⟨cuspWeakBarrierMomentumWeakGradient hV hB hG, ?_⟩
  intro φ hφ hφV
  exact cuspWeakBarrierDiffusionPairing hV hB hB₂ hG hφ hφV

end GKEK.Internal.Cusp

end
