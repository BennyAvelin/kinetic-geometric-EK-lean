/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcLemLionsExistenceWeightedSpace
public import GeometricKineticEK.Helper.Cauchy.LcThmLions
public import GeometricKineticEK.Helper.Cauchy.LcLemLionsExistenceExponentialShift
public import GeometricKineticEK.Helper.Cauchy.LcLemLionsExistenceVariationalBounds
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Whole-space weak existence for the kinetic Cauchy problem
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private def lionsExistenceTestSubmodule {d : ℕ} (T : ℝ) :
    Submodule ℝ (ℝ × GKEK.Phase d → ℝ) where
  carrier := {φ | GKEK.IsFiniteStripCauchyTest T φ}
  zero_mem' := by
    constructor
    · constructor
      · exact contDiff_const
      · exact HasCompactSupport.zero
    · simp
  add_mem' := by
    intro φ ψ hφ hψ
    constructor
    · constructor
      · exact hφ.1.1.add hψ.1.1
      · exact hφ.1.2.add hψ.1.2
    · apply Disjoint.mono_left (tsupport_add φ ψ)
      exact disjoint_union_left.mpr ⟨hφ.2, hψ.2⟩
  smul_mem' := by
    intro c φ hφ
    constructor
    · constructor
      · exact hφ.1.1.const_smul c
      · exact HasCompactSupport.smul_left hφ.1.2
    · change Disjoint (tsupport (fun z : ℝ × GKEK.Phase d => c * φ z)) _
      apply Disjoint.mono_left ?_ hφ.2
      exact tsupport_smul_subset_right (fun _ : ℝ × GKEK.Phase d => c) φ

private theorem lionsExistencePhaseMkSelf {d : ℕ} (z : GKEK.Phase d) :
    GKEK.Phase.mk z.q z.p = z := by
  apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
  apply Prod.ext <;>
    simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p, WithLp.equiv_apply,
      WithLp.ofLp_fst, WithLp.ofLp_snd]

private theorem lionsExistenceGradientCoord {d : ℕ} (f : GKEK.Pos d → ℝ)
    (x : GKEK.Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = gradient f x i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i 1) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = gradient f x i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem lionsExistenceGradPSmooth {d : ℕ}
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
  have hmomentum : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) :=
    hp.comp (by fun_prop)
  have hpair : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.2.q, zp.2)) := by
    have hleft : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.2.q) := hq.comp (by fun_prop)
    have hright : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.2) := by fun_prop
    exact hleft.prodMk hright
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk zp.1.2.q zp.2) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.1.2.q, zp.2))
    exact WithLp.contDiff_toLp.comp hpair
  have hslice : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.1, GKEK.Phase.mk zp.1.2.q zp.2)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hslice
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply hmomentum contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord : (fun z : ℝ × GKEK.Phase d =>
      fderiv ℝ (f z) z.2.p (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradP φ z i) := by
    funext z
    exact lionsExistenceGradientCoord (f z) z.2.p i
  rw [← hcoord]
  exact hpartial i

private theorem lionsExistenceGradPZero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradP φ z = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hcont : Continuous (fun p : GKEK.Pos d =>
      (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact (WithLp.contDiff_toLp (𝕜 := ℝ) (n := ∞)).comp
        (contDiff_const.prodMk contDiff_id)
    exact (contDiff_const.prodMk hphase).continuous
  have hslice : z.2.p ∉ tsupport f := by
    intro hp
    have hpre := tsupport_comp_subset_preimage
      (f := fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) φ hcont hp
    exact hz (by simpa [f, lionsExistencePhaseMkSelf z.2] using hpre)
  have hfd : fderiv ℝ f z.2.p = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change gradient f z.2.p = 0
  simp [gradient, hfd]

private theorem lionsExistenceGradPCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (GKEK.gradP φ) := by
  have hsupport : tsupport (GKEK.gradP φ) ⊆ tsupport φ := by
    change closure (Function.support (GKEK.gradP φ)) ⊆ tsupport φ
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hzero := lionsExistenceGradPZero φ z hnot
    have hne : GKEK.gradP φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact hφ.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradP φ)) hsupport

set_option linter.style.haveILetI false in
private theorem lionsExistenceTestMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    MemLp φ 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      MemLp (GKEK.gradP φ) 2
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      MemLp (fun x => φ (0, x)) 2 (GKEK.gibbs U ε) := by
  have hU : Continuous U := hLip.continuous
  have hham : Continuous (GKEK.ham U) := by
    have hq : Continuous (fun x : GKEK.Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : GKEK.Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (GKEK.Pos d × GKEK.Pos d) =>
        (WithLp.ofLp x).2)
      fun_prop
    unfold GKEK.ham
    fun_prop
  have hρ : Continuous (GKEK.gibbsDensity U ε) :=
    Real.continuous_exp.comp (hham.neg.div_const ε)
  letI lionsExistenceGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity fun x =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x))
    exact IsLocallyFiniteMeasure.withDensity_ofReal hρ
  letI lionsExistenceTimeLocallyFinite :
      IsLocallyFiniteMeasure (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsExistenceStripLocallyFinite :
      IsLocallyFiniteMeasure
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) := by infer_instance
  have hgradCont : Continuous (GKEK.gradP φ) :=
    (lionsExistenceGradPSmooth φ hφ.1.1).continuous
  have hgradCompact : HasCompactSupport (GKEK.gradP φ) :=
    lionsExistenceGradPCompact φ hφ.1.2
  have htraceCont : Continuous (fun x : GKEK.Phase d => φ (0, x)) :=
    hφ.1.1.continuous.comp (continuous_const.prodMk continuous_id)
  have htraceCompact : HasCompactSupport (fun x : GKEK.Phase d => φ (0, x)) := by
    apply HasCompactSupport.of_support_subset_isCompact (hφ.1.2.image continuous_snd)
    intro x hx
    have hxφ : φ (0, x) ≠ 0 := by simpa [Function.mem_support] using hx
    exact ⟨(0, x), subset_tsupport φ (by simpa [Function.mem_support] using hxφ), rfl⟩
  exact ⟨hφ.1.1.continuous.memLp_of_hasCompactSupport hφ.1.2,
    hgradCont.memLp_of_hasCompactSupport hgradCompact,
    htraceCont.memLp_of_hasCompactSupport htraceCompact⟩

/-- The smooth tests in the Lions construction, their momentum gradients, and their initial traces
lie in the weighted `L²` spaces used in the variational argument (the whole-space weak existence
theorem in L²). -/
theorem lionsExistenceTestIntegrability {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    MemLp φ 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      MemLp (GKEK.gradP φ) 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) ∧
      MemLp (fun x => φ (0, x)) 2 (GKEK.gibbs U ε) :=
  lionsExistenceTestMemLp U ε T hLip φ hφ

private theorem lionsExistenceTestLocalSobolevData {d : ℕ}
    (T : ℝ) (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    AEStronglyMeasurable (GKEK.gradP φ)
        (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))) ∧
      GKEK.LocallyMemLpOn volume
        (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) φ ∧
      GKEK.LocallyMemLpOn volume
        (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) (GKEK.gradP φ) := by
  have hφsmooth : ContDiff ℝ ∞ φ := hφ.1.1
  have hφcompact : HasCompactSupport φ := hφ.1.2
  have hgradCont : Continuous (GKEK.gradP φ) :=
    (lionsExistenceGradPSmooth φ hφsmooth).continuous
  have hgradCompact : HasCompactSupport (GKEK.gradP φ) :=
    lionsExistenceGradPCompact φ hφcompact
  have hφmem : MemLp φ 2 volume := hφsmooth.continuous.memLp_of_hasCompactSupport hφcompact
  have hgradMem : MemLp (GKEK.gradP φ) 2 volume :=
    hgradCont.memLp_of_hasCompactSupport hgradCompact
  refine ⟨hgradCont.aestronglyMeasurable, ?_, ?_⟩
  · intro K hK hKD
    exact hφmem.mono_measure Measure.restrict_le_self
  · intro K hK hKD
    exact hgradMem.mono_measure Measure.restrict_le_self

private def lionsExistenceMomentumDirection {d : ℕ} (i : Fin d) : GKEK.Phase d :=
  GKEK.Phase.mk 0 (EuclideanSpace.single i 1)

private theorem lionsExistenceGradPCoordEqFDeriv {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (t : ℝ) (x : GKEK.Phase d) (i : Fin d) :
    GKEK.gradP φ (t, x) i =
      fderiv ℝ (fun y : GKEK.Phase d => φ (t, y)) x
        (lionsExistenceMomentumDirection i) := by
  let e : GKEK.Pos d := EuclideanSpace.single i 1
  let pslice : GKEK.Pos d → ℝ := fun p => φ (t, GKEK.Phase.mk x.q p)
  have hslice : ContDiff ℝ 1 pslice := by
    let L : GKEK.Pos d →ₗ[ℝ] GKEK.Phase d :=
      (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).symm.toLinearMap.comp
        (LinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))
    let f : GKEK.Pos d → GKEK.Phase d := fun p => GKEK.Phase.mk x.q p
    have hmap (p : GKEK.Pos d) : f p = L p + f 0 := by
      change WithLp.toLp 2 (x.q, p) =
        WithLp.toLp 2 (0, p) + WithLp.toLp 2 (x.q, 0)
      rw [← WithLp.toLp_add]
      congr 1
      ext <;> simp
    let A : GKEK.Pos d →ᵃ[ℝ] GKEK.Phase d := AffineMap.mk' f L 0 (by
      intro p
      simpa using hmap p)
    have hAc : ContDiff ℝ 1 (A : GKEK.Pos d → GKEK.Phase d) :=
      (⟨A, A.continuous_of_finiteDimensional⟩ :
        GKEK.Pos d →ᴬ[ℝ] GKEK.Phase d).contDiff
    simpa [Function.comp_def, A, f, pslice] using
      hφ.comp (contDiff_const.prodMk hAc)
  have hsliceDiff : DifferentiableAt ℝ pslice x.p :=
    (hslice.differentiable (by norm_num)).differentiableAt
  let ψ : GKEK.Phase d → ℝ := fun y => φ (t, y)
  have hψ : ContDiff ℝ 1 ψ := by
    have hmap : ContDiff ℝ 1 (fun y : GKEK.Phase d => (t, y)) :=
      contDiff_const.prodMk contDiff_id
    exact hφ.comp hmap
  have hψDiff : DifferentiableAt ℝ ψ x :=
    (hψ.differentiable (by norm_num)).differentiableAt
  have hcoord : HasDerivAt (fun s : ℝ => pslice (x.p + s • e))
      (fderiv ℝ pslice x.p e) 0 := by
    have hline : HasDerivAt (fun s : ℝ => x.p + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x.p
    have hsliceAt : HasFDerivAt pslice (fderiv ℝ pslice x.p)
        (x.p + (0 : ℝ) • e) := by simpa using hsliceDiff.hasFDerivAt
    simpa [Function.comp_def] using hsliceAt.comp_hasDerivAt 0 hline
  have hphaseLine : HasDerivAt
      (fun s : ℝ => ψ (x + s • lionsExistenceMomentumDirection i))
      (fderiv ℝ ψ x (lionsExistenceMomentumDirection i)) 0 :=
    hψDiff.hasFDerivAt.hasLineDerivAt (lionsExistenceMomentumDirection i)
  have hphaseCoord (s : ℝ) :
      GKEK.Phase.mk x.q (x.p + s • e) =
        x + s • lionsExistenceMomentumDirection i := by
    apply WithLp.ofLp_injective (p := (2 : ℝ≥0∞))
    apply Prod.ext <;>
      simp [lionsExistenceMomentumDirection, GKEK.Phase.mk,
        GKEK.Phase.q, GKEK.Phase.p, WithLp.ofLp_add, WithLp.ofLp_smul, e]
  have hfun : (fun s : ℝ => pslice (x.p + s • e)) =
      (fun s => ψ (x + s • lionsExistenceMomentumDirection i)) := by
    funext s
    exact congrArg φ (congrArg (Prod.mk t) (hphaseCoord s))
  change (gradient pslice x.p).ofLp i = _
  calc
    (gradient pslice x.p).ofLp i = fderiv ℝ pslice x.p e :=
      (lionsExistenceGradientCoord pslice x.p i).symm
    _ = deriv (fun s : ℝ => pslice (x.p + s • e)) 0 := hcoord.deriv.symm
    _ = deriv (fun s : ℝ => ψ (x + s • lionsExistenceMomentumDirection i)) 0 := by
      rw [hfun]
    _ = fderiv ℝ ψ x (lionsExistenceMomentumDirection i) := hphaseLine.deriv

private theorem lionsExistenceSliceCompactSupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (fun x : GKEK.Phase d => φ (t, x)) := by
  have hK : IsCompact (tsupport φ) := by simpa [HasCompactSupport] using hφ
  apply HasCompactSupport.of_support_subset_isCompact (hK.image continuous_snd)
  intro x hx
  have hne : φ (t, x) ≠ 0 := by simpa [Function.mem_support] using hx
  exact ⟨(t, x), subset_tsupport φ (by simpa [Function.mem_support] using hne), rfl⟩

private theorem lionsExistenceFDerivApplyContinuous {d : ℕ}
    (f : GKEK.Phase d → ℝ) (hf : ContDiff ℝ 1 f) (v : GKEK.Phase d) :
    Continuous (fun x => fderiv ℝ f x v) := by
  have hF : ContDiff ℝ 0 (fun y : GKEK.Phase d × GKEK.Phase d =>
      fderiv ℝ f y.1 y.2) := hf.contDiff_fderiv_apply (m := 0) (by norm_num)
  have hmap : ContDiff ℝ 0 (fun x : GKEK.Phase d => (x, v)) := by fun_prop
  have hcomp : ContDiff ℝ 0 (fun x : GKEK.Phase d => fderiv ℝ f x v) := by
    simpa [Function.comp_def] using hF.comp hmap
  exact hcomp.continuous

private theorem lionsExistencePartialCoord {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (t : ℝ) (x : GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial φ i (t, x) = (GKEK.gradP φ (t, x)).ofLp i := by
  exact lionsExistenceGradientCoord
    (f := fun p => φ (t, GKEK.Phase.mk x.q p)) x.p i

private theorem lionsExistencePartialAsDirection {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ 1 φ)
    (t : ℝ) (x : GKEK.Phase d) (i : Fin d) :
    GKEK.spacetimeMomentumPartial φ i (t, x) =
      fderiv ℝ (fun y : GKEK.Phase d => φ (t, y)) x
        (lionsExistenceMomentumDirection i) := by
  calc
    GKEK.spacetimeMomentumPartial φ i (t, x) = (GKEK.gradP φ (t, x)).ofLp i :=
      lionsExistencePartialCoord φ t x i
    _ = fderiv ℝ (fun y : GKEK.Phase d => φ (t, y)) x
        (lionsExistenceMomentumDirection i) :=
      lionsExistenceGradPCoordEqFDeriv φ hφ t x i

private theorem lionsExistencePartialZeroOutsideTsupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) (i : Fin d)
    (hz : z ∉ tsupport φ) : GKEK.spacetimeMomentumPartial φ i z = 0 := by
  rw [lionsExistencePartialCoord]
  simp [lionsExistenceGradPZero φ z hz]

private theorem lionsExistenceSmoothIBP {d : ℕ}
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ)
    (hφc : HasCompactSupport φ) (hψc : HasCompactSupport ψ) (i : Fin d) :
    ∫ z, φ z * GKEK.spacetimeMomentumPartial ψ i z ∂volume =
      -∫ z, GKEK.spacetimeMomentumPartial φ i z * ψ z ∂volume := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hφCont := hφ1.continuous
  have hψCont := hψ1.continuous
  have hφpartCont : Continuous (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    have hgrad := (lionsExistenceGradPSmooth φ hφ).continuous
    have hcoord : Continuous (fun v : GKEK.Pos d => v i) := by fun_prop
    have hC : Continuous (fun z : ℝ × GKEK.Phase d => (GKEK.gradP φ z) i) :=
      hcoord.comp hgrad
    exact hC.congr (fun z => (lionsExistencePartialCoord φ z.1 z.2 i).symm)
  have hψpartCont : Continuous (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
    have hgrad := (lionsExistenceGradPSmooth ψ hψ).continuous
    have hcoord : Continuous (fun v : GKEK.Pos d => v i) := by fun_prop
    have hC : Continuous (fun z : ℝ × GKEK.Phase d => (GKEK.gradP ψ z) i) :=
      hcoord.comp hgrad
    exact hC.congr (fun z => (lionsExistencePartialCoord ψ z.1 z.2 i).symm)
  have hφpartc : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial φ i z) := by
    have hg := lionsExistenceGradPCompact φ hφc
    have hK : IsCompact (tsupport (GKEK.gradP φ)) := by
      simpa [HasCompactSupport] using hg
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro z hz
    have hz' : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    have hne : GKEK.gradP φ z ≠ 0 := by
      intro hz0
      have hcoord0 : (GKEK.gradP φ z).ofLp i = 0 := by rw [hz0]; simp
      have hcoord := lionsExistencePartialCoord φ z.1 z.2 i
      have hpart0 : GKEK.spacetimeMomentumPartial φ i z = 0 := by
        rw [hcoord]
        exact hcoord0
      exact hz' hpart0
    exact subset_tsupport _ (by simpa [Function.mem_support] using hne)
  have hψpartc : HasCompactSupport (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
    have hg := lionsExistenceGradPCompact ψ hψc
    have hK : IsCompact (tsupport (GKEK.gradP ψ)) := by
      simpa [HasCompactSupport] using hg
    apply HasCompactSupport.of_support_subset_isCompact hK
    intro z hz
    have hz' : GKEK.spacetimeMomentumPartial ψ i z ≠ 0 := by
      simpa [Function.mem_support] using hz
    have hne : GKEK.gradP ψ z ≠ 0 := by
      intro hz0
      have hcoord0 : (GKEK.gradP ψ z).ofLp i = 0 := by rw [hz0]; simp
      have hcoord := lionsExistencePartialCoord ψ z.1 z.2 i
      have hpart0 : GKEK.spacetimeMomentumPartial ψ i z = 0 := by
        rw [hcoord]
        exact hcoord0
      exact hz' hpart0
    exact subset_tsupport _ (by simpa [Function.mem_support] using hne)
  have hleft : Integrable
      (fun z : ℝ × GKEK.Phase d => φ z * GKEK.spacetimeMomentumPartial ψ i z) volume :=
    (hφCont.mul hψpartCont).integrable_of_hasCompactSupport hψpartc.mul_left
  have hright : Integrable
      (fun z : ℝ × GKEK.Phase d => GKEK.spacetimeMomentumPartial φ i z * ψ z) volume :=
    (hφpartCont.mul hψCont).integrable_of_hasCompactSupport hφpartc.mul_right
  rw [Measure.volume_eq_prod ℝ (GKEK.Phase d)] at hleft hright ⊢
  have hleftF := integral_prod
    (fun z : ℝ × GKEK.Phase d => φ z * GKEK.spacetimeMomentumPartial ψ i z) hleft
  have hrightF := integral_prod
    (fun z : ℝ × GKEK.Phase d => GKEK.spacetimeMomentumPartial φ i z * ψ z) hright
  have hslice (t : ℝ) :
      ∫ x : GKEK.Phase d, φ (t, x) * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume =
        -∫ x : GKEK.Phase d,
          GKEK.spacetimeMomentumPartial φ i (t, x) * ψ (t, x) ∂volume := by
    let f : GKEK.Phase d → ℝ := fun x => φ (t, x)
    let g : GKEK.Phase d → ℝ := fun x => ψ (t, x)
    let v := lionsExistenceMomentumDirection i
    have hf : ContDiff ℝ 1 f := by
      exact hφ1.comp (contDiff_const.prodMk contDiff_id)
    have hg : ContDiff ℝ 1 g := by
      exact hψ1.comp (contDiff_const.prodMk contDiff_id)
    have hfc : HasCompactSupport f := lionsExistenceSliceCompactSupport φ hφc t
    have hgc : HasCompactSupport g := lionsExistenceSliceCompactSupport ψ hψc t
    have hfcont : Continuous (fun x => fderiv ℝ f x v) :=
      lionsExistenceFDerivApplyContinuous f hf v
    have hgcont : Continuous (fun x => fderiv ℝ g x v) :=
      lionsExistenceFDerivApplyContinuous g hg v
    have hfc' : HasCompactSupport (fun x => fderiv ℝ f x v) :=
      HasCompactSupport.fderiv_apply (𝕜 := ℝ) hfc v
    have hgc' : HasCompactSupport (fun x => fderiv ℝ g x v) :=
      HasCompactSupport.fderiv_apply (𝕜 := ℝ) hgc v
    have h1 : Integrable (fun x => fderiv ℝ f x v * g x) volume :=
      (hfcont.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    have h2 : Integrable (fun x => f x * fderiv ℝ g x v) volume :=
      (hf.continuous.mul hgcont).integrable_of_hasCompactSupport hgc'.mul_left
    have h3 : Integrable (fun x => f x * g x) volume :=
      (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hgc.mul_left
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun _ _ => (hf.differentiable (by norm_num)).differentiableAt)
      (fun _ _ => (hg.differentiable (by norm_num)).differentiableAt)
    have hψpart (x : GKEK.Phase d) :
        GKEK.spacetimeMomentumPartial ψ i (t, x) = fderiv ℝ g x v := by
      exact lionsExistencePartialAsDirection ψ hψ1 t x i
    have hφpart (x : GKEK.Phase d) :
        GKEK.spacetimeMomentumPartial φ i (t, x) = fderiv ℝ f x v := by
      exact lionsExistencePartialAsDirection φ hφ1 t x i
    have hleftEq : (fun x => f x * GKEK.spacetimeMomentumPartial ψ i (t, x)) =
        fun x => f x * fderiv ℝ g x v := by funext x; exact congrArg (fun y => f x * y) (hψpart x)
    have hrightEq : (fun x => GKEK.spacetimeMomentumPartial φ i (t, x) * g x) =
        fun x => fderiv ℝ f x v * g x := by funext x; exact congrArg (fun y => y * g x) (hφpart x)
    change ∫ x, f x * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume =
      -∫ x, GKEK.spacetimeMomentumPartial φ i (t, x) * g x ∂volume
    rw [hleftEq, hrightEq]
    exact hparts
  calc
    (∫ z, φ z * GKEK.spacetimeMomentumPartial ψ i z ∂(volume.prod volume)) =
      ∫ t, ∫ x : GKEK.Phase d,
        φ (t, x) * GKEK.spacetimeMomentumPartial ψ i (t, x) ∂volume ∂volume := hleftF
    _ = ∫ t, -(∫ x : GKEK.Phase d,
        GKEK.spacetimeMomentumPartial φ i (t, x) * ψ (t, x) ∂volume) ∂volume :=
      integral_congr_ae (ae_of_all _ hslice)
    _ = -∫ t, ∫ x : GKEK.Phase d,
        GKEK.spacetimeMomentumPartial φ i (t, x) * ψ (t, x) ∂volume ∂volume := by
      rw [integral_neg]
    _ = -∫ z, GKEK.spacetimeMomentumPartial φ i z * ψ z ∂(volume.prod volume) := by
      rw [← hrightF]

private theorem lionsExistenceIntegralOn_eq_integral {d : ℕ}
    (D : Set (ℝ × GKEK.Phase d)) (F : ℝ × GKEK.Phase d → ℝ)
    (hD : MeasurableSet D) (hzero : ∀ z, z ∉ D → F z = 0) :
    ∫ z in D, F z ∂volume = ∫ z, F z ∂volume := by
  rw [← integral_indicator hD]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ D
  · simp [Set.indicator_of_mem, hz]
  · simp [Set.indicator_of_notMem, hz, hzero z hz]

/-- A smooth compactly supported finite-strip test has its classical momentum gradient as its weak
gradient on the open strip (the whole-space weak existence theorem in L² ). -/
theorem lionsExistenceSmoothTestWeakGradient {d : ℕ} (T : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    GKEK.HasWeakMomentumGradientSpacetimeOn
      (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) φ (GKEK.gradP φ) := by
  let D : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  have hDopen : IsOpen D := by
    dsimp [D]
    exact isOpen_Ioo.prod isOpen_univ
  have hDmeas : MeasurableSet D := hDopen.measurableSet
  have hlocal := lionsExistenceTestLocalSobolevData T φ hφ
  refine ⟨hDopen, hlocal.1, hlocal.2.1, hlocal.2.2, ?_⟩
  intro χ hχ hχD i
  have hglobal := lionsExistenceSmoothIBP φ χ hφ.1.1 hχ.1 hφ.1.2 hχ.2 i
  have hleftzero (z : ℝ × GKEK.Phase d) (hz : z ∉ D) :
      φ z * GKEK.spacetimeMomentumPartial χ i z = 0 := by
    have hzχ : z ∉ tsupport χ := fun h => hz (hχD h)
    rw [lionsExistencePartialZeroOutsideTsupport χ z i hzχ]
    ring
  have hrightzero (z : ℝ × GKEK.Phase d) (hz : z ∉ D) :
      GKEK.spacetimeMomentumPartial φ i z * χ z = 0 := by
    have hχzero : χ z = 0 := by
      by_contra hne
      have hχsupport : z ∈ tsupport χ :=
        subset_tsupport χ (by simpa [Function.mem_support] using hne)
      exact hz (hχD hχsupport)
    rw [hχzero]
    ring
  have hleft := lionsExistenceIntegralOn_eq_integral D
    (fun z => φ z * GKEK.spacetimeMomentumPartial χ i z) hDmeas hleftzero
  have hright := lionsExistenceIntegralOn_eq_integral D
    (fun z => GKEK.spacetimeMomentumPartial φ i z * χ z) hDmeas hrightzero
  change ∫ z in D, φ z * GKEK.spacetimeMomentumPartial χ i z ∂volume =
    -∫ z in D, (GKEK.gradP φ z).ofLp i * χ z ∂volume
  calc
    ∫ z in D, φ z * GKEK.spacetimeMomentumPartial χ i z ∂volume =
        ∫ z, φ z * GKEK.spacetimeMomentumPartial χ i z ∂volume := hleft
    _ = -∫ z, GKEK.spacetimeMomentumPartial φ i z * χ z ∂volume := hglobal
    _ = -∫ z in D, GKEK.spacetimeMomentumPartial φ i z * χ z ∂volume := by
      rw [← hright]
    _ = -∫ z in D, (GKEK.gradP φ z).ofLp i * χ z ∂volume := by
      have heq : ∀ z, GKEK.spacetimeMomentumPartial φ i z = (GKEK.gradP φ z).ofLp i :=
        fun z => lionsExistencePartialCoord φ z.1 z.2 i
      congr 1
      apply integral_congr_ae
      filter_upwards [] with z
      rw [← heq z]

private theorem lionsExistenceGradPAdd {d : ℕ}
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    GKEK.gradP (φ + ψ) = GKEK.gradP φ + GKEK.gradP ψ := by
  funext z
  ext i
  change (gradient (fun p => (φ + ψ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i =
    (gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i +
      (gradient (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i
  have hφcoord := lionsExistenceGradientCoord
    (f := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  have hψcoord := lionsExistenceGradientCoord
    (f := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  have hsumcoord := lionsExistenceGradientCoord
    (f := fun p => (φ + ψ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  have hφslice : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hmap : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      contDiff_const.prodMk hphase
    exact (hφ.comp hmap).contDiffAt.differentiableAt (by norm_num)
  have hψslice : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hmap : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      contDiff_const.prodMk hphase
    exact (hψ.comp hmap).contDiffAt.differentiableAt (by norm_num)
  have hsumfun : (fun p : GKEK.Pos d => (φ + ψ) (z.1, GKEK.Phase.mk z.2.q p)) =
      (fun p => φ (z.1, GKEK.Phase.mk z.2.q p) + ψ (z.1, GKEK.Phase.mk z.2.q p)) := by
    funext p
    rfl
  calc
    (gradient (fun p => (φ + ψ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i =
        (fderiv ℝ (fun p => (φ + ψ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := hsumcoord.symm
    _ = (fderiv ℝ (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) +
        (fderiv ℝ (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
      rw [hsumfun]
      change fderiv ℝ
          ((fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) +
            fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p (EuclideanSpace.single i 1) = _
      rw [fderiv_add hφslice hψslice]
      simp
    _ = (gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i +
        (gradient (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i := by
      rw [hφcoord, hψcoord]
    _ = (gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p +
        gradient (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i := by simp

private theorem lionsExistenceGradPSmul {d : ℕ}
    (c : ℝ) (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    GKEK.gradP (c • φ) = c • GKEK.gradP φ := by
  funext z
  ext i
  change (gradient (fun p => (c • φ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i =
    (c • gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i
  have hφcoord := lionsExistenceGradientCoord
    (f := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  have hsmulcoord := lionsExistenceGradientCoord
    (f := fun p => (c • φ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p i
  have hφslice : DifferentiableAt ℝ
      (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p : GKEK.Pos d => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    have hmap : ContDiff ℝ ∞
        (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) :=
      contDiff_const.prodMk hphase
    exact (hφ.comp hmap).contDiffAt.differentiableAt (by norm_num)
  have hsmulfun : (fun p : GKEK.Pos d => (c • φ) (z.1, GKEK.Phase.mk z.2.q p)) =
      c • (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) := by
    funext p
    rfl
  calc
    (gradient (fun p => (c • φ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i =
        (fderiv ℝ (fun p => (c • φ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := hsmulcoord.symm
    _ = c * (fderiv ℝ (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p)
          (EuclideanSpace.single i 1) := by
      rw [hsmulfun, fderiv_const_smul hφslice c]
      simp
    _ = c * (gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i := by
      rw [hφcoord]
    _ = (c • gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p).ofLp i := by simp

private theorem lionsExistenceTestSubtypeProperty {d : ℕ} (T : ℝ)
    (φ : ↥(lionsExistenceTestSubmodule (d := d) T)) :
    GKEK.IsFiniteStripCauchyTest T φ.1 := by
  have h := φ.2
  change φ.1 ∈ {ψ | GKEK.IsFiniteStripCauchyTest T ψ} at h
  simpa only [Set.mem_ofPred_eq] using h

private noncomputable def lionsExistenceTestFunctionLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    ↥(lionsExistenceTestSubmodule (d := d) T) →ₗ[ℝ]
      Lp ℝ 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) where
  toFun φ := (lionsExistenceTestMemLp U ε T hLip φ.1
    (lionsExistenceTestSubtypeProperty T φ)).1.toLp φ.1
  map_add' φ ψ := by
    have hφ := lionsExistenceTestMemLp U ε T hLip φ.1
      (lionsExistenceTestSubtypeProperty T φ)
    have hψ := lionsExistenceTestMemLp U ε T hLip ψ.1
      (lionsExistenceTestSubtypeProperty T ψ)
    simpa only [Submodule.coe_add, Pi.add_apply] using hφ.1.toLp_add hψ.1
  map_smul' c φ := by
    have hφ := lionsExistenceTestMemLp U ε T hLip φ.1
      (lionsExistenceTestSubtypeProperty T φ)
    simpa only [Submodule.coe_smul, Pi.smul_apply, RingHom.id_apply] using
      hφ.1.toLp_const_smul c

private noncomputable def lionsExistenceTestGradientLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    ↥(lionsExistenceTestSubmodule (d := d) T) →ₗ[ℝ]
      Lp (GKEK.Pos d) 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) where
  toFun φ := (lionsExistenceTestMemLp U ε T hLip φ.1
    (lionsExistenceTestSubtypeProperty T φ)).2.1.toLp
    (GKEK.gradP φ.1)
  map_add' φ ψ := by
    have hφ := lionsExistenceTestMemLp U ε T hLip φ.1
      (lionsExistenceTestSubtypeProperty T φ)
    have hψ := lionsExistenceTestMemLp U ε T hLip ψ.1
      (lionsExistenceTestSubtypeProperty T ψ)
    have hsum := lionsExistenceTestMemLp U ε T hLip (φ + ψ).1
      (lionsExistenceTestSubtypeProperty T (φ + ψ))
    have hgrad := lionsExistenceGradPAdd φ.1 ψ.1
      (lionsExistenceTestSubtypeProperty T φ).1.1
      (lionsExistenceTestSubtypeProperty T ψ).1.1
    calc
      (hsum.2.1.toLp (GKEK.gradP (φ + ψ).1)) =
          (hφ.2.1.add hψ.2.1).toLp (GKEK.gradP φ.1 + GKEK.gradP ψ.1) := by
        apply (MemLp.toLp_eq_toLp_iff hsum.2.1 (hφ.2.1.add hψ.2.1)).2
        filter_upwards [] with z
        simpa only [Submodule.coe_add] using congrFun hgrad z
      _ = (hφ.2.1.toLp (GKEK.gradP φ.1)) +
          (hψ.2.1.toLp (GKEK.gradP ψ.1)) := hφ.2.1.toLp_add hψ.2.1
  map_smul' c φ := by
    have hφ := lionsExistenceTestMemLp U ε T hLip φ.1
      (lionsExistenceTestSubtypeProperty T φ)
    have hsmul := lionsExistenceTestMemLp U ε T hLip (c • φ).1
      (lionsExistenceTestSubtypeProperty T (c • φ))
    have hgrad := lionsExistenceGradPSmul c φ.1
      (lionsExistenceTestSubtypeProperty T φ).1.1
    calc
      (hsmul.2.1.toLp (GKEK.gradP (c • φ).1)) =
          (hφ.2.1.const_smul c).toLp (c • GKEK.gradP φ.1) := by
        apply (MemLp.toLp_eq_toLp_iff hsmul.2.1 (hφ.2.1.const_smul c)).2
        filter_upwards [] with z
        simpa only [Submodule.coe_smul] using congrFun hgrad z
      _ = c • (hφ.2.1.toLp (GKEK.gradP φ.1)) := hφ.2.1.toLp_const_smul c

private noncomputable def lionsExistenceTestTraceLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    ↥(lionsExistenceTestSubmodule (d := d) T) →ₗ[ℝ] Lp ℝ 2 (GKEK.gibbs U ε) where
  toFun φ := (lionsExistenceTestMemLp U ε T hLip φ.1
    (lionsExistenceTestSubtypeProperty T φ)).2.2.toLp
    (fun x => φ.1 (0, x))
  map_add' φ ψ := by
    have hφ := lionsExistenceTestMemLp U ε T hLip φ.1
      (lionsExistenceTestSubtypeProperty T φ)
    have hψ := lionsExistenceTestMemLp U ε T hLip ψ.1
      (lionsExistenceTestSubtypeProperty T ψ)
    change (hφ.2.2.add hψ.2.2).toLp
        (fun x => φ.1 (0, x) + ψ.1 (0, x)) = _
    exact hφ.2.2.toLp_add hψ.2.2
  map_smul' c φ := by
    have hφ := lionsExistenceTestMemLp U ε T hLip φ.1
      (lionsExistenceTestSubtypeProperty T φ)
    change (hφ.2.2.const_smul c).toLp
        (c • fun x => φ.1 (0, x)) = _
    exact hφ.2.2.toLp_const_smul c

private abbrev lionsExistenceStripMeasure {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) :=
  (volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)

private abbrev lionsExistencePairLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) :=
  WithLp 2
    (Lp ℝ 2 (lionsExistenceStripMeasure U ε T) ×
      Lp (GKEK.Pos d) 2 (lionsExistenceStripMeasure U ε T))

private abbrev lionsExistenceEnergyLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) :=
  WithLp 2 (lionsExistencePairLp U ε T × Lp ℝ 2 (GKEK.gibbs U ε))

private noncomputable def lionsExistenceTestEnergyEmbedding {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    ↥(lionsExistenceTestSubmodule (d := d) T) →ₗ[ℝ]
      lionsExistenceEnergyLp U ε T where
  toFun φ := WithLp.toLp 2 (
    WithLp.toLp 2
      (lionsExistenceTestFunctionLp U ε T hLip φ,
        lionsExistenceTestGradientLp U ε T hLip φ),
    lionsExistenceTestTraceLp U ε T hLip φ)
  map_add' φ ψ := by
    rw [(lionsExistenceTestFunctionLp U ε T hLip).map_add,
      (lionsExistenceTestGradientLp U ε T hLip).map_add,
      (lionsExistenceTestTraceLp U ε T hLip).map_add]
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · apply (WithLp.equiv 2 _).injective
      exact Prod.ext rfl rfl
    · rfl
  map_smul' c φ := by
    rw [(lionsExistenceTestFunctionLp U ε T hLip).map_smul,
      (lionsExistenceTestGradientLp U ε T hLip).map_smul,
      (lionsExistenceTestTraceLp U ε T hLip).map_smul]
    apply (WithLp.equiv 2 _).injective
    apply Prod.ext
    · apply (WithLp.equiv 2 _).injective
      exact Prod.ext rfl rfl
    · rfl

private abbrev lionsExistencePhi {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :=
  (lionsExistenceTestEnergyEmbedding U ε T hLip).range

private noncomputable def lionsExistenceEnergyPairProjection {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) :
    lionsExistenceEnergyLp U ε T →ₗ[ℝ] lionsExistencePairLp U ε T :=
  LinearMap.fst ℝ _ _ ∘ₗ
    (WithLp.linearEquiv 2 ℝ (lionsExistencePairLp U ε T ×
      Lp ℝ 2 (GKEK.gibbs U ε))).toLinearMap

private theorem lionsExistenceEnergyPairProjectionNormLe {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (x : lionsExistenceEnergyLp U ε T) :
    ‖lionsExistenceEnergyPairProjection U ε T x‖ ≤ ‖x‖ := by
  let p := (WithLp.equiv 2 _ x).1
  let r := (WithLp.equiv 2 _ x).2
  have hsq : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by
    simpa [p, r, WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd] using
      (WithLp.prod_norm_sq_eq_of_L2 x)
  change ‖p‖ ≤ ‖x‖
  nlinarith [sq_nonneg ‖r‖, norm_nonneg p, norm_nonneg x]

private noncomputable def lionsExistencePairFunctionProjection {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) :
    lionsExistencePairLp U ε T →ₗ[ℝ]
      Lp ℝ 2 (lionsExistenceStripMeasure U ε T) :=
  LinearMap.fst ℝ _ _ ∘ₗ
    (WithLp.linearEquiv 2 ℝ
      (Lp ℝ 2 (lionsExistenceStripMeasure U ε T) ×
        Lp (GKEK.Pos d) 2 (lionsExistenceStripMeasure U ε T))).toLinearMap

private theorem lionsExistencePairFunctionProjectionNormLe {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (x : lionsExistencePairLp U ε T) :
    ‖lionsExistencePairFunctionProjection U ε T x‖ ≤ ‖x‖ := by
  let p := (WithLp.equiv 2 _ x).1
  let r := (WithLp.equiv 2 _ x).2
  have hsq : ‖x‖ ^ 2 = ‖p‖ ^ 2 + ‖r‖ ^ 2 := by
    simpa [p, r, WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd] using
      (WithLp.prod_norm_sq_eq_of_L2 x)
  change ‖p‖ ≤ ‖x‖
  nlinarith [sq_nonneg ‖r‖, norm_nonneg p, norm_nonneg x]

private theorem lionsExistenceEnergyPairMemGraph {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (H : Submodule ℝ (lionsExistencePairLp U ε T))
    (hchar : ∀ (a : Lp ℝ 2 (lionsExistenceStripMeasure U ε T))
        (b : Lp (GKEK.Pos d) 2 (lionsExistenceStripMeasure U ε T)),
      WithLp.toLp 2 (a, b) ∈ H ↔
        ∃ (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hu : MemLp u 2 (lionsExistenceStripMeasure U ε T))
            (hG : MemLp G 2 (lionsExistenceStripMeasure U ε T)),
          a = hu.toLp ∧ b = hG.toLp ∧
            GKEK.HasWeakMomentumGradientSpacetimeOn
              (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G)
    (φ : lionsExistencePhi U ε T hLip) :
    lionsExistenceEnergyPairProjection U ε T φ.1 ∈ H := by
  classical
  let ψ := Classical.choose φ.2
  have hψ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ = φ.1 :=
    Classical.choose_spec φ.2
  let hmem := lionsExistenceTestMemLp U ε T hLip ψ.1
    (lionsExistenceTestSubtypeProperty T ψ)
  let a := lionsExistenceTestFunctionLp U ε T hLip ψ
  let b := lionsExistenceTestGradientLp U ε T hLip ψ
  have hproj : lionsExistenceEnergyPairProjection U ε T φ.1 = WithLp.toLp 2 (a, b) := by
    rw [← hψ]
    rfl
  rw [hproj]
  apply (hchar a b).2
  refine ⟨ψ.1, GKEK.gradP ψ.1, hmem.1, hmem.2.1, ?_, ?_, ?_⟩
  · rfl
  · rfl
  · exact lionsExistenceSmoothTestWeakGradient T ψ.1
      (lionsExistenceTestSubtypeProperty T ψ)

private noncomputable def lionsExistenceInclusion {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (H : Submodule ℝ (lionsExistencePairLp U ε T))
    (hchar : ∀ (a : Lp ℝ 2 (lionsExistenceStripMeasure U ε T))
        (b : Lp (GKEK.Pos d) 2 (lionsExistenceStripMeasure U ε T)),
      WithLp.toLp 2 (a, b) ∈ H ↔
        ∃ (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hu : MemLp u 2 (lionsExistenceStripMeasure U ε T))
            (hG : MemLp G 2 (lionsExistenceStripMeasure U ε T)),
          a = hu.toLp ∧ b = hG.toLp ∧
            GKEK.HasWeakMomentumGradientSpacetimeOn
              (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G) :
    lionsExistencePhi U ε T hLip →ₗ[ℝ] H :=
  LinearMap.codRestrict H
    ((lionsExistenceEnergyPairProjection U ε T).comp
      ((lionsExistencePhi U ε T hLip).subtypeL.toLinearMap))
    (fun φ => lionsExistenceEnergyPairMemGraph U ε T hLip H hchar φ)

private theorem lionsExistenceInclusionBound {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (H : Submodule ℝ (lionsExistencePairLp U ε T))
    (hchar : ∀ (a : Lp ℝ 2 (lionsExistenceStripMeasure U ε T))
        (b : Lp (GKEK.Pos d) 2 (lionsExistenceStripMeasure U ε T)),
      WithLp.toLp 2 (a, b) ∈ H ↔
        ∃ (u : ℝ × GKEK.Phase d → ℝ) (G : ℝ × GKEK.Phase d → GKEK.Pos d)
            (hu : MemLp u 2 (lionsExistenceStripMeasure U ε T))
            (hG : MemLp G 2 (lionsExistenceStripMeasure U ε T)),
          a = hu.toLp ∧ b = hG.toLp ∧
            GKEK.HasWeakMomentumGradientSpacetimeOn
              (Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d))) u G) :
    ∀ φ : lionsExistencePhi U ε T hLip,
      ‖lionsExistenceInclusion U ε T hLip H hchar φ‖ ≤ ‖φ‖ := by
  intro φ
  change ‖lionsExistenceEnergyPairProjection U ε T φ.1‖ ≤ ‖φ.1‖
  exact lionsExistenceEnergyPairProjectionNormLe U ε T φ.1

private theorem lionsExistenceGradQSmooth {d : ℕ}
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
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.2, zp.1.2.p)) := by
    exact (by fun_prop : ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.2)).prodMk
      (hp.comp (by fun_prop))
  have hphase : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        GKEK.Phase.mk zp.2 zp.1.2.p) := by
    change ContDiff ℝ ∞ (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
      WithLp.toLp 2 (zp.2, zp.1.2.p))
    exact WithLp.contDiff_toLp.comp hpair
  have hmap : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => (zp.1.1, GKEK.Phase.mk zp.2 zp.1.2.p)) := by
    have ht : ContDiff ℝ ∞
        (fun zp : (ℝ × GKEK.Phase d) × GKEK.Pos d => zp.1.1) := by fun_prop
    exact ht.prodMk hphase
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have hpartial (i : Fin d) : ContDiff ℝ ∞
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.q (EuclideanSpace.single i 1)) := by
    exact hjoint.fderiv_apply (hq.comp (by fun_prop)) contDiff_const (by simp)
  apply (contDiff_piLp (2 : ℝ≥0∞)).2
  intro i
  have hcoord :
      (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.q (EuclideanSpace.single i 1)) =
      (fun z => GKEK.gradQ φ z i) := by
    funext z
    exact lionsExistenceGradientCoord (f z) z.2.q i
  rw [← hcoord]
  exact hpartial i

private theorem lionsExistenceGradQZero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.gradQ φ z = 0 := by
  let f : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hmap : Continuous (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact (contDiff_const.prodMk hphase).continuous
  have hslice : z.2.q ∉ tsupport f := by
    intro hq
    have hpre := tsupport_comp_subset_preimage
      (f := fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) φ hmap hq
    exact hz (by simpa [f, lionsExistencePhaseMkSelf z.2] using hpre)
  have hfd : fderiv ℝ f z.2.q = 0 := fderiv_of_notMem_tsupport ℝ hslice
  change gradient f z.2.q = 0
  simp [gradient, hfd]

private theorem lionsExistenceGradQCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (GKEK.gradQ φ) := by
  have hsupp : tsupport (GKEK.gradQ φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hzero := lionsExistenceGradQZero φ z hnot
    have hne : GKEK.gradQ φ z ≠ 0 := by
      simpa [Function.mem_support] using hz
    exact hne hzero
  exact hφ.of_isClosed_subset (isClosed_tsupport (f := GKEK.gradQ φ)) hsupp

private theorem lionsExistenceDTContDiff {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.dT φ) := by
  let f : (ℝ × GKEK.Phase d) → ℝ → ℝ := fun z t => φ (t, z.2)
  have hmap : ContDiff ℝ ∞
      (fun zp : (ℝ × GKEK.Phase d) × ℝ => (zp.2, zp.1.2)) := by fun_prop
  have hjoint : ContDiff ℝ ∞ (Function.uncurry f) := hφ.comp hmap
  have ht : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.1) := by fun_prop
  have hk : ContDiff ℝ ∞ (fun _ : ℝ × GKEK.Phase d => (1 : ℝ)) := contDiff_const
  have hderiv := hjoint.fderiv_apply ht hk (by simp)
  have heq : GKEK.dT φ = fun z : ℝ × GKEK.Phase d => fderiv ℝ (f z) z.1 (1 : ℝ) := by
    funext z
    change deriv (f z) z.1 = fderiv ℝ (f z) z.1 (1 : ℝ)
    exact (fderiv_apply_one_eq_deriv (f := f z) (x := z.1)).symm
  rw [heq]
  exact hderiv

private theorem lionsExistenceDTZero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d)
    (hz : z ∉ tsupport φ) : GKEK.dT φ z = 0 := by
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  have hcont : Continuous (fun t : ℝ => (t, z.2)) := by fun_prop
  have hslice : z.1 ∉ tsupport f := by
    intro ht
    have hpre := tsupport_comp_subset_preimage (f := fun t : ℝ => (t, z.2)) φ hcont ht
    exact hz (by simpa [f] using hpre)
  have hfd : fderiv ℝ f z.1 = 0 := fderiv_of_notMem_tsupport ℝ hslice
  simp [GKEK.dT, f, deriv, hfd]

private theorem lionsExistenceDTCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : HasCompactSupport φ) :
    HasCompactSupport (GKEK.dT φ) := by
  have hsupp : tsupport (GKEK.dT φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hne : GKEK.dT φ z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (lionsExistenceDTZero φ z hnot)
  exact hφ.of_isClosed_subset (isClosed_tsupport (f := GKEK.dT φ)) hsupp

private theorem lionsExistencePartialTsupport {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (i : Fin d) :
    tsupport (fun z => GKEK.spacetimeMomentumPartial φ i z) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport (f := φ))
  intro z hz
  by_contra hnot
  have hzero : GKEK.spacetimeMomentumPartial φ i z = 0 := by
    rw [lionsExistencePartialCoord]
    simp [lionsExistenceGradPZero φ z hnot]
  have hne : GKEK.spacetimeMomentumPartial φ i z ≠ 0 := by
    simpa [Function.mem_support] using hz
  exact hne hzero

private theorem lionsExistenceLapPSum {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) (z : ℝ × GKEK.Phase d) :
    GKEK.lapP φ z = ∑ i : Fin d,
      GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z := by
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hp : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.2.q, p)) :=
      contDiff_const.prodMk contDiff_id
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp hp
    exact contDiff_const.prodMk hphase
  have hf : ContDiff ℝ ∞ f := hφ.comp hmap
  have hsum : Δ f z.2.p = ∑ i : Fin d,
      fderiv ℝ (fun p : GKEK.Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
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
      fderiv ℝ (fun p : GKEK.Pos d => fderiv ℝ f p (EuclideanSpace.single i 1))
        z.2.p (EuclideanSpace.single i 1) := by
    unfold GKEK.spacetimeMomentumPartial
    rfl
  unfold GKEK.lapP
  change Δ f z.2.p = _
  rw [hsum]
  apply Finset.sum_congr rfl
  intro i hi
  exact (hpartial i).symm

private theorem lionsExistenceLapPSmooth {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (GKEK.lapP φ) := by
  have hpartial (ψ : ℝ × GKEK.Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (i : Fin d) :
      ContDiff ℝ ∞ (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
    let f : (ℝ × GKEK.Phase d) → GKEK.Pos d → ℝ := fun z p =>
      ψ (z.1, GKEK.Phase.mk z.2.q p)
    have hq : ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.1.2.q) := by
      have hq' : ContDiff ℝ ∞ (fun z : GKEK.Phase d => z.q) := by
        change ContDiff ℝ ∞ (fun z : GKEK.Phase d => (WithLp.ofLp z).1)
        exact WithLp.contDiff_ofLp.fst
      exact hq'.comp (by fun_prop)
    have hpair : ContDiff ℝ ∞
        (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => (z.1.2.q, z.2)) :=
      hq.prodMk (by fun_prop)
    have hphase : ContDiff ℝ ∞
        (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => GKEK.Phase.mk z.1.2.q z.2) := by
      change ContDiff ℝ ∞ (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d =>
        WithLp.toLp 2 (z.1.2.q, z.2))
      exact WithLp.contDiff_toLp.comp hpair
    have ht : ContDiff ℝ ∞
        (fun z : (ℝ × GKEK.Phase d) × GKEK.Pos d => z.1.1) := by fun_prop
    have hjoint : ContDiff ℝ ∞ (Function.uncurry f) :=
      hψ.comp (ht.prodMk hphase)
    have hp : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2.p) := by
      change ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => (WithLp.ofLp z.2).2)
      exact WithLp.contDiff_ofLp.snd.comp (by fun_prop)
    have hk : ContDiff ℝ ∞
        (fun _ : ℝ × GKEK.Phase d => EuclideanSpace.single i (1 : ℝ)) := contDiff_const
    have hderiv := hjoint.fderiv_apply hp hk (by simp)
    have heq : (fun z : ℝ × GKEK.Phase d =>
        fderiv ℝ (f z) z.2.p (EuclideanSpace.single i (1 : ℝ))) =
        (fun z => GKEK.spacetimeMomentumPartial ψ i z) := by
      funext z
      calc
        _ = (GKEK.gradP ψ z).ofLp i :=
          lionsExistenceGradientCoord (f z) z.2.p i
        _ = GKEK.spacetimeMomentumPartial ψ i z :=
          (lionsExistencePartialCoord ψ z.1 z.2 i).symm
    rw [← heq]
    exact hderiv
  have hsum : ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z) := by
    simpa using (ContDiff.sum (s := Finset.univ) (fun i hi =>
      hpartial (fun y => GKEK.spacetimeMomentumPartial φ i y)
        (hpartial φ hφ i) i))
  -- The Laplacian is the finite sum of the iterated momentum derivatives.
  rw [show GKEK.lapP φ = fun z =>
      ∑ i : Fin d, GKEK.spacetimeMomentumPartial
        (fun y => GKEK.spacetimeMomentumPartial φ i y) i z from by
        funext z
        exact lionsExistenceLapPSum φ hφ z]
  exact hsum

private theorem lionsExistenceLapPZero {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (z : ℝ × GKEK.Phase d) (hz : z ∉ tsupport φ) : GKEK.lapP φ z = 0 := by
  rw [lionsExistenceLapPSum φ hφ z]
  apply Finset.sum_eq_zero
  intro i hi
  apply lionsExistencePartialZeroOutsideTsupport
  intro hmem
  exact hz ((lionsExistencePartialTsupport φ i) hmem)

private theorem lionsExistenceLapPCompact {d : ℕ}
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (GKEK.lapP φ) := by
  have hsupp : tsupport (GKEK.lapP φ) ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport (f := φ))
    intro z hz
    by_contra hnot
    have hne : GKEK.lapP φ z ≠ 0 := by simpa [Function.mem_support] using hz
    exact hne (lionsExistenceLapPZero φ hφ z hnot)
  exact hφc.of_isClosed_subset (isClosed_tsupport (f := GKEK.lapP φ)) hsupp

private theorem lionsExistenceGradQAdd {d : ℕ}
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    GKEK.gradQ (φ + ψ) = GKEK.gradQ φ + GKEK.gradQ ψ := by
  funext z
  ext i
  let f : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  let g : GKEK.Pos d → ℝ := fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)
  have hm : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact contDiff_const.prodMk hphase
  have hf : DifferentiableAt ℝ f z.2.q :=
    (hφ.comp hm).contDiffAt.differentiableAt (by norm_num)
  have hg : DifferentiableAt ℝ g z.2.q :=
    (hψ.comp hm).contDiffAt.differentiableAt (by norm_num)
  have hsum : (fun q : GKEK.Pos d => (φ + ψ) (z.1, GKEK.Phase.mk q z.2.p)) = f + g := by
    funext q
    rfl
  have hφcoord := lionsExistenceGradientCoord f z.2.q i
  have hψcoord := lionsExistenceGradientCoord g z.2.q i
  have hsumcoord := lionsExistenceGradientCoord
    (fun q : GKEK.Pos d => (φ + ψ) (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i
  change (gradient (fun q => (φ + ψ) (z.1, GKEK.Phase.mk q z.2.p)) z.2.q).ofLp i = _
  calc
    _ = fderiv ℝ (fun q : GKEK.Pos d => (φ + ψ) (z.1, GKEK.Phase.mk q z.2.p))
          z.2.q (EuclideanSpace.single i 1) := hsumcoord.symm
    _ = fderiv ℝ (f + g) z.2.q (EuclideanSpace.single i 1) := by rw [hsum]
    _ = fderiv ℝ f z.2.q (EuclideanSpace.single i 1) +
        fderiv ℝ g z.2.q (EuclideanSpace.single i 1) := by
      rw [fderiv_add hf hg]
      simp
    _ = (gradient f z.2.q).ofLp i + (gradient g z.2.q).ofLp i := by
      rw [hφcoord, hψcoord]
    _ = _ := by simp [GKEK.gradQ, f, g]

private theorem lionsExistenceGradQSmul {d : ℕ}
    (c : ℝ) (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    GKEK.gradQ (c • φ) = c • GKEK.gradQ φ := by
  funext z
  ext i
  let f : GKEK.Pos d → ℝ := fun q => φ (z.1, GKEK.Phase.mk q z.2.p)
  have hm : ContDiff ℝ ∞ (fun q : GKEK.Pos d => (z.1, GKEK.Phase.mk q z.2.p)) := by
    have hphase : ContDiff ℝ ∞ (fun q : GKEK.Pos d => GKEK.Phase.mk q z.2.p) := by
      change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, z.2.p))
      exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
    exact contDiff_const.prodMk hphase
  have hf : DifferentiableAt ℝ f z.2.q :=
    (hφ.comp hm).contDiffAt.differentiableAt (by norm_num)
  have hsmul : (fun q : GKEK.Pos d => (c • φ) (z.1, GKEK.Phase.mk q z.2.p)) = c • f := by
    funext q
    rfl
  have hφcoord := lionsExistenceGradientCoord f z.2.q i
  have hsmulcoord := lionsExistenceGradientCoord
    (fun q : GKEK.Pos d => (c • φ) (z.1, GKEK.Phase.mk q z.2.p)) z.2.q i
  change (gradient (fun q => (c • φ) (z.1, GKEK.Phase.mk q z.2.p)) z.2.q).ofLp i = _
  calc
    _ = fderiv ℝ (fun q : GKEK.Pos d => (c • φ) (z.1, GKEK.Phase.mk q z.2.p))
          z.2.q (EuclideanSpace.single i 1) := hsmulcoord.symm
    _ = c * fderiv ℝ f z.2.q (EuclideanSpace.single i 1) := by
      rw [hsmul, fderiv_const_smul hf c]
      simp
    _ = c * (gradient f z.2.q).ofLp i := by rw [← hφcoord]
    _ = _ := by simp [GKEK.gradQ, f]

private theorem lionsExistenceDTAdd {d : ℕ}
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    GKEK.dT (φ + ψ) = GKEK.dT φ + GKEK.dT ψ := by
  funext z
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  let g : ℝ → ℝ := fun t => ψ (t, z.2)
  have hf : DifferentiableAt ℝ f z.1 := by
    exact ((hφ.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt
      (by norm_num))
  have hg : DifferentiableAt ℝ g z.1 := by
    exact ((hψ.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt
      (by norm_num))
  change deriv (fun t => φ (t, z.2) + ψ (t, z.2)) z.1 =
    deriv (fun t => φ (t, z.2)) z.1 + deriv (fun t => ψ (t, z.2)) z.1
  exact deriv_add hf hg

private theorem lionsExistenceDTSmul {d : ℕ}
    (c : ℝ) (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    GKEK.dT (c • φ) = c • GKEK.dT φ := by
  funext z
  let f : ℝ → ℝ := fun t => φ (t, z.2)
  have hf : DifferentiableAt ℝ f z.1 := by
    exact ((hφ.comp (contDiff_id.prodMk contDiff_const)).contDiffAt.differentiableAt
      (by norm_num))
  change deriv (c • f) z.1 = c * deriv f z.1
  exact deriv_const_smul c hf

private theorem lionsExistenceLapPAdd {d : ℕ}
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    GKEK.lapP (φ + ψ) = GKEK.lapP φ + GKEK.lapP ψ := by
  funext z
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  let g : GKEK.Pos d → ℝ := fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.prodMk hphase
  have hf : ContDiffAt ℝ 2 f z.2.p :=
    (hφ.comp hmap).contDiffAt.of_le (by norm_num)
  have hg : ContDiffAt ℝ 2 g z.2.p :=
    (hψ.comp hmap).contDiffAt.of_le (by norm_num)
  have hsum : (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p) +
      ψ (z.1, GKEK.Phase.mk z.2.q p)) = f + g := rfl
  change Δ (fun p => φ (z.1, GKEK.Phase.mk z.2.q p) +
    ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = Δ f z.2.p + Δ g z.2.p
  rw [hsum]
  exact hf.laplacian_add hg

private theorem lionsExistenceLapPSmul {d : ℕ}
    (c : ℝ) (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    GKEK.lapP (c • φ) = c • GKEK.lapP φ := by
  funext z
  let f : GKEK.Pos d → ℝ := fun p => φ (z.1, GKEK.Phase.mk z.2.q p)
  have hmap : ContDiff ℝ ∞ (fun p : GKEK.Pos d => (z.1, GKEK.Phase.mk z.2.q p)) := by
    have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact contDiff_const.prodMk hphase
  have hf : ContDiffAt ℝ 2 f z.2.p :=
    (hφ.comp hmap).contDiffAt.of_le (by norm_num)
  have hsmul : (fun p : GKEK.Pos d => (c • φ) (z.1, GKEK.Phase.mk z.2.q p)) = c • f := by
    funext p
    rfl
  change Δ (fun p => (c • φ) (z.1, GKEK.Phase.mk z.2.q p)) z.2.p = c * Δ f z.2.p
  rw [hsmul]
  simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul c hf

private theorem lionsExistenceAdjOpAdd {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ)
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    GKEK.adjOp U γ ε (φ + ψ) = GKEK.adjOp U γ ε φ + GKEK.adjOp U γ ε ψ := by
  funext z
  simp only [GKEK.adjOp, lionsExistenceGradQAdd φ ψ hφ hψ,
    lionsExistenceGradPAdd φ ψ hφ hψ, lionsExistenceLapPAdd φ ψ hφ hψ,
    Pi.add_apply, inner_add_right]
  ring

private theorem lionsExistenceAdjOpSmul {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε c : ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    GKEK.adjOp U γ ε (c • φ) = c • GKEK.adjOp U γ ε φ := by
  funext z
  simp only [GKEK.adjOp, lionsExistenceGradQSmul c φ hφ,
    lionsExistenceGradPSmul c φ hφ, lionsExistenceLapPSmul c φ hφ,
    Pi.smul_apply, inner_smul_right, smul_eq_mul]
  ring

private def lionsExistenceShiftedOperator {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (κ : GKEK.Phase d → ℝ)
    (φ : ℝ × GKEK.Phase d → ℝ) (z : ℝ × GKEK.Phase d) : ℝ :=
  -GKEK.dT φ z - GKEK.adjOp U γ ε φ z + (κ z.2 + 1) * φ z

private theorem lionsExistenceShiftedOperatorAdd {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (κ : GKEK.Phase d → ℝ)
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) :
    lionsExistenceShiftedOperator U γ ε κ (φ + ψ) =
      lionsExistenceShiftedOperator U γ ε κ φ + lionsExistenceShiftedOperator U γ ε κ ψ := by
  funext z
  simp [lionsExistenceShiftedOperator, lionsExistenceDTAdd φ ψ hφ hψ,
    lionsExistenceAdjOpAdd U γ ε φ ψ hφ hψ]
  ring

private theorem lionsExistenceShiftedOperatorSmul {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε : ℝ) (κ : GKEK.Phase d → ℝ)
    (c : ℝ) (φ : ℝ × GKEK.Phase d → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    lionsExistenceShiftedOperator U γ ε κ (c • φ) =
      c • lionsExistenceShiftedOperator U γ ε κ φ := by
  funext z
  simp [lionsExistenceShiftedOperator, lionsExistenceDTSmul c φ hφ,
    lionsExistenceAdjOpSmul U γ ε c φ hφ]
  ring

private theorem lionsExistencePhaseQLipschitz {d : ℕ} :
    LipschitzWith 1 (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change ‖(WithLp.ofLp x).1 - (WithLp.ofLp y).1‖ ≤ 1 * ‖x - y‖
  rw [one_mul, ← WithLp.ofLp_sub (p := (2 : ℝ≥0∞))]
  exact WithLp.norm_fst_le (p := (2 : ℝ≥0∞))
    (α := GKEK.Pos d) (β := GKEK.Pos d) (x - y)

private theorem lionsExistenceGradientNormBoundOnCompact {d : ℕ}
    (U : GKEK.Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (GKEK.Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (GKEK.Pos d) := GKEK.Phase.q '' K
  have hQcompact : IsCompact Q :=
    hK.image (LipschitzWith.continuous (lionsExistencePhaseQLipschitz (d := d)))
  obtain ⟨δ, hδ, hQextUniv⟩ :=
    hQcompact.exists_cthickening_subset_open isOpen_univ (by intro q hq; trivial)
  let Qext : Set (GKEK.Pos d) := Metric.cthickening δ Q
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
      exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem lionsExistenceMeasurableGradient {d : ℕ} (U : GKEK.Pos d → ℝ) :
    Measurable (fun x : GKEK.Phase d => gradient U x.q) := by
  change Measurable (fun x : GKEK.Phase d =>
    (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm (fderiv ℝ U x.q))
  exact (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm.continuous.measurable.comp
    ((measurable_fderiv ℝ U).comp
      (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d)).measurable)

private theorem lionsExistenceExistsNormBoundOnCompact {α β : Type*}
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

private theorem lionsExistenceGibbsDensityContinuous {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    Continuous (GKEK.gibbsDensity U ε) := by
  have hU : Continuous U := hLip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) :=
    hU.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) :=
    continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  have houter : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  change Continuous (fun x : GKEK.Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
  exact houter.comp hham

set_option linter.style.haveILetI false in
private theorem lionsExistenceShiftedOperatorMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (κ : GKEK.Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    MemLp (lionsExistenceShiftedOperator U γ ε κ φ) 2
      (lionsExistenceStripMeasure U ε T) := by
  let μ : Measure (ℝ × GKEK.Phase d) := lionsExistenceStripMeasure U ε T
  let C : ℝ × GKEK.Phase d → ℝ := fun z =>
    -GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z) +
      γ * inner ℝ z.2.p (GKEK.gradP φ z) -
      γ * ε * GKEK.lapP φ z + φ z
  let D : ℝ × GKEK.Phase d → ℝ := fun z =>
    -inner ℝ (gradient U z.2.q) (GKEK.gradP φ z)
  let K : Set (ℝ × GKEK.Phase d) := tsupport φ
  let Kp : Set (GKEK.Phase d) := Prod.snd '' K
  letI lionsExistenceOpTimeLocallyFinite :
      IsLocallyFiniteMeasure (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsExistenceOpGibbsLocallyFinite :
      IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
    change IsLocallyFiniteMeasure (volume.withDensity _)
    exact IsLocallyFiniteMeasure.withDensity_ofReal
      (lionsExistenceGibbsDensityContinuous U ε hLip)
  letI lionsExistenceOpProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    infer_instance
  have hφc : HasCompactSupport φ := hφ.1.2
  have hKcompact : IsCompact K := hφc.isCompact
  have hKpcompact : IsCompact Kp := hKcompact.image continuous_snd
  have hgradpcont : Continuous (GKEK.gradP φ) :=
    (lionsExistenceGradPSmooth φ hφ.1.1).continuous
  have hgradqcont : Continuous (GKEK.gradQ φ) :=
    (lionsExistenceGradQSmooth φ hφ.1.1).continuous
  have hlapcont : Continuous (GKEK.lapP φ) :=
    (lionsExistenceLapPSmooth φ hφ.1.1).continuous
  have hdtcont : Continuous (GKEK.dT φ) :=
    (lionsExistenceDTContDiff φ hφ.1.1).continuous
  have hpcont : Continuous (fun z : ℝ × GKEK.Phase d => z.2.p) := by
    exact (WithLp.contDiff_ofLp.snd.comp (by fun_prop :
      ContDiff ℝ ∞ (fun z : ℝ × GKEK.Phase d => z.2))).continuous
  have hInnerQ : Continuous (fun z : ℝ × GKEK.Phase d =>
      inner ℝ z.2.p (GKEK.gradQ φ z)) :=
    continuous_inner.comp (hpcont.prodMk hgradqcont)
  have hInnerP : Continuous (fun z : ℝ × GKEK.Phase d =>
      inner ℝ z.2.p (GKEK.gradP φ z)) :=
    continuous_inner.comp (hpcont.prodMk hgradpcont)
  have hCcont : Continuous C := by
    change Continuous (fun z : ℝ × GKEK.Phase d =>
      -GKEK.dT φ z + inner ℝ z.2.p (GKEK.gradQ φ z) +
        γ * inner ℝ z.2.p (GKEK.gradP φ z) -
        (γ * ε) * GKEK.lapP φ z + φ z)
    exact hdtcont.neg.add hInnerQ |>.add (continuous_const.mul hInnerP)
      |>.sub (continuous_const.mul hlapcont) |>.add hφ.1.1.continuous
  have hCzero (z : ℝ × GKEK.Phase d) (hz : z ∉ K) : C z = 0 := by
    have hφzero : φ z = 0 := by
      have hnot : z ∉ Function.support φ := fun hm => hz (subset_tsupport φ hm)
      simpa [Function.mem_support] using hnot
    simp [C, lionsExistenceDTZero φ z hz, lionsExistenceGradQZero φ z hz,
      lionsExistenceGradPZero φ z hz, lionsExistenceLapPZero φ hφ.1.1 z hz, hφzero]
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
    exact (((lionsExistenceMeasurableGradient U).comp measurable_snd).inner
      hgradpcont.measurable).neg
  have hDzero (z : ℝ × GKEK.Phase d) (hz : z ∉ K) : D z = 0 := by
    simp [D, lionsExistenceGradPZero φ z hz]
  have hDcompact : HasCompactSupport D := by
    have hsupp : tsupport D ⊆ K := by
      apply closure_minimal _ hKcompact.isClosed
      intro z hz
      by_contra hnot
      have hne : D z ≠ 0 := by simpa [Function.mem_support] using hz
      exact hne (hDzero z hnot)
    exact hφc.of_isClosed_subset (isClosed_tsupport (f := D)) hsupp
  obtain ⟨Cu, hCu, hUbound⟩ :=
    lionsExistenceGradientNormBoundOnCompact U hLip hKpcompact
  obtain ⟨Cp, hCp, hpbound⟩ :=
    lionsExistenceExistsNormBoundOnCompact hKcompact (GKEK.gradP φ) hgradpcont
  have hDbound : ∀ z, ‖D z‖ ≤ Cu * Cp := by
    intro z
    by_cases hz : z ∈ K
    · have hU := hUbound z.2 ⟨z, hz, rfl⟩
      have hp := hpbound z hz
      calc
        ‖D z‖ = ‖inner ℝ (gradient U z.2.q) (GKEK.gradP φ z)‖ := by simp [D]
        _ ≤ ‖gradient U z.2.q‖ * ‖GKEK.gradP φ z‖ := norm_inner_le_norm _ _
        _ ≤ Cu * Cp := mul_le_mul hU hp (norm_nonneg _) hCu
    · simp [D, lionsExistenceGradPZero φ z hz]
      positivity
  have hDMem : MemLp D 2 μ := by
    apply hDcompact.memLp_of_bound hDmeas.aestronglyMeasurable (Cu * Cp)
    exact Filter.Eventually.of_forall hDbound
  have hφMem := lionsExistenceTestMemLp U ε T hLip φ hφ
  have hκφMem : MemLp (fun z : ℝ × GKEK.Phase d => κ z.2 * φ z) 2 μ := by
    simpa [μ] using lionsVariationalKappaTermMemLp U ε T hLip κ hκ φ hφ
  have hsum : MemLp (C + D + (fun z : ℝ × GKEK.Phase d => κ z.2 * φ z)) 2 μ :=
    (hCMem.add hDMem).add hκφMem
  have heq : lionsExistenceShiftedOperator U γ ε κ φ =
      C + D + (fun z : ℝ × GKEK.Phase d => κ z.2 * φ z) := by
    funext z
    simp [lionsExistenceShiftedOperator, C, D, GKEK.adjOp,
      inner_sub_left, inner_smul_left]
    ring
  rw [heq]
  exact hsum

private theorem lionsExistenceSpacetimeBaseMeasure (T : ℝ) (d : ℕ) :
    (volume.restrict (Ioo (0 : ℝ) T)).prod (volume : Measure (GKEK.Phase d)) =
      volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  rw [MeasureTheory.Measure.restrict_prod_eq_prod_univ]
  rw [← MeasureTheory.Measure.volume_eq_prod ℝ (GKEK.Phase d)]

private theorem lionsExistenceGibbsSpacetimeWithDensity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    lionsExistenceStripMeasure U ε T =
      (volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))).withDensity
        (fun z : ℝ × GKEK.Phase d =>
          ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)) := by
  have hρ : Continuous (GKEK.gibbsDensity U ε) :=
    lionsExistenceGibbsDensityContinuous U ε hLip
  have hρm : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) :=
    ENNReal.measurable_ofReal.comp hρ.measurable
  have hρm' : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))) := by
    simpa [GKEK.gibbsDensity] using hρm
  change (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) = _
  rw [GKEK.gibbs, MeasureTheory.prod_withDensity_right hρm']
  rw [lionsExistenceSpacetimeBaseMeasure]
  rfl

private theorem lionsExistenceVolumeAC {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) ≪
      lionsExistenceStripMeasure U ε T := by
  let w : ℝ × GKEK.Phase d → ENNReal := fun z =>
    ENNReal.ofReal (GKEK.gibbsDensity U ε z.2)
  have hw : Measurable w := by
    exact ENNReal.measurable_ofReal.comp
      ((lionsExistenceGibbsDensityContinuous U ε hLip).measurable.comp
        continuous_snd.measurable)
  have hwpos (z : ℝ × GKEK.Phase d) : w z ≠ 0 := by
    dsimp [w]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.exp_pos _))
  rw [lionsExistenceGibbsSpacetimeWithDensity U ε T hLip]
  exact MeasureTheory.withDensity_absolutelyContinuous' hw.aemeasurable
    (ae_of_all _ hwpos)

private theorem lionsExistenceShiftedOperatorEqOn {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (φ ψ : ℝ × GKEK.Phase d → ℝ)
    (hφ : GKEK.IsFiniteStripCauchyTest T φ)
    (hψ : GKEK.IsFiniteStripCauchyTest T ψ)
    (henergy : lionsExistenceTestEnergyEmbedding U ε T hLip
      ⟨φ, hφ⟩ = lionsExistenceTestEnergyEmbedding U ε T hLip ⟨ψ, hψ⟩)
    (κ : GKEK.Phase d → ℝ) :
    EqOn (lionsExistenceShiftedOperator U γ ε κ φ)
      (lionsExistenceShiftedOperator U γ ε κ ψ)
      (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d))) := by
  let μ := lionsExistenceStripMeasure U ε T
  let F := (lionsExistencePairFunctionProjection U ε T).comp
    (lionsExistenceEnergyPairProjection U ε T)
  have hfunction : lionsExistenceTestFunctionLp U ε T hLip ⟨φ, hφ⟩ =
      lionsExistenceTestFunctionLp U ε T hLip ⟨ψ, hψ⟩ := by
    have h := congrArg F henergy
    change lionsExistenceTestFunctionLp U ε T hLip ⟨φ, hφ⟩ =
      lionsExistenceTestFunctionLp U ε T hLip ⟨ψ, hψ⟩ at h
    exact h
  have hφmem := lionsExistenceTestMemLp U ε T hLip φ hφ
  have hψmem := lionsExistenceTestMemLp U ε T hLip ψ hψ
  have hfunction' : hφmem.1.toLp φ = hψmem.1.toLp ψ := by
    simpa [lionsExistenceTestFunctionLp] using hfunction
  have hAE : φ =ᵐ[μ] ψ :=
    (MemLp.toLp_eq_toLp_iff hφmem.1 hψmem.1).1 hfunction'
  have hAEvol : φ =ᵐ[volume.restrict
      (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)))] ψ :=
    (lionsExistenceVolumeAC U ε T hLip).ae_eq hAE
  let D : Set (ℝ × GKEK.Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  have hDopen : IsOpen D := isOpen_Ioo.prod isOpen_univ
  have heqOn : EqOn φ ψ D := by
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hAEvol hDopen
      hφ.1.1.continuous.continuousOn hψ.1.1.continuous.continuousOn
  intro z hz
  have htEq : (fun t : ℝ => φ (t, z.2)) =ᶠ[𝓝 z.1]
      (fun t => ψ (t, z.2)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hz.1] with t ht
    exact heqOn (show (t, z.2) ∈ D from ⟨ht, Set.mem_univ _⟩)
  have hdt : GKEK.dT φ z = GKEK.dT ψ z := by
    exact htEq.deriv_eq
  have hpEq : (fun p : GKEK.Pos d => φ (z.1, GKEK.Phase.mk z.2.q p)) =
      (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) := by
    funext p
    exact heqOn (show (z.1, GKEK.Phase.mk z.2.q p) ∈ D from ⟨hz.1, Set.mem_univ _⟩)
  have hqEq : (fun q : GKEK.Pos d => φ (z.1, GKEK.Phase.mk q z.2.p)) =
      (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) := by
    funext q
    exact heqOn (show (z.1, GKEK.Phase.mk q z.2.p) ∈ D from ⟨hz.1, Set.mem_univ _⟩)
  have hpgrad : GKEK.gradP φ z = GKEK.gradP ψ z := by
    change gradient (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      gradient (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
    rw [hpEq]
  have hqgrad : GKEK.gradQ φ z = GKEK.gradQ ψ z := by
    change gradient (fun q => φ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q =
      gradient (fun q => ψ (z.1, GKEK.Phase.mk q z.2.p)) z.2.q
    rw [hqEq]
  have hlap : GKEK.lapP φ z = GKEK.lapP ψ z := by
    change Δ (fun p => φ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p =
      Δ (fun p => ψ (z.1, GKEK.Phase.mk z.2.q p)) z.2.p
    rw [hpEq]
  have hvalue : φ z = ψ z := heqOn hz
  simp [lionsExistenceShiftedOperator, GKEK.adjOp, hdt, hpgrad, hqgrad, hlap, hvalue]

private noncomputable def lionsExistenceShiftedOperatorLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (κ : GKEK.Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ) :
    ↥(lionsExistenceTestSubmodule (d := d) T) →ₗ[ℝ]
      Lp ℝ 2 (lionsExistenceStripMeasure U ε T) where
  toFun φ := (lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ φ.1 φ.2).toLp
    (lionsExistenceShiftedOperator U γ ε κ φ.1)
  map_add' φ ψ := by
    have hφ := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ φ.1 φ.2
    have hψ := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ ψ.1 ψ.2
    have hsum := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ
      (φ + ψ).1 (φ + ψ).2
    apply (MemLp.toLp_eq_toLp_iff hsum (hφ.add hψ)).2
    filter_upwards [] with z
    exact congrFun (lionsExistenceShiftedOperatorAdd U γ ε κ φ.1 ψ.1
      φ.2.1.1 ψ.2.1.1) z
  map_smul' c φ := by
    have hφ := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ φ.1 φ.2
    have hsmul := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ
      (c • φ).1 (c • φ).2
    apply (MemLp.toLp_eq_toLp_iff hsmul (hφ.const_smul c)).2
    filter_upwards [] with z
    exact congrFun (lionsExistenceShiftedOperatorSmul U γ ε κ c φ.1 φ.2.1.1) z

set_option linter.style.haveILetI false in
private theorem lionsExistenceShiftedOperatorLpWellDefined {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (κ : GKEK.Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (φ ψ : ↥(lionsExistenceTestSubmodule (d := d) T))
    (henergy : lionsExistenceTestEnergyEmbedding U ε T hLip φ =
      lionsExistenceTestEnergyEmbedding U ε T hLip ψ) :
    lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ φ =
      lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ ψ := by
  apply (MemLp.toLp_eq_toLp_iff
    (lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ φ.1 φ.2)
    (lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ ψ.1 ψ.2)).2
  have hEqOn := lionsExistenceShiftedOperatorEqOn U γ ε T hLip φ.1 ψ.1
    φ.2 ψ.2 henergy κ
  letI lionsExistenceWellDefinedTimeSFinite :
      SFinite (volume.restrict (Ioo 0 T)) := by infer_instance
  letI lionsExistenceWellDefinedGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  have hD : ∀ᵐ z ∂lionsExistenceStripMeasure U ε T,
      z ∈ Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
    rw [Measure.ae_prod_mem_iff_ae_ae_mem
      (measurableSet_Ioo.prod MeasurableSet.univ)]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Filter.Eventually.of_forall fun x => ⟨ht, Set.mem_univ x⟩
  filter_upwards [hD] with z hz
  exact hEqOn hz

private noncomputable def lionsExistenceOperatorOnPhi {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (κ : GKEK.Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ) :
    lionsExistencePhi U ε T hLip →ₗ[ℝ] Lp ℝ 2 (lionsExistenceStripMeasure U ε T) where
  toFun φ :=
    let ψ := Classical.choose φ.2
    have hψ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ = φ.1 :=
      Classical.choose_spec φ.2
    lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ ψ
  map_add' φ ψ := by
    let φ₀ := Classical.choose φ.2
    let ψ₀ := Classical.choose ψ.2
    let χ₀ := Classical.choose (φ + ψ).2
    have hφ₀ : lionsExistenceTestEnergyEmbedding U ε T hLip φ₀ = φ.1 :=
      Classical.choose_spec φ.2
    have hψ₀ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ₀ = ψ.1 :=
      Classical.choose_spec ψ.2
    have hχ₀ : lionsExistenceTestEnergyEmbedding U ε T hLip χ₀ = (φ + ψ).1 :=
      Classical.choose_spec (φ + ψ).2
    have hsum : lionsExistenceTestEnergyEmbedding U ε T hLip (φ₀ + ψ₀) =
        lionsExistenceTestEnergyEmbedding U ε T hLip χ₀ := by
      rw [(lionsExistenceTestEnergyEmbedding U ε T hLip).map_add, hφ₀, hψ₀, hχ₀]
      rfl
    change lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ χ₀ =
      lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ φ₀ +
        lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ ψ₀
    calc
      _ = lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ (φ₀ + ψ₀) :=
        lionsExistenceShiftedOperatorLpWellDefined U γ ε T hLip κ hκ χ₀
          (φ₀ + ψ₀) hsum.symm
      _ = _ := map_add (lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ) φ₀ ψ₀
  map_smul' c φ := by
    let φ₀ := Classical.choose φ.2
    let ψ₀ := Classical.choose (c • φ).2
    have hφ₀ : lionsExistenceTestEnergyEmbedding U ε T hLip φ₀ = φ.1 :=
      Classical.choose_spec φ.2
    have hψ₀ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ₀ = (c • φ).1 :=
      Classical.choose_spec (c • φ).2
    have hsmul : lionsExistenceTestEnergyEmbedding U ε T hLip (c • φ₀) =
        lionsExistenceTestEnergyEmbedding U ε T hLip ψ₀ := by
      rw [(lionsExistenceTestEnergyEmbedding U ε T hLip).map_smul, hφ₀, hψ₀]
      rfl
    change lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ ψ₀ =
      c • lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ φ₀
    calc
      _ = lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ (c • φ₀) :=
        lionsExistenceShiftedOperatorLpWellDefined U γ ε T hLip κ hκ ψ₀
          (c • φ₀) hsmul.symm
      _ = _ := map_smul (lionsExistenceShiftedOperatorLp U γ ε T hLip κ hκ) c φ₀

private noncomputable def lionsExistenceEnergyTraceProjection {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) :
    lionsExistenceEnergyLp U ε T →ₗ[ℝ] Lp ℝ 2 (GKEK.gibbs U ε) :=
  LinearMap.snd ℝ _ _ ∘ₗ
    (WithLp.linearEquiv 2 ℝ
      (lionsExistencePairLp U ε T × Lp ℝ 2 (GKEK.gibbs U ε))).toLinearMap

private noncomputable def lionsExistenceFunctionOnPhi {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    lionsExistencePhi U ε T hLip →ₗ[ℝ] Lp ℝ 2 (lionsExistenceStripMeasure U ε T) :=
  (lionsExistencePairFunctionProjection U ε T).comp
    ((lionsExistenceEnergyPairProjection U ε T).comp
      ((lionsExistencePhi U ε T hLip).subtypeL.toLinearMap))

private noncomputable def lionsExistenceTraceOnPhi {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U) :
    lionsExistencePhi U ε T hLip →ₗ[ℝ] Lp ℝ 2 (GKEK.gibbs U ε) :=
  (lionsExistenceEnergyTraceProjection U ε T).comp
    ((lionsExistencePhi U ε T hLip).subtypeL.toLinearMap)

private noncomputable def lionsExistenceGraphFunctionProjection {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ)
    (H : Submodule ℝ (lionsExistencePairLp U ε T)) :
    H →ₗ[ℝ] Lp ℝ 2 (lionsExistenceStripMeasure U ε T) :=
  (lionsExistencePairFunctionProjection U ε T).comp H.subtypeL.toLinearMap

set_option linter.style.haveILetI false in
private theorem lionsExistenceExpWeightMemLp {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) :
    MemLp (fun z : ℝ × GKEK.Phase d => Real.exp (-z.1)) ⊤
      (lionsExistenceStripMeasure U ε T) := by
  letI lionsExistenceWeightGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  letI lionsExistenceWeightTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  let μ := lionsExistenceStripMeasure U ε T
  have hcont : Continuous (fun z : ℝ × GKEK.Phase d => Real.exp (-z.1)) := by fun_prop
  apply memLp_top_of_bound hcont.aestronglyMeasurable 1
  have hdom : ∀ᵐ z ∂μ, z.1 ∈ Ioo 0 T := by
    have hmem : ∀ᵐ z ∂μ, z ∈ Ioo 0 T ×ˢ (Set.univ : Set (GKEK.Phase d)) := by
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

private noncomputable def lionsExistenceSourceFunctional {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hg : MemLp g 2 (lionsExistenceStripMeasure U ε T)) :
    lionsExistencePhi U ε T hLip →ₗ[ℝ] ℝ where
  toFun φ :=
    let wgMem := (lionsExistenceExpWeightMemLp U ε T).mul hg
    inner ℝ (wgMem.toLp (fun z => Real.exp (-z.1) * g z))
      (lionsExistenceFunctionOnPhi U ε T hLip φ) +
    inner ℝ (hf.toLp f) (lionsExistenceTraceOnPhi U ε T hLip φ)
  map_add' φ ψ := by
    simp [lionsExistenceFunctionOnPhi, lionsExistenceTraceOnPhi,
      inner_add_right]
    ring
  map_smul' c φ := by
    simp [lionsExistenceFunctionOnPhi, lionsExistenceTraceOnPhi,
      inner_smul_right, smul_eq_mul]
    ring

private noncomputable def lionsExistenceBilinearForm {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ)
    (H : Submodule ℝ (lionsExistencePairLp U ε T))
    (hLip : LocallyLipschitz U) (γ : ℝ)
    (κ : GKEK.Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ) :
    H →ₗ[ℝ] (lionsExistencePhi U ε T hLip →ₗ[ℝ] ℝ) where
  toFun h := {
    toFun := fun φ => inner ℝ (lionsExistenceGraphFunctionProjection U ε T H h)
      (lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ φ)
    map_add' := by
      intro φ ψ
      change inner ℝ _ (lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ (φ + ψ)) = _
      rw [map_add (lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ)]
      exact inner_add_right _ _ _
    map_smul' := by
      intro c φ
      change inner ℝ _ (lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ (c • φ)) = _
      rw [map_smul (lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ)]
      exact inner_smul_right _ _ _
  }
  map_add' h k := by
    ext φ
    simp [lionsExistenceGraphFunctionProjection, inner_add_left]
  map_smul' c h := by
    ext φ
    simp [lionsExistenceGraphFunctionProjection, inner_smul_left, smul_eq_mul]

private theorem lionsExistenceLpInner {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure α)
    (f g : α → E) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, inner ℝ (f x) (g x) ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
  rw [hfx, hgx]

private theorem lionsExistenceLpNormSq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : Measure α)
    (f : α → E) (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  calc
    ‖hf.toLp f‖ ^ 2 = inner ℝ (hf.toLp f) (hf.toLp f) :=
      (real_inner_self_eq_norm_sq _).symm
    _ = ∫ x, inner ℝ (f x) (f x) ∂μ := lionsExistenceLpInner μ f f hf hf
    _ = ∫ x, ‖f x‖ ^ 2 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => real_inner_self_eq_norm_sq (f x)

set_option linter.style.haveILetI false in
private theorem lionsExistenceEnergyNormSq {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    ‖lionsExistenceTestEnergyEmbedding U ε T hLip ⟨φ, hφ⟩‖ ^ 2 =
      (∫ t in Ioo 0 T, ∫ x, φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
        ∂GKEK.gibbs U ε ∂volume) +
      ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε := by
  let hmem := lionsExistenceTestMemLp U ε T hLip φ hφ
  letI lionsExistenceNormTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI lionsExistenceNormGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  let a := lionsExistenceTestFunctionLp U ε T hLip ⟨φ, hφ⟩
  let b := lionsExistenceTestGradientLp U ε T hLip ⟨φ, hφ⟩
  let c := lionsExistenceTestTraceLp U ε T hLip ⟨φ, hφ⟩
  have ha : ‖a‖ ^ 2 = ∫ z, φ z ^ 2 ∂lionsExistenceStripMeasure U ε T := by
    simpa [a, lionsExistenceTestFunctionLp] using
      lionsExistenceLpNormSq (lionsExistenceStripMeasure U ε T) φ hmem.1
  have hb : ‖b‖ ^ 2 = ∫ z, ‖GKEK.gradP φ z‖ ^ 2
      ∂lionsExistenceStripMeasure U ε T := by
    simpa [b, lionsExistenceTestGradientLp] using
      lionsExistenceLpNormSq (lionsExistenceStripMeasure U ε T) (GKEK.gradP φ) hmem.2.1
  have hc : ‖c‖ ^ 2 = ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε := by
    simpa [c, lionsExistenceTestTraceLp] using
      lionsExistenceLpNormSq (GKEK.gibbs U ε) (fun x => φ (0, x)) hmem.2.2
  have hφsqInt : Integrable (fun z : ℝ × GKEK.Phase d => φ z ^ 2)
      (lionsExistenceStripMeasure U ε T) := by
    change Integrable (fun z : ℝ × GKEK.Phase d => φ z ^ 2)
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε))
    have hmul : Integrable (φ * φ)
        ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)) :=
      hmem.1.integrable_mul hmem.1
    have hfun : (fun z : ℝ × GKEK.Phase d => φ z ^ 2) = φ * φ := by
      funext z
      simp [pow_two]
    rw [hfun]
    exact hmul
  have hgradsqInt : Integrable (fun z : ℝ × GKEK.Phase d => ‖GKEK.gradP φ z‖ ^ 2)
      (lionsExistenceStripMeasure U ε T) := by
    simpa using hmem.2.1.integrable_norm_rpow (by norm_num) (by norm_num)
  have hJint : Integrable
      (fun z : ℝ × GKEK.Phase d => φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2)
      (lionsExistenceStripMeasure U ε T) := hφsqInt.add hgradsqInt
  have hprod : ∫ z, φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2
      ∂lionsExistenceStripMeasure U ε T =
      ∫ t in Ioo 0 T, ∫ x, φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
        ∂GKEK.gibbs U ε ∂volume := by
    simpa [lionsExistenceStripMeasure] using
      (integral_prod (fun z : ℝ × GKEK.Phase d =>
        φ z ^ 2 + ‖GKEK.gradP φ z‖ ^ 2) hJint)
  change ‖WithLp.toLp 2 (WithLp.toLp 2 (a, b), c)‖ ^ 2 = _
  calc
    _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
      calc
        _ = ‖WithLp.toLp 2 (a, b)‖ ^ 2 + ‖c‖ ^ 2 :=
          WithLp.prod_norm_sq_eq_of_L2 _
        _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
          simpa [WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd] using
            (WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (a, b)))
    _ = _ := by
      rw [ha, hb, hc, ← integral_add hφsqInt hgradsqInt, hprod]

private theorem lionsExistenceEnergyNorm {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (φ : ℝ × GKEK.Phase d → ℝ) (hφ : GKEK.IsFiniteStripCauchyTest T φ) :
    ‖lionsExistenceTestEnergyEmbedding U ε T hLip ⟨φ, hφ⟩‖ =
      Real.sqrt ((∫ t in Ioo 0 T, ∫ x,
        φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
          ∂GKEK.gibbs U ε ∂volume) +
        ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
  let S := (∫ t in Ioo 0 T, ∫ x,
    φ (t, x) ^ 2 + ‖GKEK.gradP φ (t, x)‖ ^ 2
      ∂GKEK.gibbs U ε ∂volume) +
    ∫ x, φ (0, x) ^ 2 ∂GKEK.gibbs U ε
  have hsq := lionsExistenceEnergyNormSq U ε T hLip φ hφ
  have hS : 0 ≤ S := by
    dsimp [S]
    rw [← hsq]
    positivity
  have hroot : Real.sqrt S ^ 2 = S := Real.sq_sqrt hS
  change ‖lionsExistenceTestEnergyEmbedding U ε T hLip ⟨φ, hφ⟩‖ = Real.sqrt S
  have heqSq : ‖lionsExistenceTestEnergyEmbedding U ε T hLip ⟨φ, hφ⟩‖ ^ 2 =
      Real.sqrt S ^ 2 := by rw [hroot]; exact hsq
  nlinarith [norm_nonneg (lionsExistenceTestEnergyEmbedding U ε T hLip ⟨φ, hφ⟩),
    Real.sqrt_nonneg S]

set_option maxHeartbeats 400000 in
set_option linter.style.haveILetI false in
private theorem lionsExistenceFormIntegral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (γ ε T : ℝ) (hLip : LocallyLipschitz U)
    (H : Submodule ℝ (lionsExistencePairLp U ε T))
    (κ : GKEK.Phase d → ℝ) (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (h : H) (φ : lionsExistencePhi U ε T hLip) :
    lionsExistenceBilinearForm U ε T H hLip γ κ hκ h φ =
      ∫ t in Ioo 0 T, ∫ x,
        (lionsExistenceGraphFunctionProjection U ε T H h) (t, x) *
          lionsExistenceShiftedOperator U γ ε κ
            (Classical.choose φ.2).1 (t, x)
        ∂GKEK.gibbs U ε ∂volume := by
  let μ := lionsExistenceStripMeasure U ε T
  let ψ := Classical.choose φ.2
  have hψ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ = φ.1 :=
    Classical.choose_spec φ.2
  let opMem := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ ψ.1 ψ.2
  let op := lionsExistenceShiftedOperator U γ ε κ ψ.1
  have hfunMem : MemLp (fun z : ℝ × GKEK.Phase d =>
      (lionsExistenceGraphFunctionProjection U ε T H h) z) 2 μ := by
    exact Lp.memLp (lionsExistenceGraphFunctionProjection U ε T H h)
  have hfunClass : hfunMem.toLp
      (fun z : ℝ × GKEK.Phase d =>
        (lionsExistenceGraphFunctionProjection U ε T H h) z) =
      lionsExistenceGraphFunctionProjection U ε T H h := by
    apply Lp.ext
    exact hfunMem.coeFn_toLp
  letI lionsExistenceFormTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI lionsExistenceFormGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  have hopLp : lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ φ =
      opMem.toLp op := by
    rfl
  change inner ℝ (lionsExistenceGraphFunctionProjection U ε T H h)
      (lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ φ) = _
  calc
    inner ℝ (lionsExistenceGraphFunctionProjection U ε T H h)
        (lionsExistenceOperatorOnPhi U γ ε T hLip κ hκ φ) =
      ∫ z, inner ℝ (lionsExistenceGraphFunctionProjection U ε T H h z)
        (op z) ∂μ := by
        conv_lhs => rw [hopLp, ← hfunClass]
        exact lionsExistenceLpInner μ
          (fun z : ℝ × GKEK.Phase d =>
            (lionsExistenceGraphFunctionProjection U ε T H h) z)
          op hfunMem opMem
    _ = ∫ z, op z * (lionsExistenceGraphFunctionProjection U ε T H h z) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          change inner ℝ (lionsExistenceGraphFunctionProjection U ε T H h z)
            (op z) = op z * (lionsExistenceGraphFunctionProjection U ε T H h z)
          rw [Real.inner_apply]
          ring
    _ = ∫ z, (lionsExistenceGraphFunctionProjection U ε T H h z) * op z ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => mul_comm _ _
    _ = ∫ t in Ioo 0 T, ∫ x,
        (lionsExistenceGraphFunctionProjection U ε T H h) (t, x) * op (t, x)
          ∂GKEK.gibbs U ε ∂volume := by
        simpa [μ, lionsExistenceStripMeasure] using
          integral_prod (fun z : ℝ × GKEK.Phase d =>
            (lionsExistenceGraphFunctionProjection U ε T H h) z * op z)
            (hfunMem.integrable_mul opMem)

set_option linter.style.haveILetI false in
private theorem lionsExistenceSourceIntegral {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (f : GKEK.Phase d → ℝ) (g : ℝ × GKEK.Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hg : MemLp g 2 (lionsExistenceStripMeasure U ε T))
    (φ : lionsExistencePhi U ε T hLip) :
    lionsExistenceSourceFunctional U ε T hLip f g hf hg φ =
      (∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) *
        (Classical.choose φ.2).1 (t, x) ∂GKEK.gibbs U ε ∂volume) +
      ∫ x, f x * (Classical.choose φ.2).1 (0, x) ∂GKEK.gibbs U ε := by
  let μ := lionsExistenceStripMeasure U ε T
  let ψ := Classical.choose φ.2
  have hψ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ = φ.1 :=
    Classical.choose_spec φ.2
  have hmem := lionsExistenceTestMemLp U ε T hLip ψ.1 ψ.2
  have hwgMem : MemLp (fun z : ℝ × GKEK.Phase d => Real.exp (-z.1) * g z) 2 μ :=
    (lionsExistenceExpWeightMemLp U ε T).mul hg
  let wgMem := hwgMem
  have hfunction : lionsExistenceFunctionOnPhi U ε T hLip φ =
      lionsExistenceTestFunctionLp U ε T hLip ψ := by
    change (lionsExistencePairFunctionProjection U ε T).comp
        ((lionsExistenceEnergyPairProjection U ε T).comp
          ((lionsExistencePhi U ε T hLip).subtypeL.toLinearMap)) φ = _
    change (lionsExistencePairFunctionProjection U ε T)
        (lionsExistenceEnergyPairProjection U ε T φ.1) = _
    rw [← hψ]
    rfl
  have htrace : lionsExistenceTraceOnPhi U ε T hLip φ =
      lionsExistenceTestTraceLp U ε T hLip ψ := by
    change (lionsExistenceEnergyTraceProjection U ε T)
        ((lionsExistencePhi U ε T hLip).subtypeL φ) = _
    change (lionsExistenceEnergyTraceProjection U ε T φ.1) = _
    rw [← hψ]
    rfl
  have hspaceInner : inner ℝ
      (wgMem.toLp (fun z => Real.exp (-z.1) * g z))
      (lionsExistenceFunctionOnPhi U ε T hLip φ) =
      ∫ z, Real.exp (-z.1) * g z * ψ.1 z ∂μ := by
    rw [hfunction]
    calc
      _ = ∫ z, ψ.1 z * (Real.exp (-z.1) * g z) ∂μ := by
        simpa [lionsExistenceTestFunctionLp, Real.inner_apply] using
          lionsExistenceLpInner μ (fun z => Real.exp (-z.1) * g z) ψ.1 wgMem hmem.1
      _ = ∫ z, Real.exp (-z.1) * g z * ψ.1 z ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by ring
  have htraceInner : inner ℝ (hf.toLp f)
      (lionsExistenceTraceOnPhi U ε T hLip φ) =
      ∫ x, f x * ψ.1 (0, x) ∂GKEK.gibbs U ε := by
    rw [htrace]
    calc
      _ = ∫ x, ψ.1 (0, x) * f x ∂GKEK.gibbs U ε := by
        simpa [lionsExistenceTestTraceLp, Real.inner_apply] using
          lionsExistenceLpInner (GKEK.gibbs U ε) f
            (fun x => ψ.1 (0, x)) hf hmem.2.2
      _ = _ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by ring
  letI lionsExistenceSourceTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI lionsExistenceSourceGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  have hprodInt : Integrable (fun z : ℝ × GKEK.Phase d =>
      Real.exp (-z.1) * g z * ψ.1 z) μ := by
    exact hwgMem.integrable_mul hmem.1
  have hprod : ∫ z, Real.exp (-z.1) * g z * ψ.1 z ∂μ =
      ∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * ψ.1 (t, x)
        ∂GKEK.gibbs U ε ∂volume := by
    simpa [μ, lionsExistenceStripMeasure] using
      (integral_prod (fun z : ℝ × GKEK.Phase d =>
        Real.exp (-z.1) * g z * ψ.1 z) hprodInt)
  change inner ℝ (wgMem.toLp (fun z => Real.exp (-z.1) * g z))
      (lionsExistenceFunctionOnPhi U ε T hLip φ) +
      inner ℝ (hf.toLp f) (lionsExistenceTraceOnPhi U ε T hLip φ) = _
  rw [hspaceInner, htraceInner, hprod]

set_option maxHeartbeats 400000 in
set_option linter.style.haveILetI false in
/-- The whole-space weak existence theorem in L², statement: the shifted coercive problem has a
graph-space solution, and the exponential change of unknown returns a solution of the weighted Lions
weak equation. -/
public theorem lionsExistence {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (g : ℝ × Phase d → ℝ) (κ : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hg : MemLp g 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hκ : EssentiallyBoundedOn volume Set.univ κ)
    (hκnonneg : ∀ᵐ x ∂volume, 0 ≤ κ x) :
    ∃ u : ℝ → Phase d → ℝ,
      GKEK.KineticCauchyGraphSpace U ε T u ∧
      GKEK.LionsWeakForm U γ ε T f g κ u := by
  have _hd : 1 ≤ d := hd
  classical
  let μ := lionsExistenceStripMeasure U ε T
  let D : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ Set.univ
  letI lionsExistenceStripTimeSFinite : SFinite (volume.restrict (Ioo 0 T)) := by
    infer_instance
  letI lionsExistenceStripGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    change SFinite (volume.withDensity _)
    infer_instance
  have hgraphData := lionsGraphClosed U ε T hε hT hLip hU0 hConf
  dsimp only at hgraphData
  rcases hgraphData with ⟨H, hclosed, hcomplete, hpairInner, hpairNorm, hchar,
    hweakChar, hgraphChar⟩
  letI lionsExistenceGraphCompleteSpace : CompleteSpace H := hcomplete
  let Φ := lionsExistencePhi U ε T hLip
  let incl := lionsExistenceInclusion U ε T hLip H hchar
  have hincl := lionsExistenceInclusionBound U ε T hLip H hchar
  let E := lionsExistenceBilinearForm U ε T H hLip γ κ hκ
  let ell := lionsExistenceSourceFunctional U ε T hLip f g hf hg
  let α := min (1 / 2) (γ * ε)
  let Λ := (eLpNorm g 2 μ).toReal + (eLpNorm f 2 (GKEK.gibbs U ε)).toReal
  have hα : 0 < α := by
    exact lionsVariationalAlphaPositive γ ε hγ hε
  have hΛ : 0 ≤ Λ := by
    dsimp [Λ]
    positivity
  have hell : ∀ φ : Φ, |ell φ| ≤ Λ * ‖φ‖ := by
    intro φ
    let ψ := Classical.choose φ.2
    have hψ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ = φ.1 :=
      Classical.choose_spec φ.2
    have hvar := lionsVariationalBounds U γ ε T hγ hε hT hLip hU0 hConf
      f g κ hf hg hκ hκnonneg ψ.1 ψ.2
    dsimp only at hvar
    rcases hvar with ⟨α', hα', hαpos', hsourceBound, hcont', henergy', hcoercive'⟩
    have hsource := lionsExistenceSourceIntegral U ε T hLip f g hf hg φ
    have hnorm := lionsExistenceEnergyNorm U ε T hLip ψ.1 ψ.2
    have hphiNorm : ‖φ‖ = Real.sqrt
        ((∫ t in Ioo 0 T, ∫ x,
          ψ.1 (t, x) ^ 2 + ‖GKEK.gradP ψ.1 (t, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, ψ.1 (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
      change ‖φ.1‖ = _
      rw [← hψ]
      exact hnorm
    calc
      |ell φ| = |(∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) *
          ψ.1 (t, x) ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, f x * ψ.1 (0, x) ∂GKEK.gibbs U ε| := by rw [hsource]
      _ ≤ Λ * Real.sqrt
          ((∫ t in Ioo 0 T, ∫ x,
            ψ.1 (t, x) ^ 2 + ‖GKEK.gradP ψ.1 (t, x)‖ ^ 2
              ∂GKEK.gibbs U ε ∂volume) +
            ∫ x, ψ.1 (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
        simpa [Λ] using hsourceBound
      _ = Λ * ‖φ‖ := by rw [← hphiNorm]
  have hEcont : ∀ φ : Φ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ h : H, |E h φ| ≤ C * ‖h‖ := by
    intro φ
    let ψ := Classical.choose φ.2
    have hψ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ = φ.1 :=
      Classical.choose_spec φ.2
    have hvar := lionsVariationalBounds U γ ε T hγ hε hT hLip hU0 hConf
      f g κ hf hg hκ hκnonneg ψ.1 ψ.2
    dsimp only at hvar
    rcases hvar with ⟨α', hα', hαpos', hsourceBound, hcont', henergy', hcoercive'⟩
    obtain ⟨Cφ, hCφ, hoperatorBound⟩ := hcont'
    refine ⟨Cφ, hCφ, ?_⟩
    intro h
    let hfun := lionsExistenceGraphFunctionProjection U ε T H h
    have hfunMem : MemLp (fun z : ℝ × Phase d => hfun z) 2 μ := Lp.memLp hfun
    have hclass : hfunMem.toLp (fun z => hfun z) = hfun := by
      apply Lp.ext
      exact hfunMem.coeFn_toLp
    have hnorm : (eLpNorm (fun z : ℝ × Phase d => hfun z) 2 μ).toReal = ‖hfun‖ := by
      have hnorm' := Lp.norm_toLp (fun z => hfun z) hfunMem
      rw [hclass] at hnorm'
      exact hnorm'.symm
    have hprojectionBound : ‖hfun‖ ≤ ‖h‖ := by
      simpa [hfun, lionsExistenceGraphFunctionProjection] using
        lionsExistencePairFunctionProjectionNormLe U ε T (h : lionsExistencePairLp U ε T)
    have hbound := hoperatorBound (fun z => hfun z) hfunMem
    have hform := lionsExistenceFormIntegral U γ ε T hLip H κ hκ h φ
    calc
      |E h φ| = |∫ t in Ioo 0 T, ∫ x, hfun (t, x) *
          lionsExistenceShiftedOperator U γ ε κ ψ.1 (t, x)
            ∂GKEK.gibbs U ε ∂volume| := by rw [hform]
      _ ≤ Cφ * (eLpNorm (fun z => hfun z) 2 μ).toReal := hbound
      _ = Cφ * ‖hfun‖ := by rw [hnorm]
      _ ≤ Cφ * ‖h‖ := mul_le_mul_of_nonneg_left hprojectionBound hCφ
  have hcoercive : ∀ φ : Φ, E (incl φ) φ ≥ α * ‖φ‖ ^ 2 := by
    intro φ
    let ψ := Classical.choose φ.2
    have hψ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ = φ.1 :=
      Classical.choose_spec φ.2
    have hvar := lionsVariationalBounds U γ ε T hγ hε hT hLip hU0 hConf
      f g κ hf hg hκ hκnonneg ψ.1 ψ.2
    dsimp only at hvar
    rcases hvar with ⟨α', hα', hαpos', hsourceBound, hcont', henergy', hcoercive'⟩
    have hnorm := lionsExistenceEnergyNorm U ε T hLip ψ.1 ψ.2
    have hphiNorm : ‖φ‖ = Real.sqrt
        ((∫ t in Ioo 0 T, ∫ x,
          ψ.1 (t, x) ^ 2 + ‖GKEK.gradP ψ.1 (t, x)‖ ^ 2
            ∂GKEK.gibbs U ε ∂volume) +
          ∫ x, ψ.1 (0, x) ^ 2 ∂GKEK.gibbs U ε) := by
      change ‖φ.1‖ = _
      rw [← hψ]
      exact hnorm
    have hfunction :
        lionsExistenceGraphFunctionProjection U ε T H (incl φ) =
          lionsExistenceTestFunctionLp U ε T hLip ψ := by
      change lionsExistencePairFunctionProjection U ε T
        (lionsExistenceEnergyPairProjection U ε T φ.1) = _
      rw [← hψ]
      rfl
    have htestmem := lionsExistenceTestMemLp U ε T hLip ψ.1 ψ.2
    have hfunAE : (fun z : ℝ × Phase d =>
        (lionsExistenceGraphFunctionProjection U ε T H (incl φ)) z) =ᵐ[μ] ψ.1 := by
      rw [hfunction]
      exact htestmem.1.coeFn_toLp
    have hOpMem := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ ψ.1 ψ.2
    have hproductAE :
        ∫ z, (lionsExistenceGraphFunctionProjection U ε T H (incl φ)) z *
          lionsExistenceShiftedOperator U γ ε κ ψ.1 z ∂μ =
        ∫ z, ψ.1 z * lionsExistenceShiftedOperator U γ ε κ ψ.1 z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfunAE] with z hz
      rw [hz]
    have hfunMem := Lp.memLp (lionsExistenceGraphFunctionProjection U ε T H (incl φ))
    have hform : E (incl φ) φ =
        ∫ t in Ioo 0 T, ∫ x, ψ.1 (t, x) *
          lionsExistenceShiftedOperator U γ ε κ ψ.1 (t, x)
            ∂GKEK.gibbs U ε ∂volume := by
      rw [lionsExistenceFormIntegral U γ ε T hLip H κ hκ (incl φ) φ]
      calc
        _ = ∫ z, (lionsExistenceGraphFunctionProjection U ε T H (incl φ)) z *
            lionsExistenceShiftedOperator U γ ε κ ψ.1 z ∂μ := by
          symm
          simpa [lionsExistenceStripMeasure] using integral_prod _
            (hfunMem.integrable_mul hOpMem)
        _ = ∫ z, ψ.1 z * lionsExistenceShiftedOperator U γ ε κ ψ.1 z ∂μ := hproductAE
        _ = ∫ t in Ioo 0 T, ∫ x, ψ.1 (t, x) *
            lionsExistenceShiftedOperator U γ ε κ ψ.1 (t, x)
              ∂GKEK.gibbs U ε ∂volume := by
          simpa [lionsExistenceStripMeasure] using integral_prod _
            (htestmem.1.integrable_mul hOpMem)
    rw [hform, hphiNorm]
    simpa [lionsExistenceShiftedOperator, α, hα'] using hcoercive'

  obtain ⟨v, hvbound, hvEquation⟩ := lionsRepresentation incl hincl E hEcont
    α hα hcoercive ell Λ hΛ hell
  let pair : lionsExistencePairLp U ε T := v
  let a := lionsExistencePairFunctionProjection U ε T pair
  let b := (WithLp.equiv 2 _ pair).2
  have hpair : WithLp.toLp 2 (a, b) = pair := by
    apply (WithLp.equiv 2 _).injective
    ext
    · rfl
    · rfl
  have hpairMem : WithLp.toLp 2 (a, b) ∈ H := by
    rw [hpair]
    exact v.2
  rcases (hchar a b).1 hpairMem with ⟨w, G, hw, hG, ha, hb, hweak⟩
  have hpairWitness : pair = WithLp.toLp 2 (hw.toLp w, hG.toLp G) := by
    rw [← hpair, ha, hb]
  let vSol : ℝ → Phase d → ℝ := fun t x => w (t, x)
  have hvRep : Function.uncurry vSol = w := by
    funext z
    rfl
  have hvMem : MemLp (Function.uncurry vSol) 2 μ := by
    simpa only [hvRep] using hw
  have hvLp : hvMem.toLp (Function.uncurry vSol) = hw.toLp w := by
    apply Lp.ext
    filter_upwards [hvMem.coeFn_toLp, hw.coeFn_toLp] with z hz₁ hz₂
    rw [hz₁, hz₂, hvRep]
  have hgraphV : GKEK.KineticCauchyGraphSpace U ε T vSol := by
    apply (hgraphChar vSol).2
    refine ⟨G, hvMem, hG, hweak, ?_⟩
    rw [hvLp, ← hpairWitness]
    exact v.2
  have hfunV : lionsExistenceGraphFunctionProjection U ε T H v = hw.toLp w := by
    change a = hw.toLp w
    exact ha
  have hfunAE : (fun z : ℝ × Phase d =>
      (lionsExistenceGraphFunctionProjection U ε T H v) z) =ᵐ[μ] w := by
    rw [hfunV]
    exact hw.coeFn_toLp
  have hshifted : ∀ ψ : ℝ × Phase d → ℝ,
      GKEK.IsFiniteStripCauchyTest T ψ →
      ∫ t in Ioo 0 T, ∫ x, vSol t x *
        lionsExistenceShiftedOperator U γ ε κ ψ (t, x)
          ∂GKEK.gibbs U ε ∂volume =
      (∫ t in Ioo 0 T, ∫ x, Real.exp (-t) * g (t, x) * ψ (t, x)
        ∂GKEK.gibbs U ε ∂volume) +
      ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
    intro ψ hψ
    let φ : Φ := ⟨lionsExistenceTestEnergyEmbedding U ε T hLip ⟨ψ, hψ⟩,
      ⟨⟨ψ, hψ⟩, rfl⟩⟩
    have hrepr := hvEquation φ
    have hform := lionsExistenceFormIntegral U γ ε T hLip H κ hκ v φ
    have hsource := lionsExistenceSourceIntegral U ε T hLip f g hf hg φ
    rw [hform, hsource] at hrepr
    let ψ₀ := Classical.choose φ.2
    have hψ₀ : lionsExistenceTestEnergyEmbedding U ε T hLip ψ₀ = φ.1 :=
      Classical.choose_spec φ.2
    have henergy : lionsExistenceTestEnergyEmbedding U ε T hLip ψ₀ =
        lionsExistenceTestEnergyEmbedding U ε T hLip ⟨ψ, hψ⟩ := by
      rw [hψ₀]
    have hOpEq := lionsExistenceShiftedOperatorEqOn U γ ε T hLip
      ψ₀.1 ψ ψ₀.2 hψ henergy κ
    have hfunction : lionsExistenceTestFunctionLp U ε T hLip ψ₀ =
        lionsExistenceTestFunctionLp U ε T hLip ⟨ψ, hψ⟩ := by
      let F := (lionsExistencePairFunctionProjection U ε T).comp
        (lionsExistenceEnergyPairProjection U ε T)
      have h := congrArg F henergy
      change lionsExistenceTestFunctionLp U ε T hLip ψ₀ =
        lionsExistenceTestFunctionLp U ε T hLip ⟨ψ, hψ⟩ at h
      exact h
    have htrace : lionsExistenceTestTraceLp U ε T hLip ψ₀ =
        lionsExistenceTestTraceLp U ε T hLip ⟨ψ, hψ⟩ := by
      have h := congrArg (lionsExistenceEnergyTraceProjection U ε T) henergy
      change lionsExistenceTestTraceLp U ε T hLip ψ₀ =
        lionsExistenceTestTraceLp U ε T hLip ⟨ψ, hψ⟩ at h
      exact h
    have hmem₀ := lionsExistenceTestMemLp U ε T hLip ψ₀.1 ψ₀.2
    have hmemψ := lionsExistenceTestMemLp U ε T hLip ψ hψ
    have hfunctionLp : hmem₀.1.toLp ψ₀.1 = hmemψ.1.toLp ψ := by
      simpa [lionsExistenceTestFunctionLp] using hfunction
    have hfunctionAE : ψ₀.1 =ᵐ[μ] ψ :=
      (MemLp.toLp_eq_toLp_iff hmem₀.1 hmemψ.1).1 hfunctionLp
    have htraceLp : hmem₀.2.2.toLp (fun x => ψ₀.1 (0, x)) =
        hmemψ.2.2.toLp (fun x => ψ (0, x)) := by
      simpa [lionsExistenceTestTraceLp] using htrace
    have htraceAE : (fun x => ψ₀.1 (0, x)) =ᵐ[GKEK.gibbs U ε]
        (fun x => ψ (0, x)) :=
      (MemLp.toLp_eq_toLp_iff hmem₀.2.2 hmemψ.2.2).1 htraceLp
    have hchosenOpTime :
        (∫ t in Ioo 0 T, ∫ x,
          (lionsExistenceGraphFunctionProjection U ε T H v) (t, x) *
            lionsExistenceShiftedOperator U γ ε κ ψ₀.1 (t, x)
              ∂GKEK.gibbs U ε ∂volume) =
        ∫ t in Ioo 0 T, ∫ x,
          (lionsExistenceGraphFunctionProjection U ε T H v) (t, x) *
            lionsExistenceShiftedOperator U γ ε κ ψ (t, x)
              ∂GKEK.gibbs U ε ∂volume := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        exact congrArg
          (fun y => (lionsExistenceGraphFunctionProjection U ε T H v) (t, x) * y)
          (hOpEq ⟨ht, Set.mem_univ x⟩)
    have wgMem : MemLp (fun z : ℝ × Phase d => Real.exp (-z.1) * g z) 2 μ :=
      (lionsExistenceExpWeightMemLp U ε T).mul hg
    have hsourceInt₀ : Integrable
        (fun z : ℝ × Phase d => Real.exp (-z.1) * g z * ψ₀.1 z) μ := by
      exact wgMem.integrable_mul hmem₀.1
    have hsourceIntψ : Integrable
        (fun z : ℝ × Phase d => Real.exp (-z.1) * g z * ψ z) μ := by
      exact wgMem.integrable_mul hmemψ.1
    have hsourceTime :
        (∫ t in Ioo 0 T, ∫ x,
          Real.exp (-t) * g (t, x) * ψ₀.1 (t, x)
            ∂GKEK.gibbs U ε ∂volume) =
        ∫ t in Ioo 0 T, ∫ x,
          Real.exp (-t) * g (t, x) * ψ (t, x)
            ∂GKEK.gibbs U ε ∂volume := by
      calc
        _ = ∫ z, Real.exp (-z.1) * g z * ψ₀.1 z ∂μ := by
          symm
          simpa [μ, lionsExistenceStripMeasure] using
            integral_prod _ hsourceInt₀
        _ = ∫ z, Real.exp (-z.1) * g z * ψ z ∂μ := by
          apply integral_congr_ae
          filter_upwards [hfunctionAE] with z hz
          rw [hz]
        _ = _ := by
          simpa [μ, lionsExistenceStripMeasure] using
            integral_prod _ hsourceIntψ
    have hsourceTrace :
        (∫ x, f x * ψ₀.1 (0, x) ∂GKEK.gibbs U ε) =
        ∫ x, f x * ψ (0, x) ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards [htraceAE] with x hx
      rw [hx]
    have hopMem := lionsExistenceShiftedOperatorMemLp U γ ε T hLip κ hκ ψ hψ
    have hleftInt : Integrable (fun z : ℝ × Phase d =>
        (lionsExistenceGraphFunctionProjection U ε T H v) z *
          lionsExistenceShiftedOperator U γ ε κ ψ z) μ :=
      (Lp.memLp (lionsExistenceGraphFunctionProjection U ε T H v)).integrable_mul hopMem
    have hrightInt : Integrable (fun z : ℝ × Phase d =>
        w z * lionsExistenceShiftedOperator U γ ε κ ψ z) μ :=
      hw.integrable_mul hopMem
    have hprodEq : ∫ z,
        (lionsExistenceGraphFunctionProjection U ε T H v) z *
          lionsExistenceShiftedOperator U γ ε κ ψ z ∂μ =
        ∫ z, w z * lionsExistenceShiftedOperator U γ ε κ ψ z ∂μ := by
      apply integral_congr_ae
      filter_upwards [hfunAE] with z hz
      rw [hz]
    have hiterEq :
        ∫ t in Ioo 0 T, ∫ x,
          (lionsExistenceGraphFunctionProjection U ε T H v) (t, x) *
            lionsExistenceShiftedOperator U γ ε κ ψ (t, x)
              ∂GKEK.gibbs U ε ∂volume =
        ∫ t in Ioo 0 T, ∫ x, w (t, x) *
          lionsExistenceShiftedOperator U γ ε κ ψ (t, x)
            ∂GKEK.gibbs U ε ∂volume := by
      calc
        _ = ∫ z, (lionsExistenceGraphFunctionProjection U ε T H v) z *
            lionsExistenceShiftedOperator U γ ε κ ψ z ∂μ := by
          symm
          simpa [lionsExistenceStripMeasure] using integral_prod _ hleftInt
        _ = ∫ z, w z * lionsExistenceShiftedOperator U γ ε κ ψ z ∂μ := hprodEq
        _ = _ := by
          simpa [lionsExistenceStripMeasure] using integral_prod _ hrightInt
    rw [hchosenOpTime, hsourceTime, hsourceTrace, hiterEq] at hrepr
    simpa [vSol] using hrepr
  let u : ℝ → Phase d → ℝ := fun t x => Real.exp t * vSol t x
  have huGraph : GKEK.KineticCauchyGraphSpace U ε T u :=
    ((lionsExponentialShift U γ ε T hγ hε hT hLip hU0 hConf u vSol f g κ hf hg hκ
      hκnonneg (by intro t x; rfl)).2.1 vSol).mp hgraphV
  have huWeak : GKEK.LionsWeakForm U γ ε T f g κ u := by
    have hshift := (lionsExponentialShift U γ ε T hγ hε hT hLip hU0 hConf
      u vSol f g κ hf hg hκ hκnonneg (by intro t x; rfl)).1 hgraphV
    exact hshift.mpr hshifted
  exact ⟨u, huGraph, huWeak⟩

end GKEK.Internal.Cauchy

end
