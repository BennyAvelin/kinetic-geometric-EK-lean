/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCutoffApproximation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCauchyCutoff
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Hamiltonian cutoff tests for the comparison inequality
-/

set_option linter.style.haveILetI false
set_option linter.unusedVariables false

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff Laplacian

namespace GKEK.Internal.Cauchy

private theorem comparisonHamiltonianTestProfile :
    let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
    ContDiff ℝ ∞ χ₀ ∧ Antitone χ₀ ∧
      (∀ s, 0 ≤ s → 0 ≤ χ₀ s ∧ χ₀ s ≤ 1) ∧
      (∀ s, s ∈ Icc (0 : ℝ) 1 → χ₀ s = 1) ∧
      (∀ s, 2 ≤ s → χ₀ s = 0) := by
  dsimp only
  let χ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  have hχsmooth : ContDiff ℝ ∞ χ := by
    dsimp [χ]
    exact contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hχmono : Antitone χ := by
    intro a b hab
    dsimp [χ]
    exact sub_le_sub_left
      (Real.smoothTransition.monotone (sub_le_sub_right hab 1)) _
  have hχrange : ∀ s, 0 ≤ s → 0 ≤ χ s ∧ χ s ≤ 1 := by
    intro s _
    constructor <;> dsimp [χ] <;>
      linarith [Real.smoothTransition.le_one (s - 1),
        Real.smoothTransition.nonneg (s - 1)]
  have hχone : ∀ s, s ∈ Icc (0 : ℝ) 1 → χ s = 1 := by
    intro s hs
    simp [χ, Real.smoothTransition.zero_of_nonpos, sub_nonpos.mpr hs.2]
  have hχzero : ∀ s, 2 ≤ s → χ s = 0 := by
    intro s hs
    have h : 1 ≤ s - 1 := by linarith
    simp [χ, Real.smoothTransition.one_of_one_le h]
  exact ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩

private theorem comparisonHamiltonianTestKernel {d : ℕ} :
    ∃ ϑ : Pos d → ℝ,
      ContDiff ℝ ∞ ϑ ∧ HasCompactSupport ϑ ∧ (∀ q, 0 ≤ ϑ q) ∧
      (∀ q, ϑ (-q) = ϑ q) ∧ tsupport ϑ ⊆ Metric.closedBall 0 1 ∧
      (∫ q, ϑ q ∂volume) = 1 := by
  let b : ContDiffBump (0 : Pos d) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ϑ : Pos d → ℝ := b.normed volume
  have hts : tsupport ϑ = Metric.closedBall (0 : Pos d) 1 := by
    rw [show ϑ = b.normed volume by rfl]
    rw [ContDiffBump.tsupport_normed_eq]
  refine ⟨ϑ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContDiffBump.contDiff_normed b
  · exact ContDiffBump.hasCompactSupport_normed b
  · intro q
    exact ContDiffBump.nonneg_normed b q
  · intro q
    exact ContDiffBump.normed_neg b q
  · rw [hts]
  · exact ContDiffBump.integral_normed b

private theorem comparisonHamiltonianTestGradientCoord {d : ℕ}
    (f : Pos d → ℝ) (x : Pos d) (i : Fin d) :
    fderiv ℝ f x (EuclideanSpace.single i 1) = (gradient f x).ofLp i := by
  calc
    fderiv ℝ f x (EuclideanSpace.single i 1) =
        inner ℝ (gradient f x) (EuclideanSpace.single i (1 : ℝ)) :=
      (inner_gradient_left (f := f) (x := x)
        (y := EuclideanSpace.single i (1 : ℝ))).symm
    _ = (gradient f x).ofLp i := by
      rw [EuclideanSpace.inner_single_right]
      simp

private theorem comparisonHamiltonianTestGradQConstMul {d : ℕ}
    (c : ℝ) (χ : Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (x : Phase d) :
    GKEK.gradQ (fun z => c * χ z.2) (t, x) =
      c • GKEK.gradQ (fun z => χ z.2) (t, x) := by
  ext i
  change (gradient (fun q => c * χ (Phase.mk q x.p)) x.q).ofLp i =
    (c • gradient (fun q => χ (Phase.mk q x.p)) x.q).ofLp i
  let f : Pos d → ℝ := fun q => χ (Phase.mk q x.p)
  have hm : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q x.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, x.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hf : DifferentiableAt ℝ f x.q := by
    have h := hχ.comp hm
    exact (h.contDiffAt.differentiableAt (by norm_num))
  calc
    _ = fderiv ℝ (fun q => c * f q) x.q (EuclideanSpace.single i 1) :=
      (comparisonHamiltonianTestGradientCoord (fun q => c * f q) x.q i).symm
    _ = (c • fderiv ℝ f x.q) (EuclideanSpace.single i 1) := by
      rw [fderiv_const_mul hf]
    _ = c * fderiv ℝ f x.q (EuclideanSpace.single i 1) := by simp
    _ = c * (gradient f x.q).ofLp i := by
      rw [comparisonHamiltonianTestGradientCoord]
    _ = _ := by simp [f]

private theorem comparisonHamiltonianTestGradPConstMul {d : ℕ}
    (c : ℝ) (χ : Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (t : ℝ) (x : Phase d) :
    GKEK.gradP (fun z => c * χ z.2) (t, x) =
      c • GKEK.gradP (fun z => χ z.2) (t, x) := by
  ext i
  change (gradient (fun p => c * χ (Phase.mk x.q p)) x.p).ofLp i =
    (c • gradient (fun p => χ (Phase.mk x.q p)) x.p).ofLp i
  let f : Pos d → ℝ := fun p => χ (Phase.mk x.q p)
  have hm : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hf : DifferentiableAt ℝ f x.p := by
    have h := hχ.comp hm
    exact h.contDiffAt.differentiableAt (by norm_num)
  calc
    _ = fderiv ℝ (fun p => c * f p) x.p (EuclideanSpace.single i 1) :=
      (comparisonHamiltonianTestGradientCoord (fun p => c * f p) x.p i).symm
    _ = (c • fderiv ℝ f x.p) (EuclideanSpace.single i 1) := by
      rw [fderiv_const_mul hf]
    _ = c * fderiv ℝ f x.p (EuclideanSpace.single i 1) := by simp
    _ = c * (gradient f x.p).ofLp i := by
      rw [comparisonHamiltonianTestGradientCoord]
    _ = _ := by simp [f]

private theorem comparisonHamiltonianTestLapPConstMul {d : ℕ}
    (c : ℝ) (χ : Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (z : ℝ × Phase d) :
    GKEK.lapP (fun w => c * χ w.2) z =
      c * GKEK.lapP (fun w => χ w.2) z := by
  let f : Pos d → ℝ := fun p => χ (Phase.mk z.2.q p)
  have hf : ContDiff ℝ ∞ f := by
    have hm : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk z.2.q p) := by
      change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (z.2.q, p))
      exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
    exact hχ.comp hm
  have hf2 : ContDiffAt ℝ 2 f z.2.p :=
    (hf.contDiffAt (x := z.2.p)).of_le (by norm_num)
  have hsmul : (fun p : Pos d => c * f p) = c • f := by
    funext p
    simp
  change Δ (fun p => c * f p) z.2.p = c * Δ f z.2.p
  rw [hsmul]
  simpa [smul_eq_mul] using
    (InnerProductSpace.laplacian_smul (𝕜 := ℝ) c hf2)

private theorem comparisonHamiltonianTestProductRules {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (η : ℝ → ℝ) (χ : Phase d → ℝ)
    (hχ : ContDiff ℝ ∞ χ)
    (z : ℝ × Phase d) :
    GKEK.dT (fun w => η w.1 * χ w.2) z = deriv η z.1 * χ z.2 ∧
      GKEK.adjOp U γ ε (fun w => η w.1 * χ w.2) z =
        η z.1 * GKEK.adjOp U γ ε (fun w => χ w.2) (0, z.2) := by
  constructor
  · simp [GKEK.dT]
  · have hq := comparisonHamiltonianTestGradQConstMul (η z.1) χ hχ z.1 z.2
    have hp := comparisonHamiltonianTestGradPConstMul (η z.1) χ hχ z.1 z.2
    have hlap := comparisonHamiltonianTestLapPConstMul (η z.1) χ hχ z
    have hq' : GKEK.gradQ (fun w => η w.1 * χ w.2) z =
        η z.1 • GKEK.gradQ (fun w => χ w.2) z := by
      change gradient (fun q => η z.1 * χ (Phase.mk q z.2.p)) z.2.q =
        η z.1 • gradient (fun q => χ (Phase.mk q z.2.p)) z.2.q at hq ⊢
      exact hq
    have hp' : GKEK.gradP (fun w => η w.1 * χ w.2) z =
        η z.1 • GKEK.gradP (fun w => χ w.2) z := by
      change gradient (fun p => η z.1 * χ (Phase.mk z.2.q p)) z.2.p =
        η z.1 • gradient (fun p => χ (Phase.mk z.2.q p)) z.2.p at hp ⊢
      exact hp
    have hlap' : GKEK.lapP (fun w => η w.1 * χ w.2) z =
        η z.1 * GKEK.lapP (fun w => χ w.2) z := by
      change Δ (fun p => η z.1 * χ (Phase.mk z.2.q p)) z.2.p = _
      exact hlap
    have htime : GKEK.adjOp U γ ε (fun w => χ w.2) z =
        GKEK.adjOp U γ ε (fun w => χ w.2) (0, z.2) := by cases z; rfl
    rw [← htime]
    unfold GKEK.adjOp
    rw [hq', hp', hlap']
    simp only [inner_smul_right]
    ring

private theorem comparisonHamiltonianTestAdmissible {d : ℕ}
    (T : ℝ) (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηT : tsupport η ⊆ Ioo 0 T) (hη0 : ∀ t, 0 ≤ η t)
    (χ : Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ)
    (hχ0 : ∀ x, 0 ≤ χ x)
    (K : Set (Phase d)) (hK : IsCompact K) (hχK : tsupport χ ⊆ K) :
    let ψ : ℝ × Phase d → ℝ := fun z => η z.1 * χ z.2
    IsSmoothCompactTimePhaseTest ψ ∧ tsupport ψ ⊆ Ioo 0 T ×ˢ Set.univ ∧
      (∀ z, 0 ≤ ψ z) := by
  dsimp only
  let ψ : ℝ × Phase d → ℝ := fun z => η z.1 * χ z.2
  let ηlift : ℝ × Phase d → ℝ := fun z => η z.1
  let χlift : ℝ × Phase d → ℝ := fun z => χ z.2
  have htsηlift : tsupport ηlift ⊆ {z : ℝ × Phase d | z.1 ∈ tsupport η} := by
    have hsupp : Function.support ηlift ⊆ {z : ℝ × Phase d | z.1 ∈ tsupport η} := by
      intro z hz
      change η z.1 ≠ 0 at hz
      exact subset_tsupport η (Function.mem_support.mpr hz)
    exact closure_minimal hsupp
      ((isClosed_tsupport η).preimage continuous_fst)
  have htsψη : tsupport ψ ⊆ {z : ℝ × Phase d | z.1 ∈ tsupport η} := by
    change tsupport (fun z => ηlift z * χlift z) ⊆ _
    exact tsupport_mul_subset_left.trans htsηlift
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    have htime : ContDiff ℝ ∞ (fun z : ℝ × Phase d => η z.1) := by
      fun_prop
    have hphase : ContDiff ℝ ∞ (fun z : ℝ × Phase d => χ z.2) :=
      hχ.1.comp (by fun_prop)
    exact htime.mul hphase
  have hsupp : Function.support ψ ⊆ Icc 0 T ×ˢ K := by
    intro z hz
    have he : η z.1 ≠ 0 := by
      intro hzero
      apply hz
      simp [ψ, hzero]
    have hc : χ z.2 ≠ 0 := by
      intro hzero
      apply hz
      simp [ψ, hzero]
    have ht : z.1 ∈ tsupport η :=
      subset_tsupport η (Function.mem_support.mpr he)
    have hx : z.2 ∈ tsupport χ :=
      subset_tsupport χ (Function.mem_support.mpr hc)
    exact ⟨⟨(hηT ht).1.le, (hηT ht).2.le⟩, hχK hx⟩
  have hcompact : IsCompact (Icc (0 : ℝ) T ×ˢ K) :=
    isCompact_Icc.prod hK
  have hclosed : IsClosed (Icc (0 : ℝ) T ×ˢ K) :=
    isClosed_Icc.prod hK.isClosed
  have hψcompact : HasCompactSupport ψ :=
    hcompact.of_isClosed_subset (isClosed_tsupport ψ)
      (closure_minimal hsupp hclosed)
  have hψnonneg : ∀ z, 0 ≤ ψ z := by
    intro z
    exact mul_nonneg (hη0 z.1) (hχ0 z.2)
  have hψtest : IsSmoothCompactTimePhaseTest ψ := by
    change ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ
    exact ⟨hψsmooth, hψcompact⟩
  have htsψ : tsupport ψ ⊆ Ioo 0 T ×ˢ Set.univ := by
    intro z hz
    exact mem_prod.mpr ⟨hηT (htsψη hz), mem_univ _⟩
  exact ⟨hψtest, by simpa [ψ] using htsψ, hψnonneg⟩

private theorem comparisonHamiltonianTestGaussianIntegrable {d : ℕ} {b : ℝ}
    (hb : 0 < b) : Integrable (fun x : Phase d => Real.exp (-b * ‖x‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  exact (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _).ne'

private theorem comparisonHamiltonianTestPhaseMkSelf {d : ℕ} (x : Phase d) :
    Phase.mk x.q x.p = x := by
  change WithLp.toLp 2 (WithLp.ofLp x) = x
  exact WithLp.toLp_ofLp 2 x

private theorem comparisonHamiltonianTestGradQCongr {d : ℕ}
    {f g : Phase d → ℝ} {x : Phase d} (h : f =ᶠ[𝓝 x] g) :
    GKEK.gradQ (fun z => f z.2) (0, x) = GKEK.gradQ (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun q : Pos d => Phase.mk q x.p) x.q := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change ContinuousAt (fun q : Pos d => e.symm (q, x.p)) x.q
    fun_prop
  have hmap : Tendsto (fun q : Pos d => Phase.mk q x.p) (𝓝 x.q) (𝓝 x) := by
    simpa [comparisonHamiltonianTestPhaseMkSelf] using hc.tendsto
  have hslice : (fun q : Pos d => f (Phase.mk q x.p)) =ᶠ[𝓝 x.q]
      (fun q => g (Phase.mk q x.p)) := hmap.eventually h
  change gradient (fun q => f (Phase.mk q x.p)) x.q =
    gradient (fun q => g (Phase.mk q x.p)) x.q
  unfold gradient
  rw [hslice.fderiv_eq]

private theorem comparisonHamiltonianTestGradPCongr {d : ℕ}
    {f g : Phase d → ℝ} {x : Phase d} (h : f =ᶠ[𝓝 x] g) :
    GKEK.gradP (fun z => f z.2) (0, x) = GKEK.gradP (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun p : Pos d => Phase.mk x.q p) x.p := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change ContinuousAt (fun p : Pos d => e.symm (x.q, p)) x.p
    fun_prop
  have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    simpa [comparisonHamiltonianTestPhaseMkSelf] using hc.tendsto
  have hslice : (fun p : Pos d => f (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun p => g (Phase.mk x.q p)) := hmap.eventually h
  change gradient (fun p => f (Phase.mk x.q p)) x.p =
    gradient (fun p => g (Phase.mk x.q p)) x.p
  unfold gradient
  rw [hslice.fderiv_eq]

private theorem comparisonHamiltonianTestLapPCongr {d : ℕ}
    {f g : Phase d → ℝ} {x : Phase d} (h : f =ᶠ[𝓝 x] g) :
    GKEK.lapP (fun z => f z.2) (0, x) = GKEK.lapP (fun z => g z.2) (0, x) := by
  have hc : ContinuousAt (fun p : Pos d => Phase.mk x.q p) x.p := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change ContinuousAt (fun p : Pos d => e.symm (x.q, p)) x.p
    fun_prop
  have hmap : Tendsto (fun p : Pos d => Phase.mk x.q p) (𝓝 x.p) (𝓝 x) := by
    simpa [comparisonHamiltonianTestPhaseMkSelf] using hc.tendsto
  have hslice : (fun p : Pos d => f (Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun p => g (Phase.mk x.q p)) := hmap.eventually h
  have hsecond := (hslice.iteratedFDeriv ℝ 2).self_of_nhds
  rw [GKEK.lapP, GKEK.lapP, TauCeti.laplacian_eq_traceL_iteratedFDeriv,
    TauCeti.laplacian_eq_traceL_iteratedFDeriv, hsecond]

private theorem comparisonHamiltonianTestAdjOpZeroOutsideSupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) {χ : Phase d → ℝ} {x : Phase d}
    (hx : x ∉ tsupport χ) :
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) = 0 := by
  have hχ : χ =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    (notMem_tsupport_iff_eventuallyEq).mp hx
  have hq := comparisonHamiltonianTestGradQCongr hχ
  have hp := comparisonHamiltonianTestGradPCongr hχ
  have hlap := comparisonHamiltonianTestLapPCongr hχ
  unfold GKEK.adjOp
  rw [hq, hp, hlap]
  simp [GKEK.gradQ, GKEK.gradP, GKEK.lapP]

private theorem comparisonHamiltonianTestEPLiftSndL2 {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [SFinite ν] {g : β → ℝ} (hg : MemLp g 2 ν) :
    eLpNorm (fun z : α × β => g z.2) 2 (μ.prod ν) =
      eLpNorm g 2 ν * μ Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) := by
  have hprod : AEStronglyMeasurable (fun z : α × β => g z.2) (μ.prod ν) :=
    (hg.comp_snd μ).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hprod,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp)
      hg.aestronglyMeasurable]
  have hlin : (∫⁻ z : α × β, ‖g z.2‖ₑ ^ (2 : ℝ) ∂μ.prod ν) =
      μ Set.univ * ∫⁻ y, ‖g y‖ₑ ^ (2 : ℝ) ∂ν := by
    simpa using (lintegral_prod_mul (f := fun _ : α => (1 : ℝ≥0∞))
      (g := fun y : β => ‖g y‖ₑ ^ (2 : ℝ)) aemeasurable_const
      (hg.aestronglyMeasurable.eNorm.pow_const _))
  simp only [ENNReal.toReal_ofNat]
  rw [hlin, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / (2 : ℝ) : ℝ))]
  ring

private theorem comparisonHamiltonianTestENNRealMulTendsto {ι : Type*} {l : Filter ι}
    {f : ι → ℝ≥0∞} (hf : Tendsto f l (𝓝 0)) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    Tendsto (fun i => f i * c) l (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ≥0∞ => x * c) 0 :=
    ENNReal.continuousAt_mul_const (a := c) (b := 0) (Or.inl hc)
  change Tendsto ((fun x : ℝ≥0∞ => x * c) ∘ f) l (𝓝 0)
  simpa only [Function.comp_apply, zero_mul] using hcont.tendsto.comp hf

private theorem comparisonHamiltonianTestGibbsFinite {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hConf : QuadraticallyConfined U) :
    IsFiniteMeasure (GKEK.gibbs U ε) := by
  rcases hConf with ⟨c, C, hc, hC, hconf⟩
  let a : ℝ := min c (1 / 2)
  have ha : 0 < a := by
    dsimp [a]
    exact lt_min hc (by norm_num)
  have hhamLower (x : Phase d) : a * ‖x‖ ^ 2 - C ≤ GKEK.ham U x := by
    have hnorm : ‖x‖ ^ 2 = ‖x.q‖ ^ 2 + ‖x.p‖ ^ 2 := by
      simpa [GKEK.Phase.q, GKEK.Phase.p] using WithLp.prod_norm_sq_eq_of_L2 x
    rw [hnorm]
    dsimp [GKEK.ham, a]
    nlinarith [hconf x.q,
      mul_nonneg (sub_nonneg.mpr (min_le_left c (1 / 2))) (sq_nonneg ‖x.q‖),
      mul_nonneg (sub_nonneg.mpr (min_le_right c (1 / 2))) (sq_nonneg ‖x.p‖)]
  have hgaussian : Integrable
      (fun x : Phase d => Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    comparisonHamiltonianTestGaussianIntegrable (div_pos ha hε)
  have hmajor : Integrable (fun x : Phase d =>
      Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2)) :=
    hgaussian.const_mul (Real.exp (C / ε))
  have hdensity : AEStronglyMeasurable (GKEK.gibbsDensity U ε) := by
    have hU : Continuous U := hLip.continuous
    have hq : Continuous (fun x : Phase d => x.q) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
      fun_prop
    have hp : Continuous (fun x : Phase d => x.p) := by
      change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
      fun_prop
    have hham : Continuous (GKEK.ham U) := by
      unfold GKEK.ham
      fun_prop
    have hcont : Continuous (GKEK.gibbsDensity U ε) := by
      unfold GKEK.gibbsDensity
      exact Real.continuous_exp.comp (hham.neg.div_const ε)
    exact hcont.aestronglyMeasurable
  have hρ : Integrable (GKEK.gibbsDensity U ε) := by
    refine hmajor.mono' hdensity (ae_of_all _ fun x => ?_)
    change |Real.exp (-GKEK.ham U x / ε)| ≤ _
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    have hquot := div_le_div_of_nonneg_right (hhamLower x) hε.le
    have hexp : -GKEK.ham U x / ε ≤ C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by
      calc
        -GKEK.ham U x / ε = -(GKEK.ham U x / ε) := by ring
        _ ≤ -((a * ‖x‖ ^ 2 - C) / ε) := neg_le_neg hquot
        _ = C / ε + (-(a / ε)) * ‖x‖ ^ 2 := by ring
    calc
      Real.exp (-GKEK.ham U x / ε) ≤
          Real.exp (C / ε + (-(a / ε)) * ‖x‖ ^ 2) := Real.exp_le_exp.mpr hexp
      _ = Real.exp (C / ε) * Real.exp (-(a / ε) * ‖x‖ ^ 2) := by rw [Real.exp_add]
  have hmass : GKEK.gibbsTotalMass U ε < ⊤ := by
    rw [show GKEK.gibbsTotalMass U ε =
      ∫⁻ x : Phase d, ENNReal.ofReal (GKEK.gibbsDensity U ε x) by
        simp [GKEK.gibbsTotalMass, GKEK.gibbs, GKEK.gibbsDensity]]
    exact hρ.lintegral_lt_top
  refine ⟨?_⟩
  simpa [GKEK.gibbsTotalMass] using hmass

/-- The comparison step in the proof of Lemma (ca:lem:pde-kinetic-evolution): the nonnegative time
cutoff times the limiting Hamiltonian cutoff is tested in the weighted subsolution inequality. -/
theorem comparisonHamiltonianTest {d : ℕ} (hd : 1 ≤ d) (U : Pos d → ℝ)
    (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (v : ℝ × Phase d → ℝ)
    (hv : EssentiallyBoundedOn volume
      (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) v)
    (hweak : ∀ ψ : ℝ × Phase d → ℝ, IsSmoothCompactTimePhaseTest ψ →
      tsupport ψ ⊆ (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) →
      (∀ z, 0 ≤ ψ z) →
      GibbsWeightedParabolicTestPairing .forward
        (Ioo 0 T ×ˢ (Set.univ : Set (Phase d))) U γ ε v ψ ≤ 0)
    (η : ℝ → ℝ) (hη : ContDiff ℝ ∞ η)
    (hηT : tsupport η ⊆ Ioo 0 T) (hη0 : ∀ t, 0 ≤ η t)
    (R : ℝ) (hR : 0 < R) :
    let χ₀ := fun s : ℝ => 1 - Real.smoothTransition (s - 1)
    (∫ z, v z * (-deriv η z.1 * hamiltonianCutoff χ₀ U R z.2 -
      η z.1 * hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R z.2)
      ∂((volume.restrict (Ioo 0 T)).prod (gibbs U ε))) ≤ 0 := by
  let χ₀ : ℝ → ℝ := fun s => 1 - Real.smoothTransition (s - 1)
  have hprofile := comparisonHamiltonianTestProfile
  dsimp only at hprofile
  rcases hprofile with ⟨hχsmooth, hχmono, hχrange, hχone, hχzero⟩
  obtain ⟨ϑ, hϑsmooth, hϑcompact, hϑnonneg, hϑsymm, hϑsupport, hϑmass⟩ :=
    comparisonHamiltonianTestKernel (d := d)
  let Uj : ℕ → Pos d → ℝ := fun j =>
    smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩
  let χR : Phase d → ℝ := fun x => GKEK.hamiltonianCutoff χ₀ U R x
  let χRj : ℕ → Phase d → ℝ := fun j x => GKEK.hamiltonianCutoff χ₀ (Uj j) R x
  have happ := kineticCutoffApproximation hd U γ ε hγ hε hLip hU0 hConf χ₀
    hχsmooth hχmono hχrange hχone hχzero ϑ hϑsmooth hϑcompact
    hϑnonneg hϑsymm hϑmass R hR
  dsimp only at happ
  rcases happ with ⟨K, hK, hχRK, hχRjK, _hχRjValue, hχuniform, _hgraduniform,
    _htransport, _htransportFormula, _htransportL2, _htransportPairing, _hprofileR⟩
  have hcutL2 := kineticCauchyCutoffStrongL2 hd U γ ε R hγ hε hR
    hLip hU0 hConf χ₀ hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  have hpoint := kineticCauchyCutoffPointwiseIdentity hd U γ ε R hγ hε hR
    hLip hU0 hConf χ₀ hχsmooth hχmono hχrange hχone hχzero
    ϑ hϑsmooth hϑcompact hϑnonneg hϑsymm hϑmass
  let μt : Measure ℝ := volume.restrict (Ioo 0 T)
  let μG : Measure (Phase d) := GKEK.gibbs U ε
  let ν : Measure (ℝ × Phase d) := μt.prod μG
  let D : Set (ℝ × Phase d) := Ioo 0 T ×ˢ (Set.univ : Set (Phase d))
  letI instCauchyComparisonHamiltonianTestTimeFinite : IsFiniteMeasure μt := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top
  letI instCauchyComparisonHamiltonianTestGibbsFinite : IsFiniteMeasure μG :=
    comparisonHamiltonianTestGibbsFinite U ε hε hLip hConf
  letI instCauchyComparisonHamiltonianTestProductFinite : IsFiniteMeasure ν := by
    dsimp [ν]
    infer_instance
  have hGibbsLeVolume : μG ≤ volume := by
    change volume.withDensity (fun x : Phase d =>
      ENNReal.ofReal (Real.exp (-ham U x / ε))) ≤ volume
    calc
      volume.withDensity (fun x : Phase d =>
          ENNReal.ofReal (Real.exp (-ham U x / ε))) ≤
          volume.withDensity (fun _ : Phase d => (1 : ℝ≥0∞)) := by
        apply withDensity_mono (μ := (volume : Measure (Phase d)))
        filter_upwards with x
        apply ENNReal.ofReal_le_one.mpr
        rw [Real.exp_le_one_iff]
        have hham : 0 ≤ ham U x := by
          rw [ham]
          exact add_nonneg (hU0 x.q) (by positivity)
        have hquot : 0 ≤ ham U x / ε := div_nonneg hham hε.le
        have hneg : -ham U x / ε = -(ham U x / ε) := by ring
        rw [hneg]
        linarith
      _ = volume := by
        change volume.withDensity (1 : Phase d → ℝ≥0∞) = volume
        exact withDensity_one
  have hνle : ν ≤ (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) :=
    Measure.prod_mono le_rfl hGibbsLeVolume
  have hrestrictVol : (volume.restrict (Ioo 0 T)).prod (volume : Measure (Phase d)) =
      (volume : Measure (ℝ × Phase d)).restrict D := by
    have h' : (volume.restrict (Ioo 0 T)).prod
        (volume.restrict (Set.univ : Set (Phase d))) =
        (volume : Measure (ℝ × Phase d)).restrict D := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod ℝ (Phase d)]
    simpa [D] using h'
  have hvν : MemLp v ∞ ν := by
    have hv' : MemLp v ∞
        ((volume : Measure (ℝ × Phase d)).restrict D) := by
      simpa [GKEK.EssentiallyBoundedOn] using hv
    rw [← hrestrictVol] at hv'
    exact hv'.mono_measure hνle
  have hUj0 (j : ℕ) (q : Pos d) : 0 ≤ Uj j q := by
    change 0 ≤ smoothedPotential ϑ U ⟨j + 1, Nat.succ_pos j⟩ q
    rw [smoothedPotential]
    exact integral_nonneg fun y =>
      mul_nonneg (mul_nonneg (hU0 (q - y)) (by positivity)) (hϑnonneg _)
  have hχRj0 (j : ℕ) (x : Phase d) : 0 ≤ χRj j x := by
    change 0 ≤ χ₀ (ham (Uj j) x / R)
    exact (hχrange _ (div_nonneg (by
      rw [ham]
      exact add_nonneg (hUj0 j x.q) (by positivity)) hR.le)).1
  let ψj : ℕ → ℝ × Phase d → ℝ := fun j z => η z.1 * χRj j z.2
  let H : Phase d → ℝ :=
    GKEK.hamiltonianCutoffLimitOperatorValue χ₀ U γ ε R
  let opj : ℕ → Phase d → ℝ := fun j x =>
    GKEK.adjOp U γ ε (fun z => χRj j z.2) (0, x)
  have hUcont : Continuous U := hLip.continuous
  have hqcont : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).1)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hpcont : Continuous (Phase.p : Phase d → Pos d) := by
    change Continuous (fun x : Phase d => (WithLp.ofLp x).2)
    exact continuous_snd.comp
      (WithLp.prod_continuous_ofLp (p := 2) (α := Pos d) (β := Pos d))
  have hhamcont : Continuous (ham U) := by
    change Continuous (fun x : Phase d => U x.q + ‖x.p‖ ^ 2 / 2)
    exact (hUcont.comp hqcont).add (((continuous_norm.comp hpcont).pow 2).div_const 2)
  have hχdercont : Continuous (deriv χ₀) :=
    ((contDiff_infty_iff_deriv.mp hχsmooth).2).continuous
  have hχderdercont : Continuous (deriv (deriv χ₀)) :=
    ((contDiff_infty_iff_deriv.mp ((contDiff_infty_iff_deriv.mp hχsmooth).2)).2).continuous
  have hHcont : Continuous H := by
    change Continuous (fun x =>
      γ * deriv χ₀ (ham U x / R) * ((d : ℝ) * ε - ‖x.p‖ ^ 2) / R +
        γ * ε * deriv (deriv χ₀) (ham U x / R) * ‖x.p‖ ^ 2 / R ^ 2)
    fun_prop
  have hHzero : ∀ᵐ x ∂volume, x ∉ K → H x = 0 := by
    filter_upwards [hpoint] with x hx hxK
    have hxnot : x ∉ tsupport χR := by
      intro hxs
      exact hxK (hχRK hxs)
    have hzero := comparisonHamiltonianTestAdjOpZeroOutsideSupport U γ ε hxnot
    have hid : GKEK.adjOp U γ ε (fun z => χR z.2) (0, x) = H x := by
      simpa [H, χR] using hx.2
    rw [hzero] at hid
    exact hid.symm
  have hHindicator : K.indicator H =ᵐ[volume] H := by
    filter_upwards [hHzero] with x hx
    by_cases hxK : x ∈ K
    · simp [hxK]
    · simp [hxK, hx hxK]
  have hKfinite : volume K < ⊤ := hK.measure_lt_top
  have hKrestrictFinite : IsFiniteMeasure (volume.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hKfinite
  letI instCauchyComparisonHamiltonianTestKRestrictFinite :
      IsFiniteMeasure (volume.restrict K) := hKrestrictFinite
  obtain ⟨B, hB⟩ := hK.bddAbove_image hHcont.norm.continuousOn
  let M : ℝ := max B 0
  have hHlocMem : MemLp H 2 (volume.restrict K) := by
    apply memLp_of_bounded (p := (2 : ℝ≥0∞))
    · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hnorm : ‖H x‖ ≤ M := by
        have h : ‖H x‖ ≤ B := hB ⟨x, hx, rfl⟩
        exact h.trans (le_max_left B 0)
      have habs : |H x| ≤ M := by simpa [Real.norm_eq_abs] using hnorm
      exact abs_le.mp habs
    · exact hHcont.aestronglyMeasurable.restrict
  have hHindicatorMem : MemLp (K.indicator H) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2 hHlocMem
  have hHmem : MemLp H 2 volume := hHindicatorMem.congr_norm
    hHcont.aestronglyMeasurable (hHindicator.mono fun x hx => by rw [hx])
  have hηtsIcc : tsupport η ⊆ Icc (0 : ℝ) T := by
    intro t ht
    exact ⟨(hηT ht).1.le, (hηT ht).2.le⟩
  have hηcompact : HasCompactSupport η :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) hηtsIcc
  have hηdcont : Continuous (deriv η) := hη.continuous_deriv (by norm_num)
  have hηtopT : MemLp η ∞ μt :=
    hη.continuous.memLp_top_of_hasCompactSupport hηcompact μt
  have hηdtopT : MemLp (deriv η) ∞ μt :=
    hηdcont.memLp_top_of_hasCompactSupport hηcompact.deriv μt
  have hηliftTop : MemLp (fun z : ℝ × Phase d => η z.1) ∞ ν := by
    simpa [ν, μt, μG] using hηtopT.comp_fst μG
  have hηdliftTop : MemLp (fun z : ℝ × Phase d => deriv η z.1) ∞ ν := by
    simpa [ν, μt, μG] using hηdtopT.comp_fst μG
  let Wη : ℝ × Phase d → ℝ := fun z => v z * η z.1
  let Wd : ℝ × Phase d → ℝ := fun z => v z * deriv η z.1
  have hWηtop : MemLp Wη ∞ ν := by
    change MemLp (v * (fun z : ℝ × Phase d => η z.1)) ∞ ν
    exact hvν.mul hηliftTop
  have hWdtop : MemLp Wd ∞ ν := by
    change MemLp (v * (fun z : ℝ × Phase d => deriv η z.1)) ∞ ν
    exact hvν.mul hηdliftTop
  let gdiff : ℕ → Phase d → ℝ := fun j x => opj j x - H x
  have hphaseNormTendsto : Tendsto (fun j => eLpNorm (gdiff j) 2 μG)
      atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro δ hδ
      obtain ⟨N, hN⟩ := hcutL2 δ hδ
      filter_upwards [eventually_ge_atTop N] with j hj
      have hvol := (hN j hj).2
      have hμ := eLpNorm_mono_measure (p := (2 : ℝ≥0∞)) (gdiff j) hGibbsLeVolume
      simpa [gdiff, opj, χRj, Uj, H] using hμ.trans_lt hvol
  have hdiffMemEventually : ∀ᶠ j : ℕ in atTop, MemLp (gdiff j) 2 μG := by
    obtain ⟨N, hN⟩ := hcutL2 1 (by norm_num)
    filter_upwards [eventually_ge_atTop N] with j hj
    have hnorm := eLpNorm_mono_measure (p := (2 : ℝ≥0∞)) (gdiff j) hGibbsLeVolume
    have hlt := hnorm.trans_lt (by simpa [gdiff, opj, χRj, Uj, H] using (hN j hj).2)
    exact lt_of_lt_of_le hlt (le_of_lt ENNReal.one_lt_top)
  let glift : ℕ → ℝ × Phase d → ℝ := fun j z => gdiff j z.2
  let liftScale : ℝ≥0∞ := μt Set.univ ^ (1 / (2 : ℝ≥0∞).toReal)
  have hgliftNormTendsto : Tendsto (fun j => eLpNorm (glift j) 2 ν)
      atTop (𝓝 0) := by
    have hscaled : Tendsto (fun j => eLpNorm (gdiff j) 2 μG * liftScale)
        atTop (𝓝 0) := by
      have hμtfinite : μt Set.univ < ⊤ := by
        dsimp [μt]
        rw [Measure.restrict_apply_univ]
        exact measure_Ioo_lt_top
      have hscalefin : liftScale < ⊤ := by
        dsimp [liftScale]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hμtfinite.ne
      have hcont : ContinuousAt (fun x : ℝ≥0∞ => x * liftScale) 0 :=
        ENNReal.continuousAt_mul_const (a := liftScale) (b := 0)
          (Or.inl hscalefin.ne)
      change Tendsto ((fun x : ℝ≥0∞ => x * liftScale) ∘
        fun j => eLpNorm (gdiff j) 2 μG) atTop (𝓝 0)
      simpa only [Function.comp_apply, zero_mul] using hcont.tendsto.comp hphaseNormTendsto
    apply hscaled.congr'
    filter_upwards [hdiffMemEventually] with j hj
    simpa [glift, liftScale, ν, μt, μG] using
      (comparisonHamiltonianTestEPLiftSndL2 μt μG hj).symm
  have hχRcont : Continuous χR := by
    change Continuous (fun x => χ₀ (ham U x / R))
    exact hχsmooth.continuous.comp (hhamcont.div_const R)
  have hχRrange (x : Phase d) : 0 ≤ χR x ∧ χR x ≤ 1 := by
    change 0 ≤ χ₀ (ham U x / R) ∧ χ₀ (ham U x / R) ≤ 1
    apply hχrange
    apply div_nonneg _ hR.le
    rw [ham]
    exact add_nonneg (hU0 x.q) (by positivity)
  have hχRtop : MemLp χR ∞ μG := by
    apply memLp_top_of_bound hχRcont.aestronglyMeasurable 1
    filter_upwards with x
    exact abs_le.mpr ⟨by linarith [(hχRrange x).1], (hχRrange x).2⟩
  have hχRjtop (j : ℕ) : MemLp (χRj j) ∞ μG := by
    have hc : Continuous (χRj j) := ((hχRjK j).2.1).continuous
    apply memLp_top_of_bound hc.aestronglyMeasurable 1
    filter_upwards with x
    have hr := hχrange (ham (Uj j) x / R) (div_nonneg (by
      rw [ham]
      exact add_nonneg (hUj0 j x.q) (by positivity)) hR.le)
    change |χ₀ (ham (Uj j) x / R)| ≤ 1
    exact abs_le.mpr ⟨by linarith [hr.1], hr.2⟩
  have hχRliftTop : MemLp (fun z : ℝ × Phase d => χR z.2) ∞ ν := by
    simpa [ν, μt, μG] using hχRtop.comp_snd μt
  have hχRjliftTop (j : ℕ) :
      MemLp (fun z : ℝ × Phase d => χRj j z.2) ∞ ν := by
    simpa [ν, μt, μG] using (hχRjtop j).comp_snd μt
  let deltaChi : ℕ → ℝ × Phase d → ℝ := fun j z => χRj j z.2 - χR z.2
  have hdeltaTop (j : ℕ) : MemLp (deltaChi j) ∞ ν := by
    change MemLp ((fun z : ℝ × Phase d => χRj j z.2) -
      (fun z => χR z.2)) ∞ ν
    exact (hχRjliftTop j).sub hχRliftTop
  have hdeltaNormTendsto : Tendsto (fun j => eLpNorm (deltaChi j) ∞ ν)
      atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro δ hδ
      by_cases hδtop : δ = ⊤
      · subst δ
        filter_upwards with j
        exact (hdeltaTop j).eLpNorm_lt_top
      · have hδreal : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδtop
        let ϵ : ℝ := δ.toReal / 2
        have hϵ : 0 < ϵ := by dsimp [ϵ]; positivity
        obtain ⟨N, hN⟩ := (hχuniform ϵ hϵ).exists_forall_of_atTop
        filter_upwards [eventually_ge_atTop N] with j hj
        have hpointwise : ∀ᵐ z ∂ν, ‖deltaChi j z‖ ≤ ϵ := by
          filter_upwards with z
          have h := (hN j hj z.2).le
          simpa [deltaChi, Real.norm_eq_abs, χRj, χR] using h
        rw [eLpNorm_exponent_top (hdeltaTop j).aestronglyMeasurable]
        calc
          eLpNormEssSup (deltaChi j) ν ≤ ENNReal.ofReal ϵ :=
            eLpNormEssSup_le_of_ae_bound hpointwise
          _ < ENNReal.ofReal δ.toReal := by
            apply ENNReal.ofReal_lt_ofReal_iff hδreal |>.2
            dsimp [ϵ]
            linarith
          _ = δ := ENNReal.ofReal_toReal hδtop
  let Aterm : ℕ → ℝ × Phase d → ℝ := fun j z => Wd z * deltaChi j z
  let Bterm : ℕ → ℝ × Phase d → ℝ := fun j z => Wη z * glift j z
  have hAtermTop (j : ℕ) : MemLp (Aterm j) ∞ ν := by
    change MemLp (Wd * deltaChi j) ∞ ν
    exact hWdtop.mul (hdeltaTop j)
  have hAtermTopBound (j : ℕ) :
      eLpNorm (Aterm j) ∞ ν ≤ eLpNorm Wd ∞ ν * eLpNorm (deltaChi j) ∞ ν := by
    simpa [Aterm, mul_assoc, mul_left_comm, mul_comm] using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_top_of_pos (p := (⊤ : ℝ≥0∞))
        (b := fun a b : ℝ => a * b) 1 continuous_mul
        (by filter_upwards with z; simp) (by simp))
  let cA : ℝ≥0∞ := eLpNorm Wd ∞ ν * ν Set.univ
  have hcA : cA ≠ ⊤ := by
    dsimp [cA]
    exact ENNReal.mul_ne_top hWdtop.ne
      instCauchyComparisonHamiltonianTestProductFinite.measure_univ_lt_top.ne
  have hAtermOneBound (j : ℕ) :
      eLpNorm (Aterm j) 1 ν ≤ eLpNorm (deltaChi j) ∞ ν * cA := by
    have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (f := Aterm j) (p := (1 : ℝ≥0∞)) (q := ⊤) (by norm_num)
      (hAtermTop j).aestronglyMeasurable
    calc
      eLpNorm (Aterm j) 1 ν ≤ eLpNorm (Aterm j) ∞ ν * ν Set.univ := by
        simpa using hcompare
      _ ≤ (eLpNorm Wd ∞ ν * eLpNorm (deltaChi j) ∞ ν) * ν Set.univ :=
        by exact mul_le_mul_of_nonneg_right (hAtermTopBound j) (by positivity)
      _ = eLpNorm (deltaChi j) ∞ ν * cA := by
        dsimp [cA]
        ring
  have hAtermOneTendsto : Tendsto (fun j => eLpNorm (Aterm j) 1 ν)
      atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro δ hδ
      have hupper := (tendsto_order.1
        (comparisonHamiltonianTestENNRealMulTendsto hdeltaNormTendsto cA hcA)).2 δ hδ
      filter_upwards [hupper] with j hj
      exact (hAtermOneBound j).trans_lt hj
  have hBtermMemEventually : ∀ᶠ j : ℕ in atTop, MemLp (Bterm j) 1 ν := by
    filter_upwards [hdiffMemEventually] with j hj
    have hgLift : MemLp (glift j) 2 ν := by
      simpa [glift, ν, μt, μG] using hj.comp_snd μt
    have hB2 : MemLp (Bterm j) 2 ν := by
      change MemLp (Wη * glift j) 2 ν
      exact hWηtop.mul hgLift
    exact hB2.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hBtermTwoBound (j : ℕ) :
      eLpNorm (Bterm j) 2 ν ≤ eLpNorm (glift j) 2 ν * eLpNorm Wη ∞ ν := by
    simpa [Bterm, mul_assoc, mul_left_comm, mul_comm] using
      (eLpNorm_le_eLpNorm_mul_eLpNorm_top_of_pos (p := (2 : ℝ≥0∞))
        (f := glift j) (g := Wη)
        (b := fun a b : ℝ => a * b) 1 continuous_mul
        (by filter_upwards with z; simp) (by norm_num))
  let cB : ℝ≥0∞ := eLpNorm Wη ∞ ν * ν Set.univ ^ (1 / (2 : ℝ≥0∞).toReal)
  have hcB : cB ≠ ⊤ := by
    dsimp [cB]
    apply ENNReal.mul_ne_top hWηtop.ne
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
      instCauchyComparisonHamiltonianTestProductFinite.measure_univ_lt_top.ne |>.ne
  have hBtermOneBound (j : ℕ) (hmem : MemLp (Bterm j) 1 ν) :
      eLpNorm (Bterm j) 1 ν ≤ eLpNorm (glift j) 2 ν * cB := by
    have hcompare := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
      (f := Bterm j) (p := (1 : ℝ≥0∞)) (q := (2 : ℝ≥0∞)) (by norm_num)
      hmem.aestronglyMeasurable
    calc
      eLpNorm (Bterm j) 1 ν ≤ eLpNorm (Bterm j) 2 ν * ν Set.univ ^ (1 / (2 : ℝ)) := by
        norm_num [ENNReal.toReal_ofNat] at hcompare ⊢
        exact hcompare
      _ ≤ (eLpNorm (glift j) 2 ν * eLpNorm Wη ∞ ν) * ν Set.univ ^ (1 / (2 : ℝ)) :=
        by exact mul_le_mul_of_nonneg_right (hBtermTwoBound j) (by positivity)
      _ = eLpNorm (glift j) 2 ν * cB := by
        have hpow : (1 / (2 : ℝ)) = 1 / (2 : ℝ≥0∞).toReal := by norm_num
        change eLpNorm (glift j) 2 ν * eLpNorm Wη ∞ ν *
          ν Set.univ ^ (1 / (2 : ℝ)) = eLpNorm (glift j) 2 ν *
          (eLpNorm Wη ∞ ν * ν Set.univ ^ (1 / (2 : ℝ≥0∞).toReal))
        rw [hpow]
        ring
  have hBtermOneTendsto : Tendsto (fun j => eLpNorm (Bterm j) 1 ν)
      atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro δ hδ
      have hupper := (tendsto_order.1
        (comparisonHamiltonianTestENNRealMulTendsto hgliftNormTendsto cB hcB)).2 δ hδ
      filter_upwards [hBtermMemEventually, hupper] with j hj hm
      exact (hBtermOneBound j hj).trans_lt hm
  let F : ℕ → ℝ × Phase d → ℝ := fun j z =>
    v z * (-deriv η z.1 * χRj j z.2 - η z.1 * opj j z.2)
  let Flim : ℝ × Phase d → ℝ := fun z =>
    v z * (-deriv η z.1 * χR z.2 - η z.1 * H z.2)
  let Cterm : ℝ × Phase d → ℝ := fun z => Wd z * χR z.2
  let Dterm : ℝ × Phase d → ℝ := fun z => Wη z * H z.2
  have hHmemG : MemLp H 2 μG := hHmem.mono_measure hGibbsLeVolume
  have hHlift2 : MemLp (fun z : ℝ × Phase d => H z.2) 2 ν := by
    simpa [ν, μt, μG] using hHmemG.comp_snd μt
  have hCtermTop : MemLp Cterm ∞ ν := by
    change MemLp (Wd * (fun z : ℝ × Phase d => χR z.2)) ∞ ν
    exact hWdtop.mul hχRliftTop
  have hDtermTwo : MemLp Dterm 2 ν := by
    change MemLp (Wη * (fun z : ℝ × Phase d => H z.2)) 2 ν
    exact hWηtop.mul hHlift2
  have hFlimMem : MemLp Flim 1 ν := by
    have hCtermOne : MemLp Cterm 1 ν :=
      hCtermTop.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ⊤)
    have hDtermOne : MemLp Dterm 1 ν :=
      hDtermTwo.mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    have heq : Flim = fun z => -Cterm z - Dterm z := by
      funext z
      dsimp [Flim, Cterm, Dterm, Wd, Wη]
      ring
    rw [heq]
    exact hCtermOne.neg.add hDtermOne.neg
  have hAtermOne (j : ℕ) : MemLp (Aterm j) 1 ν :=
    (hAtermTop j).mono_exponent (by norm_num : (1 : ℝ≥0∞) ≤ ⊤)
  have hFmemEventually : ∀ᶠ j : ℕ in atTop, MemLp (F j) 1 ν := by
    filter_upwards [hBtermMemEventually] with j hj
    have hdiff : MemLp (fun z => -(Aterm j z) - Bterm j z) 1 ν :=
      (hAtermOne j).neg.add hj.neg
    have heq : F j = fun z => Flim z + (-(Aterm j z) - Bterm j z) := by
      funext z
      dsimp [F, Flim, Aterm, Bterm, Wη, Wd, deltaChi, glift, H]
      ring
    rw [heq]
    exact hFlimMem.add hdiff
  have hFintegrable : ∀ᶠ j : ℕ in atTop, Integrable (F j) ν := by
    filter_upwards [hFmemEventually] with j hj
    exact memLp_one_iff_integrable.mp hj
  have hFdiffNormBound (j : ℕ) :
      eLpNorm (F j - Flim) 1 ν ≤ eLpNorm (Aterm j) 1 ν + eLpNorm (Bterm j) 1 ν := by
    have heq : F j - Flim = fun z => -(Aterm j z) - Bterm j z := by
      funext z
      dsimp [F, Flim, Aterm, Bterm, Wη, Wd, deltaChi, glift, H]
      ring
    rw [heq]
    change eLpNorm ((fun z => -Aterm j z) + (fun z => -Bterm j z)) 1 ν ≤ _
    calc
      eLpNorm ((fun z => -Aterm j z) + (fun z => -Bterm j z)) 1 ν ≤
          eLpNorm (fun z => -Aterm j z) 1 ν + eLpNorm (fun z => -Bterm j z) 1 ν :=
        eLpNorm_add_le (μ := ν) (p := (1 : ℝ≥0∞))
          (f := fun z => -Aterm j z) (g := fun z => -Bterm j z) (by norm_num)
      _ = eLpNorm (Aterm j) 1 ν + eLpNorm (Bterm j) 1 ν := by
        rw [show (fun z => -Aterm j z) = -(Aterm j) by rfl,
          show (fun z => -Bterm j z) = -(Bterm j) by rfl,
          eLpNorm_neg, eLpNorm_neg]
  have hFdiffNormTendsto : Tendsto (fun j => eLpNorm (F j - Flim) 1 ν)
      atTop (𝓝 0) := by
    have hsum : Tendsto (fun j => eLpNorm (Aterm j) 1 ν + eLpNorm (Bterm j) 1 ν)
        atTop (𝓝 0) := by
      simpa using hAtermOneTendsto.add hBtermOneTendsto
    apply tendsto_order.2
    constructor
    · intro a ha
      exact False.elim (not_lt_of_ge bot_le ha)
    · intro δ hδ
      filter_upwards [(tendsto_order.1 hsum).2 δ hδ] with j hj
      exact (hFdiffNormBound j).trans_lt hj
  have hlim := tendsto_integral_of_L1' Flim hFintegrable hFdiffNormTendsto
  have hψj (j : ℕ) : IsSmoothCompactTimePhaseTest (ψj j) ∧
      tsupport (ψj j) ⊆ D ∧ (∀ z, 0 ≤ ψj j z) := by
    have hχtest : GKEK.IsPhaseTest (χRj j) := (hχRjK j).2
    have hchi := comparisonHamiltonianTestAdmissible T η hη hηT hη0
      (χRj j) hχtest (hχRj0 j) K hK (hχRjK j).1
    simpa [ψj, D] using hchi
  have hweakj (j : ℕ) :
      (∫ z, v z * (-deriv η z.1 * χRj j z.2 - η z.1 * opj j z.2) ∂ν) ≤ 0 := by
    have htest := hψj j
    have hw := hweak (ψj j) htest.1 htest.2.1 htest.2.2
    change (∫ z in D, v z * (-GKEK.dT (ψj j) z -
      GKEK.adjOp U γ ε (ψj j) z) ∂(volume.prod (GKEK.gibbs U ε))) ≤ 0 at hw
    have hνeq : ν = (volume.prod (GKEK.gibbs U ε)).restrict D := by
      simpa [ν, μt, μG, D] using
        (Measure.restrict_prod_eq_prod_univ
          (μ := (volume : Measure ℝ)) (ν := GKEK.gibbs U ε) (s := Ioo 0 T))
    rw [← hνeq] at hw
    have hrewrite :
        (∫ z, v z * (-GKEK.dT (ψj j) z -
          GKEK.adjOp U γ ε (ψj j) z) ∂ν) =
        ∫ z, v z * (-deriv η z.1 * χRj j z.2 - η z.1 * opj j z.2) ∂ν := by
      apply integral_congr_ae
      filter_upwards with z
      have hprod := comparisonHamiltonianTestProductRules U γ ε η (χRj j)
        ((hχRjK j).2.1) z
      rw [hprod.1, hprod.2]
      simp only [opj]
      ring
    rw [← hrewrite]
    exact hw
  have hwF : ∀ j, (∫ z, F j z ∂ν) ≤ 0 := by
    intro j
    simpa [F] using hweakj j
  have hlimle : (∫ z, Flim z ∂ν) ≤ 0 := le_of_tendsto' hlim hwF
  change (∫ z, Flim z ∂ν) ≤ 0
  simpa [Flim, H, χR, ν, μt, μG] using hlimle

end GKEK.Internal.Cauchy

end
