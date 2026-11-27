/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.LcEqSliceBound
public import GeometricKineticEK.Helper.Cauchy.ItemWeightedTestsEquivalence
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.CommonSliceEquality
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.CommonTimeDerivative
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.CompactSliceIntegrability
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.IntegrableMajorant
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.PrimitiveSmoothness
public import GeometricKineticEK.Helper.Cauchy.LcEqMollTimeRepresentative.SliceJetMeasurability
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Pointwise time representatives of spatially mollified Lions solutions
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff Convolution ENNReal Interval Laplacian
set_option linter.style.haveILetI false

namespace GKEK.Internal.Cauchy

private theorem lionsMollifiedGibbsLocallyFinite {d : ℕ}
    (U : Pos d → ℝ) (ε : ℝ) (hLip : LocallyLipschitz U) :
    IsLocallyFiniteMeasure (GKEK.gibbs U ε) := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => ‖(WithLp.ofLp x).2‖)
    fun_prop
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
  change IsLocallyFiniteMeasure (volume.withDensity fun x : Phase d =>
    ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε)))
  exact IsLocallyFiniteMeasure.withDensity_ofReal
    (Real.continuous_exp.comp (hham.neg.div_const ε))

private theorem lionsMollifiedClosedStripMeasureEq {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) :
    (volume.restrict (Icc (0 : ℝ) T)).prod (GKEK.gibbs U ε) =
      (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) := by
  have htime : volume.restrict (Icc (0 : ℝ) T) =
      volume.restrict (Ioo (0 : ℝ) T) := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  exact congrArg (fun μ : Measure ℝ => μ.prod (GKEK.gibbs U ε)) htime

private theorem lionsMollifiedLocallyIntegrableStrip {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (w : ℝ × Phase d → ℝ)
    (hw : MemLp w 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod
      (GKEK.gibbs U ε))) :
    LocallyIntegrableOn w (Icc 0 T ×ˢ (Set.univ : Set (Phase d)))
      (volume.prod (GKEK.gibbs U ε)) := by
  let μ : Measure (ℝ × Phase d) := volume.prod (GKEK.gibbs U ε)
  letI instMollGibbsLocallyFinite : IsLocallyFiniteMeasure (GKEK.gibbs U ε) :=
    lionsMollifiedGibbsLocallyFinite U ε hLip
  letI instMollGibbsSFinite : SFinite (GKEK.gibbs U ε) := by
    rw [GKEK.gibbs]
    infer_instance
  letI instMollProductLocallyFinite : IsLocallyFiniteMeasure μ := by
    dsimp [μ]
    infer_instance
  let S : Set (ℝ × Phase d) := Icc 0 T ×ˢ (Set.univ : Set (Phase d))
  have hrestrict : μ.restrict S =
      (volume.restrict (Icc (0 : ℝ) T)).prod (GKEK.gibbs U ε) := by
    dsimp [μ, S]
    exact MeasureTheory.Measure.restrict_prod_eq_prod_univ
      (μ := volume) (ν := GKEK.gibbs U ε) (Icc (0 : ℝ) T) |>.symm
  have hmem : MemLp w 2 (μ.restrict S) := by
    rw [hrestrict, lionsMollifiedClosedStripMeasureEq]
    exact hw
  have hLI : LocallyIntegrable w (μ.restrict S) :=
    hmem.locallyIntegrable (by norm_num)
  simpa [μ, S] using
    (MeasureTheory.locallyIntegrableOn_of_locallyIntegrable_restrict hLI)

private theorem lionsMollifiedKernelTsupport {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    tsupport (phaseMollifier φ δ) ⊆ Metric.closedBall 0 δ.1 := by
  let a : ℝ := δ.1⁻¹
  let c : ℝ := (δ.1⁻¹) ^ (2 * d)
  change tsupport (fun y : Phase d => c • φ (a • y)) ⊆ _
  have hcomp : Continuous (fun y : Phase d => a • y) := by fun_prop
  have hsupport : tsupport (fun y : Phase d => φ (a • y)) ⊆
      (fun y : Phase d => a • y) ⁻¹' tsupport φ :=
    tsupport_comp_subset_preimage φ hcomp
  intro x hx
  have hx' : a • x ∈ tsupport φ := hsupport
    (tsupport_smul_subset_right (fun _ : Phase d => c) (fun y => φ (a • y)) hx)
  have hnorm : ‖a • x‖ ≤ 1 := by
    simpa only [dist_zero_right] using
      (Metric.mem_closedBall.mp (hφ.2.2.2.1 hx'))
  have ha : 0 < a := by simp [a, δ.2]
  have hnorm' : a * ‖x‖ ≤ 1 := by
    simpa [norm_smul, abs_of_pos ha] using hnorm
  have hmul : δ.1 * (a * ‖x‖) ≤ δ.1 := by
    simpa using mul_le_mul_of_nonneg_left hnorm' δ.2.le
  have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
  have hxnorm : ‖x‖ ≤ δ.1 := by nlinarith [hmul]
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)

private theorem lionsMollifiedKernelContDiff {d : ℕ} (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier φ δ) := by
  have hcomp : ContDiff ℝ ∞ (fun y : Phase d => φ ((δ.1⁻¹) • y)) :=
    hφ.1.1.comp (by fun_prop)
  change ContDiff ℝ ∞
    (((δ.1⁻¹) ^ (2 * d)) • (fun y : Phase d => φ ((δ.1⁻¹) • y)))
  exact ContDiff.const_smul ((δ.1⁻¹) ^ (2 * d)) hcomp

private theorem lionsMollifiedProductTestValid {d : ℕ} (T : ℝ) (θ : ℝ → ℝ)
    (hθcd : ContDiff ℝ ∞ θ) (hθcompact : HasCompactSupport θ)
    (hθT : T ∉ tsupport θ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    IsFiniteStripCauchyTest T (fun z : ℝ × Phase d =>
      θ z.1 * phaseMollifier φ δ (x - z.2)) := by
  let k : Phase d → ℝ := phaseMollifier φ δ
  let ψ : ℝ × Phase d → ℝ := fun z => θ z.1 * k (x - z.2)
  have hkcd : ContDiff ℝ ∞ k := lionsMollifiedKernelContDiff φ hφ δ
  have hmap : ContDiff ℝ ∞ (fun z : ℝ × Phase d => x - z.2) := by fun_prop
  have hψcd : ContDiff ℝ ∞ ψ := by
    dsimp [ψ, k]
    exact (hθcd.comp (by fun_prop)).mul (hkcd.comp hmap)
  let Kθ : Set ℝ := tsupport θ
  let Kx : Set (Phase d) := Metric.closedBall x δ.1
  let K : Set (ℝ × Phase d) := Kθ ×ˢ Kx
  have hKθ : IsCompact Kθ := hθcompact
  have hKx : IsCompact Kx := isCompact_closedBall x δ.1
  have hK : IsCompact K := hKθ.prod hKx
  have hzero : ∀ z ∉ K, ψ z = 0 := by
    intro z hz
    have hz' : z.1 ∉ Kθ ∨ z.2 ∉ Kx := by
      change ¬ (z.1 ∈ Kθ ∧ z.2 ∈ Kx) at hz
      exact not_and_or.mp hz
    rcases hz' with hzt | hzx
    · have hθzero : θ z.1 = 0 := by
        by_contra hne
        have hs : z.1 ∈ Function.support θ := by
          simpa only [Function.mem_support] using hne
        exact hzt ((subset_tsupport θ) hs)
      simp [ψ, hθzero]
    · have hkzero : k (x - z.2) = 0 := by
        by_contra hne
        have hs : x - z.2 ∈ Function.support k := by
          simpa only [Function.mem_support] using hne
        have hts : x - z.2 ∈ tsupport k := (subset_tsupport k) hs
        have hball := Metric.mem_closedBall.mp (lionsMollifiedKernelTsupport φ hφ δ hts)
        have hnorm : ‖x - z.2‖ ≤ δ.1 := by
          simpa only [dist_zero_right] using hball
        have hdist : dist z.2 x = ‖x - z.2‖ := by
          rw [dist_eq_norm, norm_sub_rev]
        apply hzx
        change dist z.2 x ≤ δ.1
        exact hdist ▸ hnorm
      simp [ψ, hkzero]
  have hcompact : HasCompactSupport ψ := HasCompactSupport.intro hK hzero
  have htsupport : tsupport ψ ⊆ {z : ℝ × Phase d | z.1 ∈ Kθ} := by
    change closure (Function.support ψ) ⊆ _
    apply closure_minimal
    · intro z hz
      by_contra hzt
      have hθzero : θ z.1 = 0 := by
        by_contra hne
        have hs : z.1 ∈ Function.support θ := by
          simpa only [Function.mem_support] using hne
        exact hzt ((subset_tsupport θ) hs)
      have hψzero : ψ z = 0 := by simp [ψ, hθzero]
      exact hz hψzero
    · exact hKθ.isClosed.preimage continuous_fst
  refine ⟨⟨hψcd, hcompact⟩, ?_⟩
  apply Set.disjoint_left.mpr
  intro z hzψ hzT
  have hzθ := htsupport hzψ
  simp only [mem_prod, mem_univ] at hzT
  exact hθT (hzT.1 ▸ hzθ)

private theorem lionsMollifiedProductTimeDerivative {d : ℕ} (θ : ℝ → ℝ)
    (k : Phase d → ℝ) (x : Phase d) (t : ℝ) (y : Phase d) :
    GKEK.dT (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      deriv θ t * k (x - y) := by
  simp [GKEK.dT]

private theorem lionsMollifiedGradientScale {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ)
    (g : E → ℝ) (x : E) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => c * g y) x = c • gradient g x := by
  unfold gradient
  rw [fderiv_const_mul hg c]
  simp

private theorem lionsMollifiedAdjointZeroOutsideKernelSupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (k : Phase d → ℝ)
    (x y : Phase d) (hxy : x - y ∉ tsupport k) :
    GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y = 0 := by
  let fq : Pos d → Phase d := fun q => x - Phase.mk q y.p
  let fp : Pos d → Phase d := fun p => x - Phase.mk y.q p
  let phasePair : Pos d × Pos d →L[ℝ] Phase d :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm :
      Pos d × Pos d →L[ℝ] Phase d)
  have hfq : Continuous fq := by
    change Continuous (fun q => x - phasePair (q, y.p))
    fun_prop
  have hfp : Continuous fp := by
    change Continuous (fun p => x - phasePair (y.q, p))
    fun_prop
  have hxyq : fq y.q ∉ tsupport k := by
    change x - Phase.mk y.q y.p ∉ tsupport k
    have hmk : Phase.mk y.q y.p = y := by
      change WithLp.toLp 2 (WithLp.ofLp y) = y
      exact WithLp.toLp_ofLp 2 y
    simpa [hmk] using hxy
  have hxyp : fp y.p ∉ tsupport k := by
    change x - Phase.mk y.q y.p ∉ tsupport k
    have hmk : Phase.mk y.q y.p = y := by
      change WithLp.toLp 2 (WithLp.ofLp y) = y
      exact WithLp.toLp_ofLp 2 y
    simpa [hmk] using hxy
  have hqmem : fq ⁻¹' (tsupport k)ᶜ ∈ 𝓝 y.q :=
    ((isClosed_tsupport k).isOpen_compl.preimage hfq).mem_nhds hxyq
  have hpmem : fp ⁻¹' (tsupport k)ᶜ ∈ 𝓝 y.p :=
    ((isClosed_tsupport k).isOpen_compl.preimage hfp).mem_nhds hxyp
  have hqzero : (fun q => k (fq q)) =ᶠ[𝓝 y.q] 0 := by
    filter_upwards [hqmem] with q hq
    have hs : fq q ∉ Function.support k := fun hs => hq (subset_closure hs)
    have hz : k (fq q) = 0 := by
      by_contra hne
      exact hs (Function.mem_support.mpr hne)
    simp [hz]
  have hpzero : (fun p => k (fp p)) =ᶠ[𝓝 y.p] 0 := by
    filter_upwards [hpmem] with p hp
    have hs : fp p ∉ Function.support k := fun hs => hp (subset_closure hs)
    have hz : k (fp p) = 0 := by
      by_contra hne
      exact hs (Function.mem_support.mpr hne)
    simp [hz]
  have hgradq : GKEK.gradQ (fun z => k (x - z.2)) (0, y) = 0 := by
    unfold GKEK.gradQ
    change gradient (fun q => k (x - Phase.mk q y.p)) y.q = 0
    have hqzero' : (fun q => k (x - Phase.mk q y.p)) =ᶠ[𝓝 y.q] 0 := by
      simpa [fq] using hqzero
    have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hqzero'
    simp [gradient, h]
  have hgradp : GKEK.gradP (fun z => k (x - z.2)) (0, y) = 0 := by
    unfold GKEK.gradP
    change gradient (fun p => k (x - Phase.mk y.q p)) y.p = 0
    have hpzero' : (fun p => k (x - Phase.mk y.q p)) =ᶠ[𝓝 y.p] 0 := by
      simpa [fp] using hpzero
    have h := Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hpzero'
    simp [gradient, h]
  have hlap : GKEK.lapP (fun z => k (x - z.2)) (0, y) = 0 := by
    change Δ (fun p => k (x - Phase.mk y.q p)) y.p = 0
    have hpzero' : (fun p => k (x - Phase.mk y.q p)) =ᶠ[𝓝 y.p] 0 := by
      simpa [fp] using hpzero
    have h := (InnerProductSpace.laplacian_congr_nhds hpzero').self_of_nhds
    rw [h]
    change Δ (fun _ : Pos d => (0 : ℝ)) y.p = 0
    exact congrFun (InnerProductSpace.laplacian_const (c := (0 : ℝ))) y.p
  have hvalue : k (x - y) = 0 := by
    by_contra hne
    exact hxy (subset_closure (Function.mem_support.mpr hne))
  rw [GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjoint, hgradq, hgradp, hvalue, hlap]
  simp

private theorem lionsMollifiedContDiffLaplacianParamMoving {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {d : ℕ}
    (F : A → Pos d → ℝ) (hF : ContDiff ℝ ∞ (Function.uncurry F))
    (p₀ : A → Pos d) (hp₀ : ContDiff ℝ ∞ p₀) :
    ContDiff ℝ ∞ (fun a => Δ (F a) (p₀ a)) := by
  let B : A × Pos d → Pos d → ℝ := fun z p => F z.1 p
  have hB : ContDiff ℝ ∞ (Function.uncurry B) := by
    change ContDiff ℝ ∞ ((Function.uncurry F) ∘
      (fun z : (A × Pos d) × Pos d => (z.1.1, z.2)))
    exact hF.comp (by fun_prop)
  have hBder : ContDiff ℝ ∞ (fun z : A × Pos d =>
      fderiv ℝ (B z) z.2) := hB.fderiv contDiff_snd (by simp)
  let e : Fin d → Pos d := fun i => EuclideanSpace.single i 1
  have hsecond (i : Fin d) : ContDiff ℝ ∞
      (fun a => fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i)) := by
    have hBderEval : ContDiff ℝ ∞
        (fun z : A × Pos d => fderiv ℝ (B z) z.2 (e i)) := by
      exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hBder
    let C : A × Pos d → Pos d → ℝ :=
      fun z p => fderiv ℝ (F z.1) p (e i)
    have hC : ContDiff ℝ ∞ (Function.uncurry C) := by
      change ContDiff ℝ ∞
        ((fun z : A × Pos d => fderiv ℝ (B z) z.2 (e i)) ∘
          fun z : (A × Pos d) × Pos d => (z.1.1, z.2))
      exact hBderEval.comp (by fun_prop)
    have hCder : ContDiff ℝ ∞ (fun z : A × Pos d =>
        fderiv ℝ (C z) z.2) := hC.fderiv contDiff_snd (by simp)
    have hj : ContDiff ℝ ∞ (fun a : A => (a, p₀ a)) :=
      contDiff_id.prodMk hp₀
    have hEval : ContDiff ℝ ∞
        (fun a : A => fderiv ℝ (C (a, p₀ a)) (p₀ a)) := by
      simpa [Function.comp_def] using hCder.comp hj
    exact (ContinuousLinearMap.apply ℝ ℝ (e i)).contDiff.comp hEval
  have hsum : ContDiff ℝ ∞ (fun a =>
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i)) := by
    simpa using (ContDiff.sum (s := Finset.univ) (fun i hi => hsecond i))
  have hformula (a : A) : Δ (F a) (p₀ a) =
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i) := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (F a) (EuclideanSpace.basisFun (Fin d) ℝ)]
    simp only [iteratedFDeriv_two_apply, EuclideanSpace.basisFun_apply]
    apply Finset.sum_congr rfl
    intro i hi
    have hFa : ContDiff ℝ ∞ (F a) := by
      have h := hF.comp (contDiff_const.prodMk contDiff_id :
        ContDiff ℝ ∞ (fun p : Pos d => (a, p)))
      simpa [Function.comp_def] using h
    have hfd : DifferentiableAt ℝ (fderiv ℝ (F a)) (p₀ a) :=
      (contDiff_infty_iff_fderiv.mp hFa).2.differentiable (by simp) (p₀ a)
    let eᵢ := EuclideanSpace.single i (1 : ℝ)
    have happ := fderiv_clm_apply (c := fun p : Pos d => fderiv ℝ (F a) p)
      (u := fun _ : Pos d => eᵢ) hfd (differentiableAt_const eᵢ)
    have heval := congrArg (fun L : Pos d →L[ℝ] ℝ => L eᵢ) happ
    have hsecond' : fderiv ℝ (fun p => fderiv ℝ (F a) p eᵢ) (p₀ a) eᵢ =
        fderiv ℝ (fderiv ℝ (F a)) (p₀ a) eᵢ eᵢ := by simpa using heval
    change fderiv ℝ (fderiv ℝ (F a)) (p₀ a) eᵢ eᵢ = _
    rw [hsecond']
  have hEq : (fun a => Δ (F a) (p₀ a)) = fun a =>
      ∑ i : Fin d, fderiv ℝ (fun p => fderiv ℝ (F a) p (e i)) (p₀ a) (e i) := by
    funext a
    exact hformula a
  rw [hEq]
  exact hsum

private theorem lionsMollifiedAdjointKernelFamilyContDiff {d : ℕ}
    (γ ε : ℝ) (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) :
    ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
      -inner ℝ a.1.1.p
        (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      γ * (d : ℝ) * k (a.2 - a.1.1) +
      γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
  let Fq : (Phase d × Pos d) × Phase d → Pos d → ℝ := fun a q =>
    k (a.2 - Phase.mk q a.1.1.p)
  let Fp : (Phase d × Pos d) × Phase d → Pos d → ℝ := fun a p =>
    k (a.2 - Phase.mk a.1.1.q p)
  let phaseEquiv := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
  let qMap : Phase d →L[ℝ] Pos d :=
    (ContinuousLinearMap.fst ℝ (Pos d) (Pos d)).comp phaseEquiv.toContinuousLinearMap
  let pMap : Phase d →L[ℝ] Pos d :=
    (ContinuousLinearMap.snd ℝ (Pos d) (Pos d)).comp phaseEquiv.toContinuousLinearMap
  have hmkq : ContDiff ℝ ∞
      (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
        Phase.mk a.2 (pMap a.1.1.1)) := by
    let phasePair : Pos d × Pos d →L[ℝ] Phase d :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm :
        Pos d × Pos d →L[ℝ] Phase d)
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      phasePair (a.2, pMap a.1.1.1))
    exact phasePair.contDiff.comp (by fun_prop)
  have hmkp : ContDiff ℝ ∞
      (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
        Phase.mk (qMap a.1.1.1) a.2) := by
    let phasePair : Pos d × Pos d →L[ℝ] Phase d :=
      ((WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)).symm :
        Pos d × Pos d →L[ℝ] Phase d)
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      phasePair (qMap a.1.1.1, a.2))
    exact phasePair.contDiff.comp (by fun_prop)
  have hFq : ContDiff ℝ ∞ (Function.uncurry Fq) := by
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      k (a.1.2 - Phase.mk a.2 (pMap a.1.1.1)))
    have hx : ContDiff ℝ ∞
        (fun a : ((Phase d × Pos d) × Phase d) × Pos d => a.1.2) := by fun_prop
    exact hk.comp (hx.sub hmkq)
  have hFp : ContDiff ℝ ∞ (Function.uncurry Fp) := by
    change ContDiff ℝ ∞ (fun a : ((Phase d × Pos d) × Phase d) × Pos d =>
      k (a.1.2 - Phase.mk (qMap a.1.1.1) a.2))
    have hx : ContDiff ℝ ∞
        (fun a : ((Phase d × Pos d) × Phase d) × Pos d => a.1.2) := by fun_prop
    exact hk.comp (hx.sub hmkp)
  have hqParam : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => qMap a.1.1) :=
    qMap.contDiff.comp (by fun_prop)
  have hpParam : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => pMap a.1.1) :=
    pMap.contDiff.comp (by fun_prop)
  have hFqder : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => fderiv ℝ (Fq a) a.1.1.q) := by
    have h := hFq.fderiv hqParam (by simp)
    simpa [qMap, phaseEquiv, GKEK.Phase.q] using h
  have hFpder : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => fderiv ℝ (Fp a) a.1.1.p) := by
    have h := hFp.fderiv hpParam (by simp)
    simpa [pMap, phaseEquiv, GKEK.Phase.p] using h
  have hgradQ : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold GKEK.gradQ
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (Fq a) a.1.1.q))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hFqder
  have hgradP : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    unfold GKEK.gradP
    change ContDiff ℝ ∞ (fun a =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ (Fp a) a.1.1.p))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.contDiff.comp hFpder
  have hp₀ : ContDiff ℝ ∞
      (fun a : ((Phase d × Pos d) × Phase d) => pMap a.1.1) := hpParam
  have hlap : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    change ContDiff ℝ ∞ (fun a => Δ (Fp a) a.1.1.p)
    exact lionsMollifiedContDiffLaplacianParamMoving Fp hFp _ hp₀
  have hkx : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d => k (a.2 - a.1.1)) := by fun_prop
  have hkernel : ContDiff ℝ ∞
      (fun a : (Phase d × Pos d) × Phase d =>
        -inner ℝ a.1.1.p
            (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
          inner ℝ (a.1.2 + γ • a.1.1.p)
            (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
          γ * (d : ℝ) * k (a.2 - a.1.1) +
          γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) := by
    have h1 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
        inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1))) :=
      contDiff_inner.comp (hpParam.prodMk hgradQ)
    have h2 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
        inner ℝ (a.1.2 + γ • a.1.1.p)
          (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) ) := by
      have hc : ContDiff ℝ ∞
          (fun a : (Phase d × Pos d) × Phase d => a.1.2 + γ • pMap a.1.1) := by
        fun_prop
      exact contDiff_inner.comp (hc.prodMk hgradP)
    have h3 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
        γ * (d : ℝ) * k (a.2 - a.1.1)) :=
      ContDiff.const_smul (γ * (d : ℝ)) hkx
    have h4 : ContDiff ℝ ∞ (fun a : (Phase d × Pos d) × Phase d =>
        γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)) :=
      ContDiff.const_smul (γ * ε) hlap
    simpa only [smul_eq_mul, add_assoc] using h1.neg.add (h2.add (h3.add h4))
  exact hkernel

private theorem lionsMollifiedGradientNormBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖gradient U x.q‖ ≤ C := by
  let Q : Set (Pos d) := Phase.q '' K
  have hQcompact : IsCompact Q := hK.image (by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop)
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
  have hUlipInterior : LipschitzOnWith C U (interior Qext) := hUlip.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hUlipInterior
  calc
    ‖gradient U x.q‖ = ‖fderiv ℝ U x.q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ ≤ C := hderiv

private theorem lionsMollifiedMomentumNormBoundOnCompact {d : ℕ}
    {K : Set (Phase d)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ‖x.p‖ ≤ C := by
  have hp : Continuous (fun x : Phase d => x.p) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).2)
    fun_prop
  have hnorm : Continuous (fun x : Phase d => ‖x.p‖) := continuous_norm.comp hp
  have hbdd : BddAbove ((fun x : Phase d => ‖x.p‖) '' K) :=
    (hK.image hnorm).bddAbove
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x hx
  have hx' : ‖x.p‖ ∈ (fun x : Phase d => ‖x.p‖) '' K := ⟨x, hx, rfl⟩
  exact (hC hx').trans (le_max_left _ _)

private theorem lionsMollifiedAdjointKernelBoundOnCompact {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) (x : Phase d)
    (K : Set (Phase d)) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ K,
      ‖GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y‖ ≤ C := by
  obtain ⟨Cg, hCg, hgrad⟩ := lionsMollifiedGradientNormBoundOnCompact U hLip hK
  let S : Set ((Phase d × Pos d) × Phase d) :=
    ((K ×ˢ Metric.closedBall 0 Cg) ×ˢ {x})
  have hS : IsCompact S := by
    dsimp [S]
    exact (hK.prod (isCompact_closedBall (0 : Pos d) Cg)).prod isCompact_singleton
  let J : (Phase d × Pos d) × Phase d → ℝ := fun a =>
    -inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      γ * (d : ℝ) * k (a.2 - a.1.1) +
      γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)
  have hJ : ContDiff ℝ ∞ J := by
    simpa [J] using lionsMollifiedAdjointKernelFamilyContDiff γ ε k hk
  have hbounded : BddAbove ((fun a => ‖J a‖) '' S) :=
    (hS.image (continuous_norm.comp hJ.continuous)).bddAbove
  obtain ⟨C0, hC0⟩ := hbounded
  let C : ℝ := max C0 0
  refine ⟨C, le_max_right _ _, ?_⟩
  intro y hy
  have hgrad' : ‖gradient U y.q‖ ≤ Cg := hgrad y hy
  have hgradball : gradient U y.q ∈ Metric.closedBall 0 Cg := by
    apply Metric.mem_closedBall.mpr
    simpa only [dist_zero_right] using hgrad'
  have ha : ((y, gradient U y.q), x) ∈ S := ⟨⟨hy, hgradball⟩, Set.mem_singleton _⟩
  have hJbound : ‖J ((y, gradient U y.q), x)‖ ≤ C0 :=
    (mem_upperBounds.mp hC0) _ ⟨((y, gradient U y.q), x), ha, rfl⟩
  have hJidentity : J ((y, gradient U y.q), x) =
      GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y := by
    simp [J, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
  calc
    ‖GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y‖ =
        ‖J ((y, gradient U y.q), x)‖ := congrArg norm hJidentity.symm
    _ ≤ C0 := hJbound
    _ ≤ C := le_max_left _ _

private theorem lionsMollifiedAdjointKernelTsupport {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (k : Phase d → ℝ)
    (x : Phase d) :
    tsupport (fun y => GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => k (x - z)) y) ⊆ {y | x - y ∈ tsupport k} := by
  have hsupport : Function.support (fun y => GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => k (x - z)) y) ⊆ {y | x - y ∈ tsupport k} := by
    intro y hy
    by_contra hnot
    have hzero := lionsMollifiedAdjointZeroOutsideKernelSupport U γ ε k x y hnot
    exact (Function.mem_support.mp hy) hzero
  have hclosed : IsClosed {y : Phase d | x - y ∈ tsupport k} :=
    (isClosed_tsupport k).preimage (continuous_const.sub continuous_id)
  exact closure_minimal hsupport hclosed

private theorem lionsMollifiedAdjointKernelSupportBall {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (k : Phase d → ℝ) (x : Phase d)
    (R : ℝ) (hksupp : tsupport k ⊆ Metric.closedBall 0 R) :
    tsupport (fun y => GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => k (x - z)) y) ⊆ Metric.closedBall x R := by
  intro y hy
  have hxy : x - y ∈ tsupport k := lionsMollifiedAdjointKernelTsupport U γ ε k x hy
  have hball := Metric.mem_closedBall.mp (hksupp hxy)
  have hnorm : ‖x - y‖ ≤ R := by simpa only [dist_zero_right] using hball
  have hdist : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
  apply Metric.mem_closedBall.mpr
  rw [hdist]
  exact hnorm

private theorem lionsMollifiedSliceL2AtPoint {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u r : ℝ × Phase d → ℝ)
    (hu : MemLp u 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (x : Phase d) :
    ∃ S : Set ℝ, (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
      ∀ t ∈ S,
        MemLp (fun y => u (t, y)) 2 (volume.restrict (Metric.closedBall x δ.1)) ∧
        MemLp (fun y => r (t, y)) 2 (volume.restrict (Metric.closedBall x δ.1)) := by
  let K : Set (Phase d) := {x}
  let K₁ : Set (Phase d) := Metric.closedBall x δ.1
  have hK : IsCompact K := by simp [K]
  have hK₁ : IsCompact K₁ := isCompact_closedBall x δ.1
  have hK₁def : K₁ = {z | ∃ y ∈ K, dist z y ≤ δ.1} := by
    ext z
    simp [K, K₁, dist_comm]
  obtain ⟨Ck, hCk0, hbound⟩ := lionsSliceBoundOfRadius hd U γ ε T
    hγ hε hT hLip hU0 hConf φ hφ δ δ.1 K K₁ hK hK₁ hK₁def le_rfl
  obtain ⟨S, hS, hsmooth, hderiv, htime⟩ := hbound u r hu hr
  refine ⟨S, hS, ?_⟩
  intro t ht
  have hs := hsmooth t ht
  exact ⟨hs.2.2.1, hs.2.2.2⟩

private theorem lionsMollifiedClosedBallThickening {d : ℕ} (R δ : ℝ)
    (hR : 0 ≤ R) (hδ : 0 ≤ δ) :
    {x : Phase d | ∃ y ∈ Metric.closedBall 0 R, dist x y ≤ δ} =
      Metric.cthickening δ (Metric.closedBall 0 R) := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact Metric.mem_cthickening_of_dist_le x y δ (Metric.closedBall 0 R) hy hxy
  · intro hx
    rw [Metric.mem_cthickening_iff] at hx
    have hK : IsCompact (Metric.closedBall (0 : Phase d) R) := isCompact_closedBall _ _
    have hKne : (Metric.closedBall (0 : Phase d) R).Nonempty :=
      ⟨0, Metric.mem_closedBall.mpr (by simpa using hR)⟩
    obtain ⟨y, hy, hmin⟩ := hK.exists_infEDist_eq_edist hKne x
    refine ⟨y, hy, ?_⟩
    have hed : edist x y ≤ ENNReal.ofReal δ := by rw [← hmin]; exact hx
    have hdist : ENNReal.ofReal (dist x y) ≤ ENNReal.ofReal δ := by
      simpa only [edist_dist] using hed
    exact (ENNReal.ofReal_le_ofReal_iff hδ).mp hdist

private theorem lionsMollifiedGlobalSliceBounds {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u r : ℝ × Phase d → ℝ)
    (hu : MemLp u 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    ∃ S : Set ℝ, ∃ Ck : ℕ → ℕ → ℝ, (∀ n k, 0 ≤ Ck n k) ∧
      S ⊆ Ioo (0 : ℝ) T ∧ (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
      (∀ t ∈ S,
        ContDiff ℝ ∞ (fun x : Phase d => phaseMollify φ δ (fun y => u (t, y)) x) ∧
        ContDiff ℝ ∞ (fun x : Phase d =>
          (∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          phaseMollify φ δ (fun y => r (t, y)) x)) ∧
      (∀ (n : ℕ) k t, t ∈ S → ∀ x ∈ Metric.closedBall 0 (n : ℝ),
        ‖iteratedFDeriv ℝ k
            (fun y => phaseMollify φ δ (fun z => u (t, z)) y) x‖ +
          ‖iteratedFDeriv ℝ k (fun y =>
            (∫ y0, u (t, y0) * phaseLebesgueAdjointFor .forward U γ ε
              (fun y1 => phaseMollifier φ δ (y - y1)) y0 ∂volume) +
            phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
          Ck n k * (eLpNorm (fun y => u (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
          Ck n k * (eLpNorm (fun y => r (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal) ∧
      (∀ (n : ℕ) t, t ∈ S →
        MemLp (fun y => u (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))) ∧
        MemLp (fun y => r (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))) ∧
      (∀ (n : ℕ), MemLp (fun t =>
        eLpNorm (fun y => u (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))) +
          eLpNorm (fun y => r (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))))
        2 (volume.restrict (Ioo (0 : ℝ) T))) := by
  classical
  let K (n : ℕ) : Set (Phase d) := Metric.closedBall 0 (n : ℝ)
  let K₁ (n : ℕ) : Set (Phase d) := Metric.cthickening δ.1 (K n)
  have hK (n : ℕ) : IsCompact (K n) := by
    dsimp [K]
    exact isCompact_closedBall _ _
  have hK₁ (n : ℕ) : IsCompact (K₁ n) := by
    dsimp [K₁]
    exact (hK n).cthickening
  have hK₁def (n : ℕ) : K₁ n = {x | ∃ y ∈ K n, dist x y ≤ δ.1} := by
    simpa [K₁, K] using
      (lionsMollifiedClosedBallThickening (d := d) (n : ℝ) δ.1 (by positivity) δ.2.le).symm
  have hn : ∀ n : ℕ, ∃ C : ℕ → ℝ, ∃ S : Set ℝ,
      (∀ k, 0 ≤ C k) ∧ (volume.restrict (Ioo (0 : ℝ) T)) Sᶜ = 0 ∧
      (∀ t ∈ S,
        ContDiff ℝ ∞ (fun x : Phase d => phaseMollify φ δ (fun y => u (t, y)) x) ∧
        ContDiff ℝ ∞ (fun x : Phase d =>
          (∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          phaseMollify φ δ (fun y => r (t, y)) x) ∧
        MemLp (fun y => u (t, y)) 2 (volume.restrict (K₁ n)) ∧
        MemLp (fun y => r (t, y)) 2 (volume.restrict (K₁ n))) ∧
      (∀ k t, t ∈ S → ∀ x ∈ K n,
        ‖iteratedFDeriv ℝ k (fun y => phaseMollify φ δ (fun z => u (t, z)) y) x‖ +
          ‖iteratedFDeriv ℝ k (fun y =>
            (∫ y0, u (t, y0) * phaseLebesgueAdjointFor .forward U γ ε
              (fun y1 => phaseMollifier φ δ (y - y1)) y0 ∂volume) +
            phaseMollify φ δ (fun z => r (t, z)) y) x‖ ≤
          C k * (eLpNorm (fun y => u (t, y)) 2 (volume.restrict (K₁ n))).toReal +
          C k * (eLpNorm (fun y => r (t, y)) 2 (volume.restrict (K₁ n))).toReal) ∧
      MemLp (fun t => eLpNorm (fun y => u (t, y)) 2 (volume.restrict (K₁ n)) +
        eLpNorm (fun y => r (t, y)) 2 (volume.restrict (K₁ n)))
        2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    intro n
    obtain ⟨C, hC0, hbound⟩ := lionsSliceBoundOfRadius hd U γ ε T
      hγ hε hT hLip hU0 hConf φ hφ δ δ.1 (K n) (K₁ n)
      (hK n) (hK₁ n) (hK₁def n) le_rfl
    obtain ⟨S, hS, hsmooth, hderiv, htime⟩ := hbound u r hu hr
    refine ⟨C, S, hC0, hS, ?_, ?_, htime⟩
    · intro t ht
      have h := hsmooth t ht
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
    · intro k t ht x hx
      exact hderiv k t ht x hx
  choose Cks Sns hCks hSnull hSnSmooth hSnBounds hSnTime using hn
  let S : Set ℝ := Ioo (0 : ℝ) T ∩ {t | ∀ n, t ∈ Sns n}
  have hSsubset : S ⊆ Ioo (0 : ℝ) T := inter_subset_left
  have hSae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), t ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_all_iff.2 fun n => ae_iff.mpr (hSnull n)] with t htI ht
    exact ⟨htI, ht⟩
  have hSnull' : (volume.restrict (Ioo 0 T)) Sᶜ = 0 := ae_iff.mp hSae
  refine ⟨S, Cks, ?_, hSsubset, hSnull', ?_, ?_, ?_, ?_⟩
  · intro n k
    exact hCks n k
  · intro t ht
    have h := hSnSmooth 0 t (ht.2 0)
    exact ⟨h.1, h.2.1⟩
  · intro n k t ht x hx
    simpa [K] using hSnBounds n k t (ht.2 n) x hx
  · intro n t ht
    have h := hSnSmooth n t (ht.2 n)
    exact ⟨h.2.2.1, h.2.2.2⟩
  · exact hSnTime

private theorem lionsMollifiedMemLpOnCompact {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (f : Phase d → ℝ) (hf : MemLp f 2 (GKEK.gibbs U ε))
    (K : Set (Phase d)) (hK : IsCompact K) :
    MemLp f 2 (volume.restrict K) := by
  obtain ⟨a, b, ha, hab, hbounds⟩ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).2 K hK
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => ‖(WithLp.ofLp x).2‖)
    fun_prop
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρₑ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hρcont : Continuous ρ := Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρmeas : Measurable ρₑ := ENNReal.measurable_ofReal.comp hρcont.measurable
  have hleft : volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) =
      volume.restrict K := by
    exact MeasureTheory.withDensity_indicator_one hK.measurableSet
  have hpoint : ∀ x : Phase d,
      K.indicator (fun _ => (1 : ℝ≥0∞)) x ≤ ENNReal.ofReal a⁻¹ * ρₑ x := by
    intro x
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx]
      have hreal : 1 ≤ a⁻¹ * ρ x := by
        calc
          1 = a⁻¹ * a := by field_simp [ne_of_gt ha]
          _ ≤ a⁻¹ * ρ x := mul_le_mul_of_nonneg_left (hbounds x hx).1
            (inv_nonneg.mpr ha.le)
      have hnonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hx]
  have hmeasure : volume.restrict K ≤ ENNReal.ofReal a⁻¹ • GKEK.gibbs U ε := by
    calc
      volume.restrict K = volume.withDensity (K.indicator fun _ => (1 : ℝ≥0∞)) := hleft.symm
      _ ≤ volume.withDensity (fun x => ENNReal.ofReal a⁻¹ * ρₑ x) :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal a⁻¹ • volume.withDensity ρₑ := by
        change volume.withDensity (ENNReal.ofReal a⁻¹ • ρₑ) = _
        exact MeasureTheory.withDensity_smul (ENNReal.ofReal a⁻¹) hρmeas
      _ = ENNReal.ofReal a⁻¹ • GKEK.gibbs U ε := by
        simp [ρₑ, ρ, GKEK.gibbs, GKEK.gibbsDensity]
  exact (hf.smul_measure (by simp)).mono_measure hmeasure

private theorem lionsMollifiedInitialLocallyIntegrable {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (ε : ℝ) (hε : 0 < ε)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε)) : LocallyIntegrable f volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  letI instMollInitialFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hfK := lionsMollifiedMemLpOnCompact hd U ε hε hLip hU0 hConf f hf K hK
  exact hfK.integrable (by norm_num)

private theorem lionsMollifiedPhaseMollifyEqConvolution {d : ℕ}
    (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ}) (f : Phase d → ℝ) :
    phaseMollify φ δ f =
      f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] phaseMollifier φ δ := by
  funext x
  rfl

private theorem lionsMollifiedInitialContDiff {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (f : Phase d → ℝ) (hf : LocallyIntegrable f volume) :
    ContDiff ℝ ∞ (phaseMollify φ δ f) := by
  have hcompact : HasCompactSupport (phaseMollifier φ δ) := by
    change IsCompact (tsupport (phaseMollifier φ δ))
    exact (isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _) (lionsMollifiedKernelTsupport φ hφ δ)
  rw [lionsMollifiedPhaseMollifyEqConvolution φ δ f]
  exact hcompact.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hf
    (lionsMollifiedKernelContDiff φ hφ δ)

private theorem lionsMollifiedMemLpOnStripCompact {d : ℕ} (hd : 1 ≤ d)
    (U : Pos d → ℝ) (ε T : ℝ) (hε : 0 < ε) (hLip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q) (hConf : QuadraticallyConfined U)
    (F : ℝ × Phase d → ℝ)
    (hF : MemLp F 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (K : Set (Phase d)) (hK : IsCompact K) :
    MemLp F 2 ((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K)) := by
  obtain ⟨a, b, ha, hab, hbounds⟩ :=
    (kineticDivergenceFiniteWeight hd U ε hε hLip hU0 hConf).2 K hK
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => ‖(WithLp.ofLp x).2‖)
    fun_prop
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρₑ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hρcont : Continuous ρ := Real.continuous_exp.comp (hham.neg.div_const ε)
  have hρmeas : Measurable ρₑ := ENNReal.measurable_ofReal.comp hρcont.measurable
  let μ₀ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) T)).prod volume
  let B : Set (ℝ × Phase d) := Ioo (0 : ℝ) T ×ˢ K
  have hBmeas : MeasurableSet B := isOpen_Ioo.measurableSet.prod hK.measurableSet
  have hleft : μ₀.restrict B = μ₀.withDensity (B.indicator fun _ => (1 : ℝ≥0∞)) := by
    exact (MeasureTheory.withDensity_indicator_one hBmeas).symm
  have hpoint : ∀ z : ℝ × Phase d,
      B.indicator (fun _ => (1 : ℝ≥0∞)) z ≤
        ENNReal.ofReal a⁻¹ * ρₑ z.2 := by
    intro z
    by_cases hz : z ∈ B
    · change z.1 ∈ Ioo (0 : ℝ) T ∧ z.2 ∈ K at hz
      have hzK : z.2 ∈ K := hz.2
      rw [Set.indicator_of_mem hz]
      have hreal : 1 ≤ a⁻¹ * ρ z.2 := by
        calc
          1 = a⁻¹ * a := by field_simp [ne_of_gt ha]
          _ ≤ a⁻¹ * ρ z.2 := mul_le_mul_of_nonneg_left (hbounds z.2 hzK).1
            (inv_nonneg.mpr ha.le)
      have hnonneg : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hnonneg]
      exact ENNReal.ofReal_le_ofReal hreal
    · simp [Set.indicator, hz]
  have hweighted : μ₀.withDensity (fun z => ρₑ z.2) =
      (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) := by
    dsimp [μ₀]
    rw [← prod_withDensity_right hρmeas]
    simp [ρₑ, ρ, GKEK.gibbs, GKEK.gibbsDensity]
  have hmeasure : μ₀.restrict B ≤
      ENNReal.ofReal a⁻¹ •
        ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
    calc
      μ₀.restrict B = μ₀.withDensity (B.indicator fun _ => (1 : ℝ≥0∞)) := hleft
      _ ≤ μ₀.withDensity (fun z => ENNReal.ofReal a⁻¹ * ρₑ z.2) :=
        MeasureTheory.withDensity_mono (ae_of_all _ hpoint)
      _ = ENNReal.ofReal a⁻¹ • μ₀.withDensity (fun z => ρₑ z.2) := by
        change μ₀.withDensity (fun z => ENNReal.ofReal a⁻¹ • ρₑ z.2) = _
        exact withDensity_smul _ (hρmeas.comp measurable_snd)
      _ = ENNReal.ofReal a⁻¹ •
          ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) := by
        rw [hweighted]
  have hrestrict : μ₀.restrict B =
      (volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict K) := by
    dsimp [μ₀, B]
    rw [Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
      (Ioo (0 : ℝ) T), Measure.restrict_restrict hBmeas]
    have hsets : (Ioo 0 T ×ˢ K) ∩ (Ioo (0 : ℝ) T ×ˢ Set.univ) =
        Ioo (0 : ℝ) T ×ˢ K := by
      ext ⟨t, y⟩
      simp only [mem_inter_iff, mem_prod, mem_univ]
      constructor
      · rintro ⟨⟨ht, hy⟩, ht'⟩
        exact ⟨ht, hy⟩
      · rintro ⟨ht, hy⟩
        exact ⟨⟨ht, hy⟩, ⟨ht, trivial⟩⟩
    rw [hsets]
    exact (Measure.prod_restrict (μ := volume) (ν := volume)
      (Ioo (0 : ℝ) T) K).symm
  rw [← hrestrict]
  exact (hF.smul_measure (by simp)).mono_measure hmeasure

private theorem lionsMollifiedKernelProductIntegrable {d : ℕ}
    (K : Set (Phase d)) (hK : IsCompact K) (f k : Phase d → ℝ)
    (hk : Continuous k) (hksupp : tsupport k ⊆ K)
    (hf : MemLp f 2 (volume.restrict K)) :
    Integrable (fun y => f y * k y) volume := by
  letI instMollKernelFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hfInt : Integrable f (volume.restrict K) := hf.integrable (by norm_num)
  have hOn : IntegrableOn (fun y => f y * k y) K volume :=
    IntegrableOn.mul_continuousOn hfInt hk.continuousOn hK
  have hsupp : Function.support (fun y => f y * k y) ⊆ K := by
    exact (subset_tsupport _).trans (tsupport_mul_subset_right.trans hksupp)
  exact (integrableOn_iff_integrable_of_support_subset hsupp).mp hOn

private theorem lionsMollifiedAdjointKernelAEMeasurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (k : Phase d → ℝ)
    (hk : ContDiff ℝ ∞ k) (x : Phase d) (K : Set (Phase d)) :
    AEStronglyMeasurable
      (fun y => GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z => k (x - z)) y) (volume.restrict K) := by
  have hgrad : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y : Phase d =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U y.q))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp
        (WithLp.continuous_fst 2 (Pos d) (Pos d)).measurable)
  let J : (Phase d × Pos d) × Phase d → ℝ := fun a =>
    -inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      γ * (d : ℝ) * k (a.2 - a.1.1) +
      γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)
  have hJ : ContDiff ℝ ∞ J := by
    simpa [J] using lionsMollifiedAdjointKernelFamilyContDiff γ ε k hk
  have hargs : Measurable (fun y : Phase d => ((y, gradient U y.q), x)) :=
    (measurable_id.prodMk hgrad).prodMk measurable_const
  have hmeas : Measurable (fun y : Phase d => J ((y, gradient U y.q), x)) :=
    hJ.continuous.measurable.comp hargs
  have heq (y : Phase d) : J ((y, gradient U y.q), x) =
      GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun z => k (x - z)) y := by
    simp [J, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
  have hAEM : AEStronglyMeasurable
      (fun y : Phase d => J ((y, gradient U y.q), x)) volume :=
    hmeas.aestronglyMeasurable
  have hAEM' : AEStronglyMeasurable
      (fun y : Phase d => J ((y, gradient U y.q), x)) (volume.restrict K) :=
    hAEM.mono_measure (Measure.restrict_le_self (μ := volume) (s := K))
  exact hAEM'.congr (ae_of_all _ fun y => (heq y).symm)

private theorem lionsMollifiedAdjointKernelMeasurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (k : Phase d → ℝ) (hk : ContDiff ℝ ∞ k) :
    Measurable (fun z : Phase d × Phase d =>
      GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => k (z.1 - y0)) z.2) := by
  have hgrad : Measurable (fun y : Phase d => gradient U y.q) := by
    change Measurable (fun y : Phase d =>
      (InnerProductSpace.toDual ℝ (Pos d)).symm (fderiv ℝ U y.q))
    exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
      ((measurable_fderiv ℝ U).comp
        (WithLp.continuous_fst 2 (Pos d) (Pos d)).measurable)
  let J : (Phase d × Pos d) × Phase d → ℝ := fun a =>
    -inner ℝ a.1.1.p (GKEK.gradQ (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      inner ℝ (a.1.2 + γ • a.1.1.p)
        (GKEK.gradP (fun z => k (a.2 - z.2)) (0, a.1.1)) +
      γ * (d : ℝ) * k (a.2 - a.1.1) +
      γ * ε * GKEK.lapP (fun z => k (a.2 - z.2)) (0, a.1.1)
  have hJ : ContDiff ℝ ∞ J := by
    simpa [J] using lionsMollifiedAdjointKernelFamilyContDiff γ ε k hk
  have hargs : Measurable (fun z : Phase d × Phase d =>
      ((z.2, gradient U z.2.q), z.1)) :=
    (measurable_snd.prodMk (hgrad.comp measurable_snd)).prodMk measurable_fst
  have hmeas : Measurable (fun z : Phase d × Phase d =>
      J ((z.2, gradient U z.2.q), z.1)) :=
    hJ.continuous.measurable.comp hargs
  have heq (z : Phase d × Phase d) :
      J ((z.2, gradient U z.2.q), z.1) =
        GKEK.phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => k (z.1 - y0)) z.2 := by
    simp [J, GKEK.phaseLebesgueAdjointFor, GKEK.spatialLebesgueAdjointFor,
      GKEK.spatialLebesgueAdjoint]
  have hfun : (fun z : Phase d × Phase d =>
      GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => k (z.1 - y0)) z.2) =
      (fun z => J ((z.2, gradient U z.2.q), z.1)) := by
    funext z
    exact (heq z).symm
  rw [hfun]
  exact hmeas

private theorem lionsMollifiedRepresentativeConvolutionsMeasurable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u r : ℝ × Phase d → ℝ) (hu : Measurable u) (hr : Measurable r) :
    Measurable (fun z : ℝ × Phase d =>
      phaseMollify φ δ (fun y => u (z.1, y)) z.2) ∧
    Measurable (fun z : ℝ × Phase d =>
      (∫ y, u (z.1, y) * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (z.2 - y0)) y ∂volume) +
      phaseMollify φ δ (fun y => r (z.1, y)) z.2) := by
  letI instMollPhaseVolumeSFinite : SFinite (volume : Measure (Phase d)) := inferInstance
  have hk : Continuous (phaseMollifier φ δ) :=
    (lionsMollifiedKernelContDiff φ hφ δ).continuous
  have hKernel : Measurable (fun w : (ℝ × Phase d) × Phase d =>
      phaseMollifier φ δ (w.1.2 - w.2)) :=
    hk.measurable.comp ((measurable_snd.comp measurable_fst).sub measurable_snd)
  have hUarg : Measurable (fun w : (ℝ × Phase d) × Phase d => (w.1.1, w.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hUintegrand : Measurable (fun w : (ℝ × Phase d) × Phase d =>
      u (w.1.1, w.2) * phaseMollifier φ δ (w.1.2 - w.2)) :=
    (hu.comp hUarg).mul hKernel
  have hUstrong : StronglyMeasurable (fun w : (ℝ × Phase d) × Phase d =>
      u (w.1.1, w.2) * phaseMollifier φ δ (w.1.2 - w.2)) :=
    hUintegrand.stronglyMeasurable
  have hUconv : Measurable (fun z : ℝ × Phase d =>
      ∫ y, u (z.1, y) * phaseMollifier φ δ (z.2 - y) ∂volume) := by
    exact (hUstrong.integral_prod_right' (ν := (volume : Measure (Phase d)))).measurable
  have hadj : Measurable (fun z : Phase d × Phase d =>
      phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (z.1 - y0)) z.2) :=
    lionsMollifiedAdjointKernelMeasurable U γ ε
      (phaseMollifier φ δ) (lionsMollifiedKernelContDiff φ hφ δ)
  have hAdjarg : Measurable (fun w : (ℝ × Phase d) × Phase d => (w.1.2, w.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hUAdjIntegrand : Measurable (fun w : (ℝ × Phase d) × Phase d =>
      u (w.1.1, w.2) *
        phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (w.1.2 - y0)) w.2) := by
    have hAdjPart : Measurable (fun w : (ℝ × Phase d) × Phase d =>
        phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (w.1.2 - y0)) w.2) :=
      by
        change Measurable (fun w : (ℝ × Phase d) × Phase d =>
          (fun z : Phase d × Phase d => phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (z.1 - y0)) z.2) (w.1.2, w.2))
        exact hadj.comp hAdjarg
    exact (hu.comp hUarg).mul hAdjPart
  have hUAdjStrong : StronglyMeasurable (fun w : (ℝ × Phase d) × Phase d =>
      u (w.1.1, w.2) *
        phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (w.1.2 - y0)) w.2) :=
    hUAdjIntegrand.stronglyMeasurable
  have hUAdjConv : Measurable (fun z : ℝ × Phase d =>
      ∫ y, u (z.1, y) * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (z.2 - y0)) y ∂volume) := by
    exact (hUAdjStrong.integral_prod_right' (ν := (volume : Measure (Phase d)))).measurable
  have hRarg : Measurable (fun w : (ℝ × Phase d) × Phase d => (w.1.1, w.2)) := hUarg
  have hRintegrand : Measurable (fun w : (ℝ × Phase d) × Phase d =>
      r (w.1.1, w.2) * phaseMollifier φ δ (w.1.2 - w.2)) :=
    (hr.comp hRarg).mul hKernel
  have hRstrong : StronglyMeasurable (fun w : (ℝ × Phase d) × Phase d =>
      r (w.1.1, w.2) * phaseMollifier φ δ (w.1.2 - w.2)) :=
    hRintegrand.stronglyMeasurable
  have hRconv : Measurable (fun z : ℝ × Phase d =>
      ∫ y, r (z.1, y) * phaseMollifier φ δ (z.2 - y) ∂volume) := by
    exact (hRstrong.integral_prod_right' (ν := (volume : Measure (Phase d)))).measurable
  constructor
  · simpa only [phaseMollify] using hUconv
  · simpa only [phaseMollify] using (show Measurable (fun z : ℝ × Phase d =>
        (∫ y, u (z.1, y) * phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (z.2 - y0)) y ∂volume) +
        ∫ y, r (z.1, y) * phaseMollifier φ δ (z.2 - y) ∂volume) from by
      exact hUAdjConv.add hRconv)

private theorem lionsMollifiedRepresentativeConvolutionsMemLp {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u r : ℝ × Phase d → ℝ) (hu : MemLp u 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (huMeas : Measurable u) (hrMeas : Measurable r) (x : Phase d) :
    MemLp (fun t => phaseMollify φ δ (fun y => u (t, y)) x) 2
      (volume.restrict (Ioo 0 T)) ∧
    MemLp (fun t => (∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
      phaseMollify φ δ (fun y => r (t, y)) x) 2 (volume.restrict (Ioo 0 T)) := by
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  have hx : x ∈ Metric.closedBall (0 : Phase d) (n : ℝ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hn.le
  obtain ⟨S, Ck, hCk, _, hSnull, _, hBounds, hLocal, hTime⟩ :=
    lionsMollifiedGlobalSliceBounds hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ u r hu hr
  have hmeas := lionsMollifiedRepresentativeConvolutionsMeasurable U γ ε φ hφ δ u r
    huMeas hrMeas
  let v : ℝ → ℝ := fun t => phaseMollify φ δ (fun y => u (t, y)) x
  let w : ℝ → ℝ := fun t =>
    (∫ y, u (t, y) * phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
    phaseMollify φ δ (fun y => r (t, y)) x
  have hvMeas : Measurable v := by
    exact hmeas.1.comp (measurable_id.prodMk measurable_const)
  have hwMeas : Measurable w := by
    exact hmeas.2.comp (measurable_id.prodMk measurable_const)
  let g : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (fun y => u (t, y)) 2
        (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))) +
      eLpNorm (fun y => r (t, y)) 2
        (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))
  have hg : MemLp g 2 (volume.restrict (Ioo 0 T)) := by
    simpa [g] using hTime n
  let c : ℝ := Ck n 0
  have hc : 0 ≤ c := hCk n 0
  have hmajor : MemLp (fun t => ENNReal.ofReal c * g t) 2
      (volume.restrict (Ioo 0 T)) := by
    rw [memLp_iff, MeasureTheory.eLpNorm_const_mul_ennreal hg.aestronglyMeasurable]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hg.eLpNorm_lt_top
  have hvBound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖v t‖ₑ ≤ ENNReal.ofReal c * g t := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    have hB' := hBounds n 0 t ht x hx
    have hLoc' := hLocal n t ht
    have hnorm : ‖v t‖ ≤ c *
        ((eLpNorm (fun y => u (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
         (eLpNorm (fun y => r (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal) := by
      have hB'' : ‖v t‖ + ‖w t‖ ≤ c *
          ((eLpNorm (fun y => u (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
           (eLpNorm (fun y => r (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal) := by
        simpa [v, w, c, ← mul_add] using hB'
      exact (le_add_of_nonneg_right (norm_nonneg _)).trans hB''
    have hUfinite := hLoc'.1.eLpNorm_ne_top
    have hRfinite := hLoc'.2.eLpNorm_ne_top
    have hnorm' : |v t| ≤ c *
        ((eLpNorm (fun y => u (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
         (eLpNorm (fun y => r (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal) := by
      simpa only [Real.norm_eq_abs] using hnorm
    calc
      ‖v t‖ₑ = ENNReal.ofReal |v t| := Real.eNorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (c *
          ((eLpNorm (fun y => u (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
           (eLpNorm (fun y => r (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal)) :=
        ENNReal.ofReal_le_ofReal hnorm'
      _ = ENNReal.ofReal c * g t := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hUfinite,
          ENNReal.ofReal_toReal hRfinite]
  have hwBound : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ‖w t‖ₑ ≤ ENNReal.ofReal c * g t := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    have hB' := hBounds n 0 t ht x hx
    have hLoc' := hLocal n t ht
    have hnorm : ‖w t‖ ≤ c *
        ((eLpNorm (fun y => u (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
         (eLpNorm (fun y => r (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal) := by
      have hB'' : ‖v t‖ + ‖w t‖ ≤ c *
          ((eLpNorm (fun y => u (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
           (eLpNorm (fun y => r (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal) := by
        simpa [v, w, c, ← mul_add] using hB'
      exact (le_add_of_nonneg_left (norm_nonneg _)).trans hB''
    have hUfinite := hLoc'.1.eLpNorm_ne_top
    have hRfinite := hLoc'.2.eLpNorm_ne_top
    have hnorm' : |w t| ≤ c *
        ((eLpNorm (fun y => u (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
         (eLpNorm (fun y => r (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal) := by
      simpa only [Real.norm_eq_abs] using hnorm
    calc
      ‖w t‖ₑ = ENNReal.ofReal |w t| := Real.eNorm_eq_ofReal_abs _
      _ ≤ ENNReal.ofReal (c *
          ((eLpNorm (fun y => u (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
           (eLpNorm (fun y => r (t, y)) 2
            (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal)) :=
        ENNReal.ofReal_le_ofReal hnorm'
      _ = ENNReal.ofReal c * g t := by
        rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add ENNReal.toReal_nonneg
          ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hUfinite,
          ENNReal.ofReal_toReal hRfinite]
  exact ⟨hmajor.mono'_eNorm hvMeas.aestronglyMeasurable hvBound,
    hmajor.mono'_eNorm hwMeas.aestronglyMeasurable hwBound⟩

private theorem lionsMollifiedMeasurableRepresentatives {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε))) :
    ∃ uRep rRep : ℝ × Phase d → ℝ,
      Measurable uRep ∧ Measurable rRep ∧
      Function.uncurry u =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)] uRep ∧
      r =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)] rRep := by
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)
  let uRep : ℝ × Phase d → ℝ := hu.aestronglyMeasurable.mk (Function.uncurry u)
  let rRep : ℝ × Phase d → ℝ := hr.aestronglyMeasurable.mk r
  refine ⟨uRep, rRep, ?_, ?_, ?_, ?_⟩
  · exact hu.aestronglyMeasurable.measurable_mk
  · exact hr.aestronglyMeasurable.measurable_mk
  · simpa [uRep, μ] using hu.aestronglyMeasurable.ae_eq_mk
  · simpa [rRep, μ] using hr.aestronglyMeasurable.ae_eq_mk

private theorem lionsMollifiedWeightedAEToLebesgue {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (f g : ℝ × Phase d → ℝ)
    (hfg : f =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)] g) :
    f =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod volume] g := by
  have hU : Continuous U := hLip.continuous
  have hq : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => (WithLp.ofLp x).1)
    fun_prop
  have hp : Continuous (fun x : Phase d => ‖x.p‖) := by
    change Continuous (fun x : WithLp 2 (Pos d × Pos d) => ‖(WithLp.ofLp x).2‖)
    fun_prop
  have hham : Continuous (GKEK.ham U) := by
    unfold GKEK.ham
    exact (hU.comp hq).add ((continuous_pow 2).comp hp |>.div_const 2)
  let ρ : Phase d → ℝ := GKEK.gibbsDensity U ε
  let ρₑ : Phase d → ℝ≥0∞ := fun x => ENNReal.ofReal (ρ x)
  have hρmeas : Measurable ρₑ :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp (hham.neg.div_const ε)).measurable
  let μ₀ : Measure (ℝ × Phase d) := (volume.restrict (Ioo (0 : ℝ) T)).prod volume
  have hweighted : μ₀.withDensity (fun z => ρₑ z.2) =
      (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε) := by
    dsimp [μ₀]
    rw [← prod_withDensity_right hρmeas]
    simp [ρₑ, ρ, GKEK.gibbs, GKEK.gibbsDensity]
  have hfg' : f =ᵐ[μ₀.withDensity (fun z => ρₑ z.2)] g := by
    rw [hweighted]
    exact hfg
  have hfg'' : ∀ᵐ z ∂μ₀, ρₑ z.2 ≠ 0 → f z = g z := by
    exact (ae_withDensity_iff (hρmeas.comp measurable_snd)).mp hfg'
  have hρpos (z : ℝ × Phase d) : ρₑ z.2 ≠ 0 := by
    dsimp [ρₑ, ρ]
    apply ne_of_gt
    apply ENNReal.ofReal_pos.mpr
    exact Real.exp_pos _
  filter_upwards [hfg''] with z hz
  exact hz (hρpos z)

private theorem lionsMollifiedRepresentativeAETimeSlices {d : ℕ}
    (U : Pos d → ℝ) (ε T : ℝ) (hLip : LocallyLipschitz U)
    (u : ℝ → Phase d → ℝ) (r uRep rRep : ℝ × Phase d → ℝ)
    (huRep : Function.uncurry u =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod
      (GKEK.gibbs U ε)] uRep)
    (hrRep : r =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod
      (GKEK.gibbs U ε)] rRep) :
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      (fun y => u t y) =ᵐ[volume] (fun y => uRep (t, y))) ∧
    (∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      (fun y => r (t, y)) =ᵐ[volume] (fun y => rRep (t, y))) := by
  have huVol := lionsMollifiedWeightedAEToLebesgue U ε T hLip
    (Function.uncurry u) uRep huRep
  have hrVol := lionsMollifiedWeightedAEToLebesgue U ε T hLip r rRep hrRep
  exact ⟨MeasureTheory.Measure.ae_ae_eq_curry_of_prod huVol,
    MeasureTheory.Measure.ae_ae_eq_curry_of_prod hrVol⟩

private theorem lionsMollifiedRepresentativeGoodTimes {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u : ℝ → Phase d → ℝ) (r uRep rRep : ℝ × Phase d → ℝ)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)))
    (huRep : Function.uncurry u =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod
      (GKEK.gibbs U ε)] uRep)
    (hrRep : r =ᵐ[(volume.restrict (Ioo (0 : ℝ) T)).prod
      (GKEK.gibbs U ε)] rRep) :
    ∃ S : Set ℝ, S ⊆ Ioo (0 : ℝ) T ∧ (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
      (∀ t ∈ S,
        ContDiff ℝ ∞ (fun x : Phase d => phaseMollify φ δ (fun y => u t y) x) ∧
        ContDiff ℝ ∞ (fun x : Phase d =>
          (∫ y, uRep (t, y) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          phaseMollify φ δ (fun y => rRep (t, y)) x) ∧
        (fun y => u t y) =ᵐ[volume] (fun y => uRep (t, y)) ∧
        (fun y => r (t, y)) =ᵐ[volume] (fun y => rRep (t, y)) ∧
        ∀ x, (∫ y, uRep (t, y) * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          phaseMollify φ δ (fun y => rRep (t, y)) x =
          (∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          phaseMollify φ δ (fun y => r (t, y)) x) := by
  obtain ⟨S₀, Ck, _, hS₀sub, hS₀null, hS₀smooth, _, _, _⟩ :=
    lionsMollifiedGlobalSliceBounds hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ
      (Function.uncurry u) r hu hr
  have hrep := lionsMollifiedRepresentativeAETimeSlices U ε T hLip
    u r uRep rRep huRep hrRep
  let S : Set ℝ := S₀ ∩ {t | (fun y => u t y) =ᵐ[volume] (fun y => uRep (t, y)) ∧
    (fun y => r (t, y)) =ᵐ[volume] (fun y => rRep (t, y))}
  have hSsubset : S ⊆ Ioo (0 : ℝ) T := (inter_subset_left.trans hS₀sub)
  have hSae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), t ∈ S := by
    filter_upwards [ae_iff.mpr hS₀null, hrep.1, hrep.2] with t ht₀ htu htr
    exact ⟨ht₀, htu, htr⟩
  have hSnull : (volume.restrict (Ioo 0 T)) Sᶜ = 0 := ae_iff.mp hSae
  refine ⟨S, hSsubset, hSnull, ?_⟩
  intro t ht
  have hgood := hS₀smooth t ht.1
  have htu := ht.2.1
  have htr := ht.2.2
  have hAdjEq (x : Phase d) :
      (∫ y, uRep (t, y) * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) =
      ∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [htu] with y hy
    simp [hy]
  have hRconvEq (x : Phase d) :
      phaseMollify φ δ (fun y => rRep (t, y)) x =
        phaseMollify φ δ (fun y => r (t, y)) x := by
    unfold phaseMollify
    apply MeasureTheory.integral_congr_ae
    filter_upwards [htr] with y hy
    simp [hy]
  have hformula (x : Phase d) :
      (∫ y, uRep (t, y) * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
        phaseMollify φ δ (fun y => rRep (t, y)) x =
      (∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
        phaseMollify φ δ (fun y => r (t, y)) x := by
    rw [hAdjEq, hRconvEq]
  have hDsmooth : ContDiff ℝ ∞ (fun x : Phase d =>
      (∫ y, uRep (t, y) * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
      phaseMollify φ δ (fun y => rRep (t, y)) x) := by
    have hfun : (fun x : Phase d =>
        (∫ y, uRep (t, y) * phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
        phaseMollify φ δ (fun y => rRep (t, y)) x) =
        (fun x : Phase d =>
          (∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          phaseMollify φ δ (fun y => r (t, y)) x) := by
      funext x
      exact hformula x
    rw [hfun]
    exact hgood.2
  exact ⟨hgood.1, hDsmooth, htu, htr, hformula⟩

private theorem lionsMollifiedAdjointProductIntegrable {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U) (k : Phase d → ℝ)
    (hk : ContDiff ℝ ∞ k) (x : Phase d) (K : Set (Phase d))
    (hK : IsCompact K)
    (haSupp : tsupport (fun y => GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => k (x - z)) y) ⊆ K)
    (f : Phase d → ℝ) (hf : MemLp f 2 (volume.restrict K)) :
    Integrable (fun y => f y * GKEK.phaseLebesgueAdjointFor .forward U γ ε
      (fun z => k (x - z)) y) volume := by
  let a : Phase d → ℝ := fun y =>
    GKEK.phaseLebesgueAdjointFor .forward U γ ε (fun z => k (x - z)) y
  obtain ⟨C, hC, hbound⟩ :=
    lionsMollifiedAdjointKernelBoundOnCompact U γ ε hLip k hk x K hK
  have hbound' : ∀ᵐ y ∂(volume.restrict K), ‖a y‖ ≤ C := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    exact hbound y hy
  letI instMollAdjointFiniteK : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  have hfInt : Integrable f (volume.restrict K) := hf.integrable (by norm_num)
  have haAEM : AEStronglyMeasurable a (volume.restrict K) := by
    simpa [a] using lionsMollifiedAdjointKernelAEMeasurable U γ ε k hk x K
  have hOn : IntegrableOn (fun y => f y * a y) K volume := by
    exact hfInt.mul_bdd haAEM hbound'
  have hprodSupp : Function.support (fun y => f y * a y) ⊆ K := by
    exact (subset_tsupport _).trans (tsupport_mul_subset_right.trans (by
      simpa [a] using haSupp))
  exact (integrableOn_iff_integrable_of_support_subset hprodSupp).mp hOn

private theorem lionsMollifiedTranslatedKernelSupport {d : ℕ}
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    tsupport (fun y => phaseMollifier φ δ (x - y)) ⊆ Metric.closedBall x δ.1 := by
  have hcomp : tsupport (fun y : Phase d => phaseMollifier φ δ (x - y)) ⊆
      (fun y => x - y) ⁻¹' tsupport (phaseMollifier φ δ) :=
    tsupport_comp_subset_preimage (phaseMollifier φ δ) (by fun_prop)
  intro y hy
  have hball := Metric.mem_closedBall.mp
    (lionsMollifiedKernelTsupport φ hφ δ (hcomp hy))
  have hnorm : ‖x - y‖ ≤ δ.1 := by simpa only [dist_zero_right] using hball
  have hdist : dist y x = ‖x - y‖ := by rw [dist_eq_norm, norm_sub_rev]
  exact Metric.mem_closedBall.mpr (hdist ▸ hnorm)

private theorem lionsMollifiedPointwiseTestFactorization {d : ℕ}
    (U : Pos d → ℝ) (γ ε : ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d)
    (u : Phase d → ℝ) (hu : MemLp u 2 (volume.restrict (Metric.closedBall x δ.1)))
    (a b : ℝ) :
    ∫ y, u y * (a * phaseMollifier φ δ (x - y) +
      b * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y) ∂volume =
      a * phaseMollify φ δ u x + b *
        ∫ y, u y * phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume := by
  let K : Set (Phase d) := Metric.closedBall x δ.1
  let k : Phase d → ℝ := phaseMollifier φ δ
  let A : Phase d → ℝ := fun y => phaseLebesgueAdjointFor .forward U γ ε
    (fun y0 => k (x - y0)) y
  have hK : IsCompact K := isCompact_closedBall x δ.1
  have hkcont : Continuous k :=
    (lionsMollifiedKernelContDiff φ hφ δ).continuous
  have hkSupp : tsupport (fun y => k (x - y)) ⊆ K := by
    simpa [K, k] using lionsMollifiedTranslatedKernelSupport φ hφ δ x
  have hASupp : tsupport A ⊆ K := by
    simpa [A, k, K] using lionsMollifiedAdjointKernelSupportBall U γ ε k x δ.1
      (by simpa [k] using lionsMollifiedKernelTsupport φ hφ δ)
  have hUk : Integrable (fun y => u y * k (x - y)) volume := by
    apply lionsMollifiedKernelProductIntegrable K hK u (fun y => k (x - y))
      (hkcont.comp (by fun_prop)) hkSupp hu
  have hUA : Integrable (fun y => u y * A y) volume := by
    simpa [A] using lionsMollifiedAdjointProductIntegrable U γ ε hLip k
      (lionsMollifiedKernelContDiff φ hφ δ) x K hK hASupp u hu
  have hUk' : Integrable (fun y => a * (u y * k (x - y))) volume := hUk.const_mul a
  have hUA' : Integrable (fun y => b * (u y * A y)) volume := hUA.const_mul b
  calc
    ∫ y, u y * (a * k (x - y) + b * A y) ∂volume =
        ∫ y, (a * (u y * k (x - y)) + b * (u y * A y)) ∂volume := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with y
          dsimp [A]
          ring
    _ = (∫ y, a * (u y * k (x - y)) ∂volume) +
        ∫ y, b * (u y * A y) ∂volume := integral_add hUk' hUA'
    _ = a * (∫ y, u y * k (x - y) ∂volume) +
        b * (∫ y, u y * A y ∂volume) := by
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = a * phaseMollify φ δ u x +
        b * ∫ y, u y * phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume := by
          simp only [phaseMollify, k, A]

private theorem lionsMollifiedProductAdjoint {d : ℕ} (U : Pos d → ℝ)
    (γ ε : ℝ) (θ : ℝ → ℝ) (k : Phase d → ℝ)
    (hk : ContDiff ℝ ∞ k) (x : Phase d)
    (t : ℝ) (y : Phase d) :
    GKEK.spacetimeLebesgueAdjointFor .forward U γ ε
        (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => k (x - y0)) y := by
  have hphaseq : ContDiff ℝ ∞ (fun q : Pos d => Phase.mk q y.p) := by
    change ContDiff ℝ ∞ (fun q => WithLp.toLp 2 (q, y.p))
    exact WithLp.contDiff_toLp.comp (contDiff_id.prodMk contDiff_const)
  have hphasep : ContDiff ℝ ∞ (fun p : Pos d => Phase.mk y.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (y.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hargq : ContDiff ℝ ∞ (fun q : Pos d => x - Phase.mk q y.p) :=
    contDiff_const.sub hphaseq
  have hargp : ContDiff ℝ ∞ (fun p : Pos d => x - Phase.mk y.q p) :=
    contDiff_const.sub hphasep
  have hkq : ContDiff ℝ ∞ (fun q : Pos d => k (x - Phase.mk q y.p)) := hk.comp hargq
  have hkp : ContDiff ℝ ∞ (fun p : Pos d => k (x - Phase.mk y.q p)) := hk.comp hargp
  have hq : GKEK.gradQ (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradQ (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun q : Pos d => θ t * k (x - Phase.mk q y.p)) y.q = _
    exact lionsMollifiedGradientScale (θ t)
      (fun q : Pos d => k (x - Phase.mk q y.p)) y.q
      (hkq.differentiable (by norm_num) y.q)
  have hp : GKEK.gradP (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t • GKEK.gradP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change gradient (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    exact lionsMollifiedGradientScale (θ t)
      (fun p : Pos d => k (x - Phase.mk y.q p)) y.p
      (hkp.differentiable (by norm_num) y.p)
  have hlap : GKEK.lapP (fun z : ℝ × Phase d => θ z.1 * k (x - z.2)) (t, y) =
      θ t * GKEK.lapP (fun z : ℝ × Phase d => k (x - z.2)) (0, y) := by
    change Δ (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) y.p = _
    have h := InnerProductSpace.laplacian_smul (𝕜 := ℝ)
      (f := fun p : Pos d => k (x - Phase.mk y.q p)) (x := y.p) (θ t)
      (hkp.contDiffAt.of_le (by simp))
    have hfun : (fun p : Pos d => θ t * k (x - Phase.mk y.q p)) =
        θ t • (fun p : Pos d => k (x - Phase.mk y.q p)) := by
      funext p
      simp
    rw [hfun]
    simpa [GKEK.lapP] using h
  rw [GKEK.spacetimeLebesgueAdjointFor, GKEK.phaseLebesgueAdjointFor,
    GKEK.spatialLebesgueAdjointFor, GKEK.spatialLebesgueAdjoint]
  simp only [GKEK.gradQ, GKEK.gradP, GKEK.lapP] at hq hp hlap ⊢
  rw [hq, hp, hlap]
  simp only [inner_smul_right]
  ring

private theorem lionsMollifiedProductTestWeakIdentity {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hweak : GKEK.OrdinaryLionsWeakFormR U γ ε T f r u)
    (θ : ℝ → ℝ) (hθcd : ContDiff ℝ ∞ θ)
    (hθcompact : HasCompactSupport θ) (hθT : T ∉ tsupport θ)
    (x : Phase d) :
    ∫ t in Ioo (0 : ℝ) T, ∫ y,
        u t y * (-(deriv θ t * phaseMollifier φ δ (x - y)) -
          θ t * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y) ∂volume ∂volume =
      ∫ t in Ioo (0 : ℝ) T, ∫ y,
        r (t, y) * (θ t * phaseMollifier φ δ (x - y)) ∂volume ∂volume +
        ∫ y, f y * (θ 0 * phaseMollifier φ δ (x - y)) ∂volume := by
  let ψ : ℝ × Phase d → ℝ := fun z =>
    θ z.1 * phaseMollifier φ δ (x - z.2)
  have htest := lionsMollifiedProductTestValid T θ hθcd hθcompact hθT φ hφ δ x
  have h := hweak ψ htest
  have htime := lionsMollifiedProductTimeDerivative θ (phaseMollifier φ δ) x
  have hadj := lionsMollifiedProductAdjoint U γ ε θ (phaseMollifier φ δ)
    (lionsMollifiedKernelContDiff φ hφ δ) x
  convert h using 2
  · simp only [ψ, htime, hadj, zero_mul]
    funext t
    apply MeasureTheory.integral_congr_ae
    filter_upwards [] with y
    ring

private theorem lionsMollifiedScalarProductIdentity {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (δ : {δ : ℝ // 0 < δ})
    (u : ℝ → Phase d → ℝ) (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hu : MemLp (Function.uncurry u) 2
      ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hweak : GKEK.OrdinaryLionsWeakFormR U γ ε T f r u)
    (θ : ℝ → ℝ) (hθcd : ContDiff ℝ ∞ θ)
    (hθcompact : HasCompactSupport θ) (hθT : T ∉ tsupport θ)
    (x : Phase d) :
    ∫ t in Ioo 0 T, (-(deriv θ t * phaseMollify φ δ (u t) x) - θ t *
      ∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
        (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) ∂volume =
    ∫ t in Ioo 0 T, θ t * phaseMollify φ δ (fun y => r (t, y)) x ∂volume +
      θ 0 * phaseMollify φ δ f x := by
  obtain ⟨S, hSnull, hS⟩ := lionsMollifiedSliceL2AtPoint hd U γ ε T hγ hε hT
    hLip hU0 hConf φ hφ δ (Function.uncurry u) r hu hr x
  let k : Phase d → ℝ := phaseMollifier φ δ
  let A : Phase d → ℝ := fun y => phaseLebesgueAdjointFor .forward U γ ε
    (fun y0 => k (x - y0)) y
  have hid := lionsMollifiedProductTestWeakIdentity U γ ε T φ hφ δ u r f hweak
    θ hθcd hθcompact hθT x
  have hL : (fun t => ∫ y, u t y * (-(deriv θ t * k (x - y)) - θ t * A y)
      ∂volume) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t => -(deriv θ t * phaseMollify φ δ (u t) x) -
        θ t * ∫ y, u t y * A y ∂volume) := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    have hs := hS t ht
    have hfct := lionsMollifiedPointwiseTestFactorization U γ ε hLip φ hφ δ x
      (u t) hs.1 (-deriv θ t) (-θ t)
    calc
      ∫ y, u t y * (-(deriv θ t * k (x - y)) - θ t * A y) ∂volume =
          ∫ y, u t y * ((-deriv θ t) * k (x - y) + (-θ t) * A y) ∂volume := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with y
            ring
      _ = (-deriv θ t) * phaseMollify φ δ (u t) x +
          (-θ t) * ∫ y, u t y * A y ∂volume := by simpa [k, A] using hfct
      _ = _ := by ring
  have hR : (fun t => ∫ y, r (t, y) * (θ t * k (x - y)) ∂volume) =ᵐ[
      volume.restrict (Ioo 0 T)]
      (fun t => θ t * phaseMollify φ δ (fun y => r (t, y)) x) := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    have hs := hS t ht
    have hfct := lionsMollifiedPointwiseTestFactorization U γ ε hLip φ hφ δ x
      (fun y => r (t, y)) hs.2 (θ t) 0
    calc
      ∫ y, r (t, y) * (θ t * k (x - y)) ∂volume =
          ∫ y, r (t, y) * (θ t * k (x - y) + 0 * A y) ∂volume := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with y
            ring
      _ = θ t * phaseMollify φ δ (fun y => r (t, y)) x +
          0 * ∫ y, r (t, y) * A y ∂volume := by simpa [k, A] using hfct
      _ = _ := by simp
  have hInit : ∫ y, f y * (θ 0 * k (x - y)) ∂volume =
      θ 0 * phaseMollify φ δ f x := by
    calc
      ∫ y, f y * (θ 0 * k (x - y)) ∂volume =
          ∫ y, θ 0 * (f y * k (x - y)) ∂volume := by
            apply MeasureTheory.integral_congr_ae
            filter_upwards [] with y
            ring
      _ = θ 0 * ∫ y, f y * k (x - y) ∂volume :=
        MeasureTheory.integral_const_mul _ _
      _ = _ := by simp [phaseMollify, k]
  rw [MeasureTheory.integral_congr_ae hL, MeasureTheory.integral_congr_ae hR, hInit] at hid
  exact hid

private theorem lionsMollifiedScalarWeakIdentityOfIntegrable
    (T : ℝ) (θ : ℝ → ℝ) (fδ : ℝ) (uδ A rδ : ℝ → ℝ)
    (hweak : ∫ t in Ioo 0 T, (-(deriv θ t * uδ t) - θ t * A t) ∂volume =
      ∫ t in Ioo 0 T, θ t * rδ t ∂volume + θ 0 * fδ)
    (hu : IntegrableOn (fun t => -(deriv θ t * uδ t)) (Ioo 0 T) volume)
    (hA : IntegrableOn (fun t => θ t * A t) (Ioo 0 T) volume)
    (hr : IntegrableOn (fun t => θ t * rδ t) (Ioo 0 T) volume) :
    ∫ t in Ioo 0 T, -(deriv θ t * uδ t) ∂volume =
      ∫ t in Ioo 0 T, θ t * (A t + rδ t) ∂volume + θ 0 * fδ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 T)
  let g : ℝ → ℝ := fun t => -(deriv θ t * uδ t)
  let a : ℝ → ℝ := fun t => θ t * A t
  let b : ℝ → ℝ := fun t => θ t * rδ t
  have hga : Integrable g μ := by simpa [IntegrableOn, g, μ] using hu
  have haa : Integrable a μ := by simpa [IntegrableOn, a, μ] using hA
  have hbb : Integrable b μ := by simpa [IntegrableOn, b, μ] using hr
  have hweak' : ∫ t, (g t - a t) ∂μ = ∫ t, b t ∂μ + θ 0 * fδ := by
    simpa [g, a, b, μ, sub_eq_add_neg] using hweak
  have hga' : ∫ t, g t ∂μ = ∫ t, (g t - a t) ∂μ + ∫ t, a t ∂μ := by
    rw [MeasureTheory.integral_sub hga haa]
    ring
  calc
    ∫ t, g t ∂μ = ∫ t, (g t - a t) ∂μ + ∫ t, a t ∂μ := hga'
    _ = ∫ t, b t ∂μ + θ 0 * fδ + ∫ t, a t ∂μ := by rw [hweak']
    _ = ∫ t, (a t + b t) ∂μ + θ 0 * fδ := by
      rw [MeasureTheory.integral_add haa hbb]
      ring
    _ = ∫ t in Ioo 0 T, θ t * (A t + rδ t) ∂volume + θ 0 * fδ := by
      simp [a, b, μ, mul_add]

private theorem lionsMollifiedScalarPrimitiveOfWeakDerivative
    (T : ℝ) (hT : 0 < T) (g w : ℝ → ℝ)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ g w 1)
    (hw : IntegrableOn w (Ioo (0 : ℝ) T) volume) :
    ∃ v : ℝ → ℝ,
      g =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] v ∧
      ContinuousOn v (Icc 0 T) ∧
      ∀ᵐ t, t ∈ uIoc (0 : ℝ) T →
        HasDerivAt v (w t) t := by
  obtain ⟨v, hvCont, hEq⟩ := hweak.exists_continuousOn_ae_eq hw
  exact ⟨v, hEq, hvCont,
    hweak.ae_hasDerivAt (hvCont.mono Ioo_subset_Icc_self) hEq hT.le⟩

private theorem lionsMollifiedIntegralOfTSupportSubset {f : ℝ → ℝ} {s : Set ℝ}
    (hs : MeasurableSet s) (hfs : tsupport f ⊆ s) :
    ∫ t, f t ∂volume = ∫ t in s, f t ∂volume := by
  have hEq : f =ᵐ[volume] s.indicator f := by
    filter_upwards [] with t
    by_cases ht : t ∈ s
    · simp [ht]
    · have hnot : t ∉ tsupport f := fun h => ht (hfs h)
      have hnotSupport : t ∉ Function.support f := by
        intro h
        exact hnot ((subset_tsupport (f := f)) h)
      simp [Set.indicator, ht, Function.notMem_support.mp hnotSupport]
  rw [← MeasureTheory.integral_indicator hs]
  exact MeasureTheory.integral_congr_ae hEq

private theorem lionsMollifiedScalarTestsToWeakDerivative
    (T f₀ : ℝ) (g w : ℝ → ℝ)
    (hg : LocallyIntegrableOn g (Ioo (0 : ℝ) T) volume)
    (hw : LocallyIntegrableOn w (Ioo (0 : ℝ) T) volume)
    (hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      T ∉ tsupport θ →
      ∫ t in Ioo (0 : ℝ) T, -(deriv θ t * g t) ∂volume =
        ∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume + θ 0 * f₀) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ g w 1 := by
  classical
  apply TauCeti.hasWeakLineDerivOn_iff_testFunction.mpr
  refine ⟨inferInstance, hg, hw, fun ψ => ?_⟩
  let θ : ℝ → ℝ := ψ
  have hθcd : ContDiff ℝ ∞ θ := by
    simpa [θ] using ψ.contDiff
  have hθcompact : HasCompactSupport θ := by
    simpa [θ] using ψ.hasCompactSupport
  have hθsupp : tsupport θ ⊆ Ioo (0 : ℝ) T := by
    simpa [θ] using ψ.tsupport_subset
  have h0not : (0 : ℝ) ∉ tsupport θ := by
    intro h0
    exact (not_lt_of_ge le_rfl) (hθsupp h0).1
  have hθ0 : θ 0 = 0 := by
    by_contra hne
    have hmem : (0 : ℝ) ∈ Function.support θ := by
      simpa only [Function.mem_support] using hne
    exact h0not ((subset_tsupport (f := θ)) hmem)
  have hθT : T ∉ tsupport θ := by
    intro hT'
    exact (lt_irrefl T) (hθsupp hT').2
  have hDsupp : tsupport (deriv θ) ⊆ Ioo (0 : ℝ) T :=
    (tsupport_deriv_subset).trans hθsupp
  have hprodD : tsupport (fun t => deriv θ t * g t) ⊆ Ioo (0 : ℝ) T :=
    tsupport_mul_subset_left.trans hDsupp
  have hprodW : tsupport (fun t => θ t * w t) ⊆ Ioo (0 : ℝ) T :=
    tsupport_mul_subset_left.trans hθsupp
  have htest := hidentity θ hθcd hθcompact hθT
  have htest' :
      ∫ t in Ioo (0 : ℝ) T, deriv θ t * g t ∂volume =
        -(∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume) := by
    calc
      _ = -∫ t in Ioo (0 : ℝ) T, -(deriv θ t * g t) ∂volume := by
        simp [MeasureTheory.integral_neg]
      _ = -(∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume + θ 0 * f₀) :=
        congrArg Neg.neg htest
      _ = _ := by simp [hθ0]
  have hD := lionsMollifiedIntegralOfTSupportSubset measurableSet_Ioo hprodD
  have hW := lionsMollifiedIntegralOfTSupportSubset measurableSet_Ioo hprodW
  have hline (t : ℝ) : lineDeriv ℝ (ψ : ℝ → ℝ) t 1 = deriv θ t := by
    dsimp [θ, lineDeriv]
    simpa using (deriv_comp_const_add (ψ : ℝ → ℝ) t 0)
  calc
    ∫ t, lineDeriv ℝ (ψ : ℝ → ℝ) t 1 • g t ∂volume =
        ∫ t, deriv θ t * g t ∂volume := by
          apply MeasureTheory.integral_congr_ae
          filter_upwards [] with t
          rw [hline t]
          simp [smul_eq_mul]
    _ = ∫ t in Ioo (0 : ℝ) T, deriv θ t * g t ∂volume := hD
    _ = -(∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume) := htest'
    _ = -(∫ t, ψ t • w t ∂volume) := by
      rw [← hW]
      simp [θ, smul_eq_mul]

private theorem lionsMollifiedScalarWeakDerivativeOfMemLp
    (T f₀ : ℝ) (g A r : ℝ → ℝ)
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hA : MemLp A 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hr : MemLp r 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hproduct : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      T ∉ tsupport θ →
      ∫ t in Ioo (0 : ℝ) T, (-(deriv θ t * g t) - θ t * A t) ∂volume =
        ∫ t in Ioo (0 : ℝ) T, θ t * r t ∂volume + θ 0 * f₀) :
    TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ g
      (fun t => A t + r t) 1 ∧
      (∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ → T ∉ tsupport θ →
        ∫ t in Ioo (0 : ℝ) T, -(deriv θ t * g t) ∂volume =
          ∫ t in Ioo (0 : ℝ) T, θ t * (A t + r t) ∂volume + θ 0 * f₀) := by
  let μ : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  letI instMollTimeFinite : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := T)⟩
  have hgInt : Integrable g μ := hg.integrable (by norm_num)
  have hAInt : Integrable A μ := hA.integrable (by norm_num)
  have hrInt : Integrable r μ := hr.integrable (by norm_num)
  have hw : MemLp (fun t => A t + r t) 2 μ := hA.add hr
  have hgLoc : LocallyIntegrableOn g (Ioo (0 : ℝ) T) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable (by norm_num))
  have hwLoc : LocallyIntegrableOn (fun t => A t + r t) (Ioo (0 : ℝ) T) volume :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hw.locallyIntegrable (by norm_num))
  have hidentity : ∀ θ : ℝ → ℝ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      T ∉ tsupport θ →
      ∫ t in Ioo (0 : ℝ) T, -(deriv θ t * g t) ∂volume =
        ∫ t in Ioo (0 : ℝ) T, θ t * (A t + r t) ∂volume + θ 0 * f₀ := by
    intro θ hθ hθcompact hθT
    have hθ' := hθ.continuous_deriv (by simp)
    obtain ⟨C', hC'⟩ := hθ'.bounded_above_of_compact_support hθcompact.deriv
    obtain ⟨C, hC⟩ := hθ.continuous.bounded_above_of_compact_support hθcompact
    have hθ'bound : ∀ t, ‖deriv θ t‖ ≤ C' := hC'
    have hθ'bound' : ∀ᵐ t ∂μ, ‖deriv θ t‖ ≤ C' := ae_of_all _ hθ'bound
    have hθbound' : ∀ᵐ t ∂μ, ‖θ t‖ ≤ C := ae_of_all _ hC
    have hθaem : AEStronglyMeasurable θ μ := hθ.continuous.aestronglyMeasurable
    have hθ'aem : AEStronglyMeasurable (deriv θ) μ := hθ'.aestronglyMeasurable
    have hG : IntegrableOn (fun t => -(deriv θ t * g t)) (Ioo 0 T) volume := by
      have h := hgInt.mul_bdd hθ'aem hθ'bound'
      have h' : Integrable (fun t => g t * deriv θ t) μ := by
        apply h.congr
        filter_upwards [] with t
        ring
      have h'' : Integrable (fun t => -(deriv θ t * g t)) μ := by
        simpa [mul_comm] using h'.neg
      simpa [IntegrableOn, μ] using h''
    have hθA : IntegrableOn (fun t => θ t * A t) (Ioo 0 T) volume := by
      have h := hAInt.mul_bdd hθaem hθbound'
      have h' : Integrable (fun t => A t * θ t) μ := by
        apply h.congr
        filter_upwards [] with t
        ring
      have h'' : Integrable (fun t => θ t * A t) μ := by
        simpa [mul_comm] using h'
      simpa [IntegrableOn, μ] using h''
    have hθr : IntegrableOn (fun t => θ t * r t) (Ioo 0 T) volume := by
      have h := hrInt.mul_bdd hθaem hθbound'
      have h' : Integrable (fun t => r t * θ t) μ := by
        apply h.congr
        filter_upwards [] with t
        ring
      have h'' : Integrable (fun t => θ t * r t) μ := by
        simpa [mul_comm] using h'
      simpa [IntegrableOn, μ] using h''
    exact lionsMollifiedScalarWeakIdentityOfIntegrable T θ f₀ g A r
      (hproduct θ hθ hθcompact hθT) hG hθA hθr
  exact ⟨lionsMollifiedScalarTestsToWeakDerivative T f₀ g (fun t => A t + r t)
    hgLoc hwLoc hidentity, hidentity⟩

private theorem lionsMollifiedTimeTraceCutoff (T : ℝ) (hT : 0 < T) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ HasCompactSupport θ ∧
      T ∉ tsupport θ ∧ θ 0 = 1 ∧ θ T = 0 := by
  let θ : ℝ → ℝ := fun t => Real.smoothTransition (t + 1) *
    (1 - Real.smoothTransition (4 * t / T - 1))
  have hleft : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (t + 1)) := by
    exact Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  have hright : ContDiff ℝ ∞ (fun t : ℝ => Real.smoothTransition (4 * t / T - 1)) := by
    exact Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_id).div_const T).sub contDiff_const)
  have hθ : ContDiff ℝ ∞ θ := by
    dsimp [θ]
    exact hleft.mul (contDiff_const.sub hright)
  have hsupp : Function.support θ ⊆ Icc (-1 : ℝ) (T / 2) := by
    intro t ht
    have hne : θ t ≠ 0 := Function.mem_support.mp ht
    refine ⟨?_, ?_⟩
    · by_contra h
      have harg : t + 1 ≤ 0 := by linarith
      apply hne
      simp [θ, Real.smoothTransition.zero_of_nonpos harg]
    · by_contra h
      have ht' : T / 2 < t := lt_of_not_ge h
      have hTle : T ≤ 2 * t := by
        have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mp ht'
        nlinarith
      have harg' : 1 ≤ 4 * t / T - 1 := by
        have hmul : 2 ≤ 4 * t / T := (le_div_iff₀ hT).2 (by nlinarith)
        linarith
      apply hne
      simp [θ, Real.smoothTransition.one_of_one_le harg']
  have htsupp : tsupport θ ⊆ Icc (-1 : ℝ) (T / 2) :=
    closure_minimal hsupp isClosed_Icc
  have hcompact : HasCompactSupport θ := by
    change IsCompact (tsupport θ)
    exact isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) htsupp
  have hTnot : T ∉ tsupport θ := by
    intro ht
    have := htsupp ht
    have hhalf : T / 2 < T := by linarith
    exact (not_le_of_gt hhalf) this.2
  have hθ0 : θ 0 = 1 := by
    simp [θ, Real.smoothTransition.one_of_one_le, Real.smoothTransition.zero_of_nonpos]
  have hθend : θ T = 0 := by
    have harg : 1 ≤ 4 * T / T - 1 := by
      field_simp [ne_of_gt hT]
      norm_num
    simp [θ, Real.smoothTransition.one_of_one_le, harg]
  exact ⟨θ, hθ, hcompact, hTnot, hθ0, hθend⟩

private theorem lionsMollifiedScalarTraceFromWeakIdentity
    (T f₀ : ℝ) (g w v θ : ℝ → ℝ)
    (hT : 0 < T)
    (hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ g w 1)
    (hw : IntegrableOn w (Ioo (0 : ℝ) T) volume)
    (hv : ContinuousOn v (Icc 0 T))
    (hEq : g =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] v)
    (hθ : ContDiff ℝ ∞ θ) (hθ0 : θ 0 = 1) (hθend : θ T = 0)
    (hidentity : ∫ t in Ioo (0 : ℝ) T, -(deriv θ t * g t) ∂volume =
      ∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume + θ 0 * f₀) :
    v 0 = f₀ := by
  have hθ1 : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hIBP := hweak.integral_deriv_smul_eq_sub hw hv hEq hT.le hθ1
  have hderivInterval :
      (∫ t in (0 : ℝ)..T, deriv θ t * v t) =
        ∫ t in Ioo (0 : ℝ) T, deriv θ t * v t ∂volume := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hsourceInterval :
      (∫ t in (0 : ℝ)..T, θ t * w t) =
        ∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  have hbyParts :
      ∫ t in Ioo (0 : ℝ) T, deriv θ t * v t ∂volume =
        -v 0 - ∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume := by
    rw [← hderivInterval, ← hsourceInterval]
    simpa [hθend, hθ0, smul_eq_mul] using hIBP
  have hreplace :
      ∫ t in Ioo (0 : ℝ) T, -(deriv θ t * g t) ∂volume =
        ∫ t in Ioo (0 : ℝ) T, -(deriv θ t * v t) ∂volume := by
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hEq] with t ht
    simp [ht]
  have hfromV :
      ∫ t in Ioo (0 : ℝ) T, -(deriv θ t * v t) ∂volume =
        ∫ t in Ioo (0 : ℝ) T, θ t * w t ∂volume + v 0 := by
    rw [MeasureTheory.integral_neg]
    rw [hbyParts]
    ring
  rw [hreplace, hθ0] at hidentity
  linarith [hidentity, hfromV]

private theorem lionsMollifiedScalarRepresentativeAtPoint {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (_hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.OrdinaryLionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) (x : Phase d) :
    MemLp (fun t => phaseMollify φ δ (fun y => u t y) x) 2
        (volume.restrict (Ioo (0 : ℝ) T)) ∧
      MemLp (fun t =>
        (∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
          phaseMollify φ δ (fun y => r (t, y)) x) 2
        (volume.restrict (Ioo (0 : ℝ) T)) ∧
      ∃ v : ℝ → ℝ,
        (fun t => phaseMollify φ δ (fun y => u t y) x) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) T)] v ∧
        ContinuousOn v (Icc 0 T) ∧
        v 0 = phaseMollify φ δ f x ∧
        (∀ t ∈ Icc 0 T, v t = phaseMollify φ δ f x +
          ∫ s in (0 : ℝ)..t, (∫ y, u s y *
            phaseLebesgueAdjointFor .forward U γ ε
              (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
            phaseMollify φ δ (fun y => r (s, y)) x) ∧
        ∀ᵐ t, t ∈ uIoc (0 : ℝ) T → HasDerivAt v
          ((∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
            phaseMollify φ δ (fun y => r (t, y)) x) t := by
  classical
  obtain ⟨_, hu, _, _⟩ := hgraph
  obtain ⟨uRep, rRep, huMeas, hrMeas, huEq, hrEq⟩ :=
    lionsMollifiedMeasurableRepresentatives U ε T u r hu hr
  have huRepMem : MemLp uRep 2
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) :=
    (memLp_congr_ae huEq).1 hu
  have hrRepMem : MemLp rRep 2
      ((volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)) :=
    (memLp_congr_ae hrEq).1 hr
  obtain ⟨S, _, hSnull, hGood⟩ := lionsMollifiedRepresentativeGoodTimes
    hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ u r uRep rRep hu hr huEq hrEq
  let μ : Measure (ℝ × Phase d) :=
    (volume.restrict (Ioo (0 : ℝ) T)).prod (GKEK.gibbs U ε)
  let uZero : ℝ × Phase d → ℝ := fun _ => 0
  have huZero : MemLp uZero 2 μ := by simp [uZero, μ]
  have huZeroMeas : Measurable uZero := measurable_const
  let vRep : ℝ → ℝ := fun t => phaseMollify φ δ (fun y => uRep (t, y)) x
  let aRep : ℝ → ℝ := fun t => ∫ y, uRep (t, y) *
    phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume
  let rMollRep : ℝ → ℝ := fun t => phaseMollify φ δ (fun y => rRep (t, y)) x
  let dRep : ℝ → ℝ := fun t => aRep t + rMollRep t
  obtain ⟨hvRep, hdRep⟩ := lionsMollifiedRepresentativeConvolutionsMemLp
    hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ uRep rRep huRepMem hrRepMem
      huMeas hrMeas x
  obtain ⟨_, haRep⟩ := lionsMollifiedRepresentativeConvolutionsMemLp
    hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ uRep uZero huRepMem huZero
      huMeas huZeroMeas x
  obtain ⟨_, hrMollRepMem⟩ := lionsMollifiedRepresentativeConvolutionsMemLp
    hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ uZero rRep huZero hrRepMem
      huZeroMeas hrMeas x
  have hvAE : (fun t => phaseMollify φ δ (fun y => u t y) x) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] vRep := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    have hslice := hGood t ht
    simp only [phaseMollify, vRep]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hslice.2.2.1] with y hy
    simp [hy]
  let a : ℝ → ℝ := fun t => ∫ y, u t y *
    phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume
  let rMoll : ℝ → ℝ := fun t => phaseMollify φ δ (fun y => r (t, y)) x
  let d : ℝ → ℝ := fun t => a t + rMoll t
  have haAE : a =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] aRep := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    have hslice := hGood t ht
    dsimp [a, aRep]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hslice.2.2.1] with y hy
    simp [hy]
  have hrAE : rMoll =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] rMollRep := by
    filter_upwards [ae_iff.mpr hSnull] with t ht
    have hslice := hGood t ht
    simp only [rMoll, rMollRep, phaseMollify]
    apply MeasureTheory.integral_congr_ae
    filter_upwards [hslice.2.2.2.1] with y hy
    simp [hy]
  have hdAE : d =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] dRep := by
    filter_upwards [haAE, hrAE] with t ha hr
    simp [d, dRep, ha, hr]
  have hv : MemLp (fun t => phaseMollify φ δ (fun y => u t y) x) 2
      (volume.restrict (Ioo (0 : ℝ) T)) := (memLp_congr_ae hvAE).2 hvRep
  have ha : MemLp a 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (memLp_congr_ae haAE).2 (by simpa [aRep, uZero, phaseMollify] using haRep)
  have hrMoll : MemLp rMoll 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (memLp_congr_ae hrAE).2 (by simpa [rMollRep, uZero] using hrMollRepMem)
  have hdMem : MemLp d 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (memLp_congr_ae hdAE).2 (by simpa [dRep] using hdRep)
  have hProductIdentity := fun θ hθ hθcompact hθT =>
    lionsMollifiedScalarProductIdentity hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ
      u r f hu hr hweak θ hθ hθcompact hθT x
  obtain ⟨hWeakDerivative, hScalarIdentity⟩ := lionsMollifiedScalarWeakDerivativeOfMemLp T
    (phaseMollify φ δ f x) (fun t => phaseMollify φ δ (fun y => u t y) x) a rMoll
      hv ha hrMoll hProductIdentity
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  letI instMollTimeFinite : IsFiniteMeasure μt := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := T)⟩
  have hdIntegrable : IntegrableOn d (Ioo (0 : ℝ) T) volume := by
    have hsum : MemLp d 2 μt := by
      convert ha.add hrMoll using 1
    have hInt := hsum.integrable (by norm_num)
    simpa [IntegrableOn, μt] using hInt
  obtain ⟨θ, hθ, hθcompact, hθT, hθ0, hθend⟩ :=
    lionsMollifiedTimeTraceCutoff T hT
  have hθidentity := hScalarIdentity θ hθ hθcompact hθT
  obtain ⟨v, hvEq, hvCont, hvDeriv⟩ :=
    lionsMollifiedScalarPrimitiveOfWeakDerivative T hT
      (fun t => phaseMollify φ δ (fun y => u t y) x) d hWeakDerivative hdIntegrable
  have hvTrace := lionsMollifiedScalarTraceFromWeakIdentity T (phaseMollify φ δ f x)
    (fun t => phaseMollify φ δ (fun y => u t y) x) d v θ hT hWeakDerivative
    hdIntegrable hvCont hvEq hθ hθ0 hθend hθidentity
  have hPrimitiveFormula : ∀ t ∈ Icc 0 T, v t = phaseMollify φ δ f x +
      ∫ s in (0 : ℝ)..t, d s := by
    intro t ht
    have hFTC := hWeakDerivative.integral_eq_sub hdIntegrable hvCont hvEq
      (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩) ht
    calc
      v t = (v t - v 0) + v 0 := by ring
      _ = (∫ s in (0 : ℝ)..t, d s) + phaseMollify φ δ f x := by rw [← hFTC, hvTrace]
      _ = _ := by ring
  have hPrimitiveFormula' : ∀ t ∈ Icc 0 T, v t = phaseMollify φ δ f x +
      ∫ s in (0 : ℝ)..t, (∫ y, u s y *
        phaseLebesgueAdjointFor .forward U γ ε
          (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
        phaseMollify φ δ (fun y => r (s, y)) x := by
    intro t ht
    simpa [d] using hPrimitiveFormula t ht
  exact ⟨hv, hdMem, v, hvEq, hvCont, hvTrace, hPrimitiveFormula',
    by simpa [d] using hvDeriv⟩

private theorem lionsMollifiedDerivativeRepresentativeData {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ)
    (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.OrdinaryLionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∃ Dδ : ℝ × Phase d → ℝ, Measurable Dδ ∧
      ∃ S : Set ℝ, S ⊆ Ioo (0 : ℝ) T ∧
        (volume.restrict (Ioo (0 : ℝ) T)) Sᶜ = 0 ∧ MeasurableSet S ∧
        (∀ t ∉ S, ∀ x, Dδ (t, x) = 0) ∧
        (∀ t, ContDiff ℝ ∞ (fun x : Phase d => Dδ (t, x))) ∧
        (∀ t ∈ S, ∀ x, Dδ (t, x) =
          (∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
            (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
            phaseMollify φ δ (fun y => r (t, y)) x) ∧
        ∀ x, (fun t => Dδ (t, x)) =ᵐ[volume.restrict (Ioo 0 T)]
            (fun t =>
              (∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
                (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
                phaseMollify φ δ (fun y => r (t, y)) x) ∧
          MemLp (fun t => Dδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
          IntervalIntegrable (fun t => Dδ (t, x)) volume 0 T := by
  classical
  have hgraphCopy := hgraph
  obtain ⟨_, hu, _, _⟩ := hgraph
  obtain ⟨uRep, rRep, huMeas, hrMeas, huEq, hrEq⟩ :=
    lionsMollifiedMeasurableRepresentatives U ε T u r hu hr
  obtain ⟨S, hSsub, hSnull, hGood⟩ := lionsMollifiedRepresentativeGoodTimes
    hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ u r uRep rRep hu hr huEq hrEq
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  let Sbar : Set ℝ := Ioo (0 : ℝ) T \ toMeasurable μt Sᶜ
  have hHullAe : toMeasurable μt Sᶜ =ᵐ[μt] Sᶜ :=
    (NullMeasurableSet.of_null hSnull).toMeasurable_ae_eq
  have hSbarMeas : MeasurableSet Sbar :=
    measurableSet_Ioo.diff (measurableSet_toMeasurable μt Sᶜ)
  have hSbarSub : Sbar ⊆ Ioo (0 : ℝ) T := Set.sdiff_subset
  have hSbarGood : Sbar ⊆ S := by
    intro t ht
    have hNotHull : t ∉ toMeasurable μt Sᶜ := ht.2
    by_contra hNotS
    exact hNotHull (subset_toMeasurable μt Sᶜ hNotS)
  have hSbarAe : Sbar =ᵐ[μt] S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hHullAe] with t htI htHull
    simp only [Sbar, Set.mem_sdiff, Set.mem_Ioo] at *
    simp [htI, htHull]
  have hSbarNull : μt Sbarᶜ = 0 := by
    calc
      μt Sbarᶜ = μt Sᶜ := measure_congr hSbarAe.compl
      _ = 0 := hSnull
  let dRep : ℝ × Phase d → ℝ := fun z =>
    (∫ y, uRep (z.1, y) * phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (z.2 - y0)) y ∂volume) +
      phaseMollify φ δ (fun y => rRep (z.1, y)) z.2
  let dActual : ℝ × Phase d → ℝ := fun z =>
    (∫ y, u z.1 y * phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (z.2 - y0)) y ∂volume) +
      phaseMollify φ δ (fun y => r (z.1, y)) z.2
  obtain ⟨_, hdRepMeas⟩ := lionsMollifiedRepresentativeConvolutionsMeasurable
    U γ ε φ hφ δ uRep rRep huMeas hrMeas
  let Dδ : ℝ × Phase d → ℝ := fun z => if z.1 ∈ Sbar then dRep z else 0
  have hDmeas : Measurable Dδ := by
    exact Measurable.ite (hSbarMeas.preimage measurable_fst) hdRepMeas measurable_const
  refine ⟨Dδ, hDmeas, Sbar, hSbarSub, hSbarNull, hSbarMeas, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    simp [Dδ, ht]
  · intro t
    by_cases ht : t ∈ Sbar
    · simpa [Dδ, ht, dRep] using (hGood t (hSbarGood ht)).2.1
    · simpa [Dδ, ht] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase d => (0 : ℝ)))
  · intro t ht x
    have h := (hGood t (hSbarGood ht)).2.2.2.2 x
    simpa [Dδ, dRep, dActual, ht] using h
  · intro x
    obtain ⟨hv, hD, _, _, _, _, _, _⟩ :=
      lionsMollifiedScalarRepresentativeAtPoint hd U γ ε T hγ hε hT hLip hU0
        hConf u r f hf hr hgraphCopy hweak φ hφ δ x
    have hDae : (fun t => Dδ (t, x)) =ᵐ[volume.restrict (Ioo 0 T)]
        (fun t => dActual (t, x)) := by
      filter_upwards [ae_iff.mpr hSbarNull] with t ht
      have hbranch : Dδ (t, x) = dRep (t, x) := by simp only [Dδ, ht, ite_true]
      rw [hbranch]
      simpa only [dRep, dActual] using (hGood t (hSbarGood ht)).2.2.2.2 x
    have hmem : MemLp (fun t => Dδ (t, x)) 2 (volume.restrict (Ioo 0 T)) :=
      (memLp_congr_ae hDae).2 hD
    let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
    letI instMollTimeFinite : IsFiniteMeasure μt := ⟨by
      rw [Measure.restrict_apply_univ]
      exact measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := T)⟩
    have hInt : IntegrableOn (fun t => Dδ (t, x)) (Ioo 0 T) volume := by
      have hi := hmem.integrable (by norm_num)
      simpa [IntegrableOn, μt] using hi
    exact ⟨hDae, hmem,
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hInt⟩

private theorem lionsMollifiedPrimitiveMeasurable {d : ℕ}
    (D : ℝ × Phase d → ℝ) (hD : Measurable D) :
    Measurable (fun z : ℝ × Phase d =>
      ∫ s, if s ∈ Ioc (0 : ℝ) z.1 then D (s, z.2) else 0) := by
  let F : (ℝ × Phase d) × ℝ → ℝ := fun z =>
    if z.2 ∈ Ioc (0 : ℝ) z.1.1 then D (z.2, z.1.2) else 0
  have hset : MeasurableSet {z : (ℝ × Phase d) × ℝ |
      z.2 ∈ Ioc (0 : ℝ) z.1.1} := by
    have hs : Measurable (fun z : (ℝ × Phase d) × ℝ => z.2) := measurable_snd
    have hst : Measurable (fun z : (ℝ × Phase d) × ℝ => z.2 - z.1.1) := by
      fun_prop
    have hpos : MeasurableSet {z : (ℝ × Phase d) × ℝ | 0 < z.2} :=
      measurableSet_Ioi.preimage hs
    have hle : MeasurableSet {z : (ℝ × Phase d) × ℝ | z.2 - z.1.1 ≤ 0} :=
      measurableSet_Iic.preimage hst
    have heq : {z : (ℝ × Phase d) × ℝ | z.2 ∈ Ioc (0 : ℝ) z.1.1} =
        {z | 0 < z.2 ∧ z.2 - z.1.1 ≤ 0} := by
      ext z
      simp [Set.mem_Ioc]
    rw [heq]
    exact hpos.inter hle
  have hval : Measurable (fun z : (ℝ × Phase d) × ℝ => D (z.2, z.1.2)) := by
    exact hD.comp (by fun_prop)
  have hF : Measurable F := by
    exact Measurable.ite hset hval measurable_const
  have hInt : StronglyMeasurable (fun z : ℝ × Phase d => ∫ s, F (z, s)) :=
    hF.stronglyMeasurable.integral_prod_right'
  exact hInt.measurable

private def lionsMollifiedTimePrimitive {d : ℕ} (D : ℝ × Phase d → ℝ)
    (t : ℝ) (x : Phase d) : ℝ :=
  ∫ s, if s ∈ Ioc (0 : ℝ) t then D (s, x) else 0

private theorem lionsMollifiedTimePrimitiveMeasurable {d : ℕ}
    (D : ℝ × Phase d → ℝ) (hD : Measurable D)
    (c : Phase d → ℝ) (hc : Measurable c) :
    Measurable (fun z : ℝ × Phase d =>
      c z.2 + lionsMollifiedTimePrimitive D z.1 z.2) := by
  have hp := lionsMollifiedPrimitiveMeasurable D hD
  exact hc.comp measurable_snd |>.add hp

private theorem lionsMollifiedTimePrimitiveIntervalFormula {d : ℕ}
    (D : ℝ × Phase d → ℝ) (x : Phase d) {t : ℝ} :
    lionsMollifiedTimePrimitive D t x = ∫ s in Icc (0 : ℝ) t, D (s, x) := by
  have hIndicator : (fun s : ℝ =>
      if s ∈ Ioc (0 : ℝ) t then D (s, x) else 0) =
      (Ioc (0 : ℝ) t).indicator (fun s => D (s, x)) := by
    funext s
    simp [Set.indicator]
  rw [lionsMollifiedTimePrimitive, hIndicator,
    MeasureTheory.integral_indicator measurableSet_Ioc,
    ← integral_Icc_eq_integral_Ioc]

private theorem lionsMollifiedTimePrimitiveContinuousOn {d : ℕ}
    (D : ℝ × Phase d → ℝ) (x : Phase d) {T : ℝ} (hT : 0 < T)
    (hD : IntervalIntegrable (fun s => D (s, x)) volume 0 T) :
    ContinuousOn (fun t => lionsMollifiedTimePrimitive D t x) (Icc 0 T) := by
  have hcont : ContinuousOn (fun t => ∫ s in (0 : ℝ)..t, D (s, x)) (Icc 0 T) := by
    rw [← uIcc_of_le hT.le]
    exact continuousOn_primitive_interval' hD left_mem_uIcc
  apply hcont.congr
  intro t ht
  change lionsMollifiedTimePrimitive D t x = _
  rw [lionsMollifiedTimePrimitiveIntervalFormula D x]
  calc
    (∫ s in Icc (0 : ℝ) t, D (s, x)) = ∫ s in Ioc (0 : ℝ) t, D (s, x) :=
      integral_Icc_eq_integral_Ioc
    _ = ∫ s in (0 : ℝ)..t, D (s, x) := (intervalIntegral.integral_of_le ht.1).symm

private theorem lionsMollifiedClosedIntegralCongr {T t : ℝ} {f g : ℝ → ℝ}
    (ht : t ∈ Icc (0 : ℝ) T)
    (hfg : f =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g) :
    (∫ s in Icc (0 : ℝ) t, f s) = ∫ s in Icc (0 : ℝ) t, g s := by
  have hfgClosed : f =ᵐ[volume.restrict (Icc (0 : ℝ) T)] g := by
    rw [← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
    exact hfg
  have hfgSmall : f =ᵐ[volume.restrict (Icc (0 : ℝ) t)] g :=
    hfgClosed.filter_mono (ae_mono
      (Measure.restrict_mono_set volume (Icc_subset_Icc_right ht.2)))
  exact MeasureTheory.integral_congr_ae hfgSmall

private theorem lionsMollifiedPrimitiveScalarBounds {d : ℕ}
    (T : ℝ) (hT : 0 < T) (D : ℝ × Phase d → ℝ) (hD : Measurable D)
    (c : Phase d → ℝ) (hc : Continuous c)
    (hDint : ∀ x, IntervalIntegrable (fun s => D (s, x)) volume 0 T) :
    ∃ uδ : ℝ × Phase d → ℝ, Measurable uδ ∧
      (∀ t x, uδ (t, x) = c x + ∫ s in Icc (0 : ℝ) t, D (s, x)) ∧
      ∀ x, MemLp (fun t => uδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
        ContinuousOn (fun t => uδ (t, x)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          uδ (t, x) = c x + ∫ s in Icc (0 : ℝ) t, D (s, x) := by
  classical
  let uδ : ℝ × Phase d → ℝ := fun z => c z.2 + lionsMollifiedTimePrimitive D z.1 z.2
  have huδ : Measurable uδ := by
    exact lionsMollifiedTimePrimitiveMeasurable D hD c hc.measurable
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  letI instMollTimeFinite : IsFiniteMeasure μt := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := T)⟩
  refine ⟨uδ, huδ, ?_, ?_⟩
  · intro t x
    change c x + lionsMollifiedTimePrimitive D t x = _
    rw [lionsMollifiedTimePrimitiveIntervalFormula D x]
  · intro x
    have hcontPrim := lionsMollifiedTimePrimitiveContinuousOn D x hT (hDint x)
    have hcont : ContinuousOn (fun t => uδ (t, x)) (Icc 0 T) := by
      change ContinuousOn (fun t => c x + lionsMollifiedTimePrimitive D t x) (Icc 0 T)
      exact continuousOn_const.add hcontPrim
    have hboundR : Bornology.IsBounded ((fun t => uδ (t, x)) '' Icc (0 : ℝ) T) :=
      (isCompact_Icc.image_of_continuousOn hcont).isBounded
    obtain ⟨R, hR⟩ := hboundR.subset_closedBall (0 : ℝ)
    have hbound : ∀ᵐ t ∂μt, ‖uδ (t, x)‖ ≤ R := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htcc : t ∈ Icc (0 : ℝ) T := ⟨ht.1.le, ht.2.le⟩
      have himage : uδ (t, x) ∈ (fun t => uδ (t, x)) '' Icc (0 : ℝ) T :=
        Set.mem_image_of_mem _ htcc
      have hball := hR himage
      simpa [Metric.mem_closedBall, Real.dist_eq] using hball
    have hsliceMeas : Measurable (fun t => uδ (t, x)) :=
      huδ.comp (measurable_prodMk_right (y := x))
    have hmem : MemLp (fun t => uδ (t, x)) 2 μt :=
      MemLp.of_bound hsliceMeas.aestronglyMeasurable R hbound
    refine ⟨?_, hcont, ?_⟩
    · simpa [μt] using hmem
    · intro t ht
      change c x + lionsMollifiedTimePrimitive D t x = _
      rw [lionsMollifiedTimePrimitiveIntervalFormula D x]

private theorem lionsMollifiedDerivativeTimeMajorants {d : ℕ}
    (T : ℝ) (D : ℝ × Phase d → ℝ)
    (S : Set ℝ) (hSsub : S ⊆ Ioo (0 : ℝ) T)
    (hSnull : (volume.restrict (Ioo (0 : ℝ) T)) Sᶜ = 0)
    (hDzero : ∀ t ∉ S, ∀ x, D (t, x) = 0)
    (A : ℝ → Phase d → ℝ)
    (hDformula : ∀ t ∈ S, ∀ x, D (t, x) = A t x)
    (R : ℝ) (uMoll uSlice rSlice : ℝ → Phase d → ℝ)
    (Sg : Set ℝ) (Ck : ℕ → ℕ → ℝ)
    (hSgNull : (volume.restrict (Ioo (0 : ℝ) T)) Sgᶜ = 0)
    (hBounds : ∀ (n k : ℕ) t, t ∈ Sg → ∀ x ∈ Metric.closedBall 0 (n : ℝ),
      ‖iteratedFDeriv ℝ k (uMoll t) x‖ +
        ‖iteratedFDeriv ℝ k (A t) x‖ ≤
          Ck n k * (eLpNorm (uSlice t) 2
            (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ))))).toReal +
          Ck n k * (eLpNorm (rSlice t) 2
            (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ))))).toReal)
    (hLocal : ∀ (n : ℕ) t, t ∈ Sg →
      MemLp (uSlice t) 2
        (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ)))) ∧
      MemLp (rSlice t) 2
        (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ)))))
    (hTime : ∀ (n : ℕ), MemLp (fun t =>
      eLpNorm (uSlice t) 2
          (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ)))) +
        eLpNorm (rSlice t) 2
          (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ)))))
      2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => D (t, y)) x‖ ≤ M t := by
  intro n k
  let b : ℝ → ℝ≥0∞ := fun t =>
    eLpNorm (uSlice t) 2
        (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ)))) +
      eLpNorm (rSlice t) 2
        (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ))))
  let M : ℝ → ℝ := (Ioo (0 : ℝ) T).indicator (fun t => Ck n k * (b t).toReal)
  have hb : MemLp b 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    simpa [b] using hTime n
  refine ⟨M, lionsIntegrable_timeMajorant T (Ck n k) b hb, ?_⟩
  have hgoodμ : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), t ∈ S ∧ t ∈ Sg := by
    filter_upwards [ae_iff.mpr hSnull, ae_iff.mpr hSgNull] with t htD htG
    exact ⟨htD, htG⟩
  have hgoodVol : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) T → t ∈ S ∧ t ∈ Sg :=
    (ae_restrict_iff' measurableSet_Ioo).mp hgoodμ
  filter_upwards [hgoodVol] with t ht x hx
  by_cases htI : t ∈ Ioo (0 : ℝ) T
  · obtain ⟨htS, htG⟩ := ht htI
    have hL := hLocal n t htG
    have haFin := hL.1.eLpNorm_ne_top
    have hbFin := hL.2.eLpNorm_ne_top
    have hjetFn : (fun y : Phase d => D (t, y)) = A t := by
      funext y
      exact hDformula t htS y
    have hjetEq := congrArg (fun g : Phase d → ℝ => iteratedFDeriv ℝ k g x) hjetFn
    have hjetBound : ‖iteratedFDeriv ℝ k (fun y : Phase d => D (t, y)) x‖ ≤
        Ck n k * (eLpNorm (uSlice t) 2
          (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ))))).toReal +
        Ck n k * (eLpNorm (rSlice t) 2
          (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ))))).toReal := by
      calc
        _ = ‖iteratedFDeriv ℝ k (A t) x‖ := congrArg norm hjetEq
        _ ≤ ‖iteratedFDeriv ℝ k (uMoll t) x‖ +
            ‖iteratedFDeriv ℝ k (A t) x‖ :=
              le_add_of_nonneg_left (norm_nonneg _)
        _ ≤ _ := hBounds n k t htG x hx
    have hreal : ‖iteratedFDeriv ℝ k (fun y : Phase d => D (t, y)) x‖ ≤
        Ck n k * (b t).toReal := by
      calc
        _ ≤ Ck n k * ((eLpNorm (uSlice t) 2
            (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ))))).toReal +
          (eLpNorm (rSlice t) 2
            (volume.restrict (Metric.cthickening R (Metric.closedBall 0 (n : ℝ))))).toReal) := by
              simpa only [← mul_add] using hjetBound
        _ = Ck n k * (b t).toReal := by
              rw [ENNReal.toReal_add haFin hbFin]
    simpa [M, htI] using hreal
  · have htS : t ∉ S := fun ht => htI (hSsub ht)
    have hzero : (fun y : Phase d => D (t, y)) = fun _ => 0 := by
      funext y
      exact hDzero t htS y
    simp [M, htI, hzero]

/-- Partial input for the time representative step in the proof of the mollified equation through
the initial time: the weighted absorbed-source identity implies its ordinary Lebesgue version under
the graph-space and integrability assumptions needed by `weightedTestsEquivalence`. -/
theorem lionsMollifiedOrdinaryWeakForm {d : ℕ}
    (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u) :
    GKEK.OrdinaryLionsWeakFormR U γ ε T f r u := by
  classical
  obtain ⟨_, hu, _, _⟩ := hgraph
  have huLocal := lionsMollifiedLocallyIntegrableStrip U ε T hLip
    (Function.uncurry u) hu
  have hrLocal := lionsMollifiedLocallyIntegrableStrip U ε T hLip r hr
  letI instMollGibbsLocallyFinite : IsLocallyFiniteMeasure (GKEK.gibbs U ε) :=
    lionsMollifiedGibbsLocallyFinite U ε hLip
  have hfLocal : LocallyIntegrable f (GKEK.gibbs U ε) :=
    hf.locallyIntegrable (by norm_num)
  have hfLocalOn : LocallyIntegrableOn f Set.univ (GKEK.gibbs U ε) :=
    hfLocal.locallyIntegrableOn Set.univ
  exact ((weightedTestsEquivalence U γ ε hγ hε).2.2.2
    T hT hLip f r u hfLocalOn hrLocal huLocal).mp hweak

/-- The time representative step in the proof of the mollified equation through the initial time;
this is the common pointwise time representative for the spatially mollified Lions solution. -/
theorem lionsMollifiedTimeRepresentative {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (γ ε T : ℝ) (hγ : 0 < γ) (hε : 0 < ε) (hT : 0 < T)
    (hLip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hConf : QuadraticallyConfined U) (u : ℝ → Phase d → ℝ)
    (r : ℝ × Phase d → ℝ) (f : Phase d → ℝ)
    (hf : MemLp f 2 (GKEK.gibbs U ε))
    (hr : MemLp r 2 ((volume.restrict (Ioo 0 T)).prod (GKEK.gibbs U ε)))
    (hgraph : GKEK.KineticCauchyGraphSpace U ε T u)
    (hweak : GKEK.LionsWeakFormR U γ ε T f r u)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (δ : {δ : ℝ // 0 < δ}) :
    ∃ uδ Dδ : ℝ × Phase d → ℝ,
      Measurable uδ ∧ Measurable Dδ ∧
      (∀ᵐ z ∂(volume.restrict (Ioo 0 T ×ˢ Set.univ)),
        uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2) ∧
      (∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x))) ∧
      (∃ S : Set ℝ, S ⊆ Ioo 0 T ∧ (volume.restrict (Ioo 0 T)) Sᶜ = 0 ∧
        (∀ t ∉ S, ∀ x, Dδ (t, x) = 0) ∧
        (∀ t ∈ S, ∀ x,
          Dδ (t, x) =
            ∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
              (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume +
              spacetimePhaseMollify φ δ r t x ∧
          HasDerivAt (fun s => uδ (s, x)) (Dδ (t, x)) t ∧
          uδ (t, x) = phaseMollify φ δ (u t) x)) ∧
      (∀ x, MemLp (fun t => uδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
        MemLp (fun t => Dδ (t, x)) 2 (volume.restrict (Ioo 0 T)) ∧
        IntervalIntegrable (fun t => Dδ (t, x)) volume 0 T ∧
        ContinuousOn (fun t => uδ (t, x)) (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T,
          uδ (t, x) = phaseMollify φ δ f x +
            ∫ s in Icc 0 t, Dδ (s, x) ∂volume) := by
  classical
  have hweakOrd := lionsMollifiedOrdinaryWeakForm U γ ε T hγ hε hT hLip
    u r f hf hr hgraph hweak
  have hgraphCopy := hgraph
  obtain ⟨_, huGraph, _, _⟩ := hgraph
  obtain ⟨D, hDmeas, S, hSsub, hSnull, hSmeas, hDzero, hDsmooth,
      hDformula, hDdata⟩ :=
    lionsMollifiedDerivativeRepresentativeData hd U γ ε T hγ hε hT hLip hU0
      hConf u r f hf hr hgraphCopy hweakOrd φ hφ δ
  let uMoll : ℝ → Phase d → ℝ := fun t x =>
    phaseMollify φ δ (fun y => u t y) x
  let A : ℝ → Phase d → ℝ := fun t x =>
    (∫ y, u t y * phaseLebesgueAdjointFor .forward U γ ε
      (fun y0 => phaseMollifier φ δ (x - y0)) y ∂volume) +
      phaseMollify φ δ (fun y => r (t, y)) x
  obtain ⟨Sg, Ck, _, _, hSgNull, hSgSmooth, hSgBounds, hSgLocal, hSgTime⟩ :=
    lionsMollifiedGlobalSliceBounds hd U γ ε T hγ hε hT hLip hU0 hConf φ hφ δ
      (Function.uncurry u) r huGraph hr
  have hDformulaA : ∀ t ∈ S, ∀ x, D (t, x) = A t x := by
    intro t ht x
    simpa [A] using hDformula t ht x
  have hBoundsA : ∀ (n k : ℕ) t, t ∈ Sg → ∀ x ∈ Metric.closedBall 0 (n : ℝ),
      ‖iteratedFDeriv ℝ k (uMoll t) x‖ + ‖iteratedFDeriv ℝ k (A t) x‖ ≤
        Ck n k * (eLpNorm (fun y => u t y) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal +
        Ck n k * (eLpNorm (fun y => r (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ))))).toReal := by
    intro n k t ht x hx
    simpa [uMoll, A] using hSgBounds n k t ht x hx
  have hLocalA : ∀ (n : ℕ) t, t ∈ Sg →
      MemLp (fun y => u t y) 2
        (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))) ∧
      MemLp (fun y => r (t, y)) 2
        (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))) := by
    intro n t ht
    exact hSgLocal n t ht
  have hTimeA : ∀ (n : ℕ), MemLp (fun t =>
      eLpNorm (fun y => u t y) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))) +
        eLpNorm (fun y => r (t, y)) 2
          (volume.restrict (Metric.cthickening δ.1 (Metric.closedBall 0 (n : ℝ)))) )
      2 (volume.restrict (Ioo (0 : ℝ) T)) := hSgTime
  have hDmajor : ∀ n k : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖iteratedFDeriv ℝ k (fun y : Phase d => D (t, y)) x‖ ≤ M t := by
    apply lionsMollifiedDerivativeTimeMajorants T D S hSsub hSnull hDzero A
      hDformulaA δ.1 uMoll (fun t y => u t y) (fun t y => r (t, y)) Sg Ck hSgNull
    · simpa [uMoll, A] using hBoundsA
    · exact hLocalA
    · exact hTimeA
  let c : Phase d → ℝ := phaseMollify φ δ f
  have hc : ContDiff ℝ ∞ c := by
    apply lionsMollifiedInitialContDiff φ hφ δ f
    exact lionsMollifiedInitialLocallyIntegrable hd U ε hε hLip hU0 hConf f hf
  obtain ⟨uδ, huδMeas, huδPrimitive, huδData⟩ :=
    lionsMollifiedPrimitiveScalarBounds T hT D hDmeas c hc.continuous
      (fun x => (hDdata x).2.2)
  have huδFormula (t : ℝ) (x : Phase d) :
      uδ (t, x) = c x + ∫ s in Icc (0 : ℝ) t, D (s, x) := by
    exact huδPrimitive t x
  have huδSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => uδ (t, x)) := by
    intro t
    have hPrimitiveSmooth := lionsContDiff_phaseTimePrimitive D hDmeas hDsmooth
      hDmajor t
    have hEq : (fun x : Phase d => uδ (t, x)) = fun x =>
        c x + ∫ s in Icc (0 : ℝ) t, D (s, x) := by
      funext x
      exact huδFormula t x
    rw [hEq]
    exact hc.add hPrimitiveSmooth
  have hFixedEq : ∀ x, (fun t => uMoll t x) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] (fun t => uδ (t, x)) := by
    intro x
    obtain ⟨_, _, v, hvEq, _, _, hvPrimitive, _⟩ :=
      lionsMollifiedScalarRepresentativeAtPoint hd U γ ε T hγ hε hT hLip hU0
        hConf u r f hf hr hgraphCopy hweakOrd φ hφ δ x
    have hDae : (fun t => D (t, x)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)] (fun t => A t x) := by
      simpa [A] using (hDdata x).1
    have hvPrimitiveIcc : ∀ t ∈ Icc (0 : ℝ) T,
        v t = c x + ∫ s in Icc (0 : ℝ) t, A s x := by
      intro t ht
      have h := hvPrimitive t ht
      rw [intervalIntegral.integral_of_le ht.1,
        ← integral_Icc_eq_integral_Ioc] at h
      simpa [c] using h
    have huv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : uδ (t, x) = v t := by
      rw [huδFormula]
      rw [lionsMollifiedClosedIntegralCongr ht hDae]
      exact (hvPrimitiveIcc t ht).symm
    have hvuδ : v =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] (fun t => uδ (t, x)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact (huv t ⟨ht.1.le, ht.2.le⟩).symm
    exact hvEq.trans hvuδ
  let uRaw : ℝ × Phase d → ℝ := fun z => phaseMollify φ δ (fun y => u z.1 y) z.2
  have hRawContinuous : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Continuous (fun x : Phase d => uRaw (t, x)) := by
    filter_upwards [ae_iff.mpr hSgNull] with t ht
    simpa [uRaw] using (hSgSmooth t ht).1.continuous
  have hSlicesContinuous : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      Continuous (fun x : Phase d => uδ (t, x)) ∧
        Continuous (fun x : Phase d => uRaw (t, x)) := by
    filter_upwards [hRawContinuous] with t ht
    exact ⟨(huδSmooth t).continuous, ht⟩
  have hCommonRaw : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∀ x, uδ (t, x) = uRaw (t, x) := by
    have hFixedEq' : ∀ x, (fun t => uδ (t, x)) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)] (fun t => uRaw (t, x)) := by
      intro x
      simpa [uRaw, uMoll] using (hFixedEq x).symm
    exact lionsAe_eq_allPhasePoints (volume.restrict (Ioo (0 : ℝ) T)) uδ uRaw
      hSlicesContinuous hFixedEq'
  have hStripRaw : ∀ᵐ z ∂(volume.restrict (Ioo (0 : ℝ) T ×ˢ Set.univ)),
      uδ z = spacetimePhaseMollify φ δ (Function.uncurry u) z.1 z.2 := by
    have hProdRaw : ∀ᵐ z ∂((volume.restrict (Ioo (0 : ℝ) T)).prod volume),
        uδ (z.1, z.2) = uRaw (z.1, z.2) := by
      filter_upwards [
        (Measure.quasiMeasurePreserving_fst
          (μ := volume.restrict (Ioo (0 : ℝ) T)) (ν := volume)).ae hCommonRaw]
        with z hz
      exact hz z.2
    have hMeasure : (volume.restrict (Ioo (0 : ℝ) T)).prod volume =
        volume.restrict (Ioo (0 : ℝ) T ×ˢ (Set.univ : Set (Phase d))) := by
      rw [Measure.volume_eq_prod ℝ (Phase d)]
      exact Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume)
        (Ioo (0 : ℝ) T)
    rw [← hMeasure]
    filter_upwards [hProdRaw] with z hz
    simpa [uRaw, spacetimePhaseMollify] using hz
  have hDmajorZero : ∀ n : ℕ, ∃ M : ℝ → ℝ, Integrable M volume ∧
      ∀ᵐ t ∂volume, ∀ x ∈ Metric.closedBall (0 : Phase d) (n : ℝ),
        ‖D (t, x)‖ ≤ M t := by
    intro n
    obtain ⟨M, hM, hBound⟩ := hDmajor n 0
    refine ⟨M, hM, ?_⟩
    filter_upwards [hBound] with t ht x hx
    simpa only [norm_iteratedFDeriv_zero] using ht x hx
  have hDerivVolume := lionsAe_hasDerivAt_phaseTimePrimitive D hDmeas
    (fun t => (hDsmooth t).continuous) hDmajorZero
  have hDerivTime : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)),
      ∀ x, HasDerivAt (fun s => ∫ τ in Icc (0 : ℝ) s, D (τ, x) ∂volume)
        (D (t, x)) t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae hDerivVolume] with t htI ht
    exact fun x => ht htI.1 x
  let Good : Set ℝ := {t | t ∈ S ∧
    (∀ x, uδ (t, x) = uRaw (t, x)) ∧
    (∀ x, HasDerivAt (fun s => ∫ τ in Icc (0 : ℝ) s, D (τ, x) ∂volume)
      (D (t, x)) t)}
  have hGoodAE : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), t ∈ Good := by
    filter_upwards [ae_iff.mpr hSnull, hCommonRaw, hDerivTime] with t htS htEq htD
    exact ⟨htS, htEq, htD⟩
  have hGoodNull : (volume.restrict (Ioo (0 : ℝ) T)) Goodᶜ = 0 :=
    ae_iff.mp hGoodAE
  let Sfinal : Set ℝ := Ioo (0 : ℝ) T \ toMeasurable
    (volume.restrict (Ioo (0 : ℝ) T)) Goodᶜ
  have hHullAE : toMeasurable (volume.restrict (Ioo (0 : ℝ) T)) Goodᶜ =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] Goodᶜ :=
    (NullMeasurableSet.of_null hGoodNull).toMeasurable_ae_eq
  have hSfinalMeas : MeasurableSet Sfinal :=
    measurableSet_Ioo.diff (measurableSet_toMeasurable _ _)
  have hSfinalSub : Sfinal ⊆ Ioo (0 : ℝ) T := Set.sdiff_subset
  have hSfinalGood : Sfinal ⊆ Good := by
    intro t ht
    have hnotHull : t ∉ toMeasurable (volume.restrict (Ioo (0 : ℝ) T)) Goodᶜ := ht.2
    by_contra hnotGood
    exact hnotHull (subset_toMeasurable (volume.restrict (Ioo (0 : ℝ) T))
      Goodᶜ ((Set.mem_compl_iff Good t).2 hnotGood))
  have hSfinalAE : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) T)), t ∈ Sfinal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hHullAE, hGoodAE]
      with t htI htHull htGood
    simp only [Sfinal, Set.mem_sdiff, Set.mem_Ioo] at *
    simp [htI, htHull, htGood]
  have hSfinalNull : (volume.restrict (Ioo (0 : ℝ) T)) Sfinalᶜ = 0 :=
    ae_iff.mp hSfinalAE
  let Dδ : ℝ × Phase d → ℝ := fun z => if z.1 ∈ Sfinal then D z else 0
  have hDδMeas : Measurable Dδ := by
    exact Measurable.ite (hSfinalMeas.preimage measurable_fst) hDmeas measurable_const
  have hDδZero : ∀ t ∉ Sfinal, ∀ x, Dδ (t, x) = 0 := by
    intro t ht x
    simp [Dδ, ht]
  have hDδSmooth : ∀ t, ContDiff ℝ ∞ (fun x : Phase d => Dδ (t, x)) := by
    intro t
    by_cases ht : t ∈ Sfinal
    · simpa [Dδ, ht] using hDsmooth t
    · simpa [Dδ, ht] using
        (contDiff_const : ContDiff ℝ ∞ (fun _ : Phase d => (0 : ℝ)))
  have hDδAE (x : Phase d) :
      (fun t => Dδ (t, x)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
        (fun t => D (t, x)) := by
    filter_upwards [hSfinalAE] with t ht
    simp [Dδ, ht]
  let μt : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  letI instCauchyLionsTimeRepresentativeFinite : IsFiniteMeasure μt := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioo_lt_top (μ := volume) (a := (0 : ℝ)) (b := T)⟩
  have hDδMem (x : Phase d) : MemLp (fun t => Dδ (t, x)) 2 μt := by
    exact (memLp_congr_ae (hDδAE x)).2 (hDdata x).2.1
  have hDδInt (x : Phase d) : IntervalIntegrable (fun t => Dδ (t, x)) volume 0 T := by
    have hIntOn : IntegrableOn (fun t => Dδ (t, x)) (Ioo 0 T) volume := by
      have hi := (hDδMem x).integrable (by norm_num)
      simpa [IntegrableOn, μt] using hi
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).2 hIntOn
  refine ⟨uδ, Dδ, huδMeas, hDδMeas, hStripRaw, huδSmooth, ?_, ?_⟩
  · refine ⟨Sfinal, hSfinalSub, hSfinalNull, hDδZero, ?_⟩
    intro t ht x
    have hgood := hSfinalGood ht
    rcases hgood with ⟨htS, hEq, hDeriv⟩
    refine ⟨?_, ?_, ?_⟩
    · have h := hDformula t htS x
      simpa [Dδ, ht, spacetimePhaseMollify] using h
    · have hsum : HasDerivAt (fun s => c x +
          ∫ τ in Icc (0 : ℝ) s, D (τ, x) ∂volume) (D (t, x)) t := by
        exact (hDeriv x).const_add (c x)
      have huNear : (fun s => uδ (s, x)) =ᶠ[𝓝 t]
          (fun s => c x + ∫ τ in Icc (0 : ℝ) s, D (τ, x) ∂volume) :=
        Filter.Eventually.of_forall (fun s => huδFormula s x)
      have huDeriv := hsum.congr_of_eventuallyEq huNear
      simpa [Dδ, ht] using huDeriv
    · simpa [uRaw] using hEq x
  · intro x
    refine ⟨(huδData x).1, hDδMem x, hDδInt x, (huδData x).2.1, ?_⟩
    intro t ht
    have hIntegralEq := lionsMollifiedClosedIntegralCongr ht (hDδAE x).symm
    calc
      uδ (t, x) = c x + ∫ s in Icc (0 : ℝ) t, D (s, x) := huδFormula t x
      _ = c x + ∫ s in Icc (0 : ℝ) t, Dδ (s, x) := by rw [hIntegralEq]
      _ = phaseMollify φ δ f x + ∫ s in Icc (0 : ℝ) t, Dδ (s, x) := by rfl

end GKEK.Internal.Cauchy

end
