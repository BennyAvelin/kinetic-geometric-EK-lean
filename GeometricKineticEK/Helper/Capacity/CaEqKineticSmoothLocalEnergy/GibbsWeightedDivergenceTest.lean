/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Foundations.WeakSolutions
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Gibbs-weighted testing for a weak momentum divergence
-/

@[expose] public noncomputable section

open MeasureTheory Set Topology Filter
open Function
open scoped ENNReal ContDiff Convolution

set_option linter.style.haveILetI false

namespace GKEK.Internal.Capacity

private def phaseMomentumIncl (d : ℕ) : GKEK.Pos d →L[ℝ] GKEK.Phase d :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (GKEK.Pos d) (GKEK.Pos d))

private def phaseMomentumGradient {d : ℕ} (g : GKEK.Phase d → ℝ)
    (x : GKEK.Phase d) : GKEK.Pos d :=
  (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
    ((fderiv ℝ g x).comp (phaseMomentumIncl d))

private theorem gradP_eq_phaseMomentumGradient {d : ℕ} {g : GKEK.Phase d → ℝ}
    (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) :
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => g z.2) (0, x) =
      phaseMomentumGradient g x := by
  let J := phaseMomentumIncl d
  have hmk : (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) =
      fun p => GKEK.Phase.mk x.q 0 + J p := by
    funext p
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).injective
    simp [J, phaseMomentumIncl, GKEK.Phase.mk]
  have hJ : HasFDerivAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) J x.p := by
    rw [hmk]
    exact J.hasFDerivAt.const_add (GKEK.Phase.mk x.q 0)
  have hmkx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hcomp : HasFDerivAt (fun p : GKEK.Pos d => g (GKEK.Phase.mk x.q p))
      ((fderiv ℝ g x).comp J) x.p := by
    have hcomp0 := (hg.differentiable one_ne_zero x).hasFDerivAt.comp x.p
      (by simpa [hmkx] using hJ)
    simpa [Function.comp_def] using hcomp0
  apply (InnerProductSpace.toDual ℝ (GKEK.Pos d)).injective
  change (InnerProductSpace.toDual ℝ (GKEK.Pos d))
      (gradient (fun p => g (GKEK.Phase.mk x.q p)) x.p) =
    (InnerProductSpace.toDual ℝ (GKEK.Pos d))
      ((InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm ((fderiv ℝ g x).comp J))
  rw [toDual_gradient, (InnerProductSpace.toDual ℝ (GKEK.Pos d)).apply_symm_apply]
  exact hcomp.fderiv

private theorem gradP_configScalar_mul {d : ℕ} (a : GKEK.Pos d → ℝ)
    {g : GKEK.Phase d → ℝ} (hg : ContDiff ℝ 1 g) (x : GKEK.Phase d) :
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => a z.2.q * g z.2) (0, x) =
      a x.q • GKEK.gradP (fun z : ℝ × GKEK.Phase d => g z.2) (0, x) := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hmk' : ContDiff ℝ 1 (fun p : GKEK.Pos d => e.symm (x.q, p)) := by fun_prop
  have hmk : ContDiff ℝ 1 (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    simpa [GKEK.Phase.mk, e] using hmk'
  have hslice : ContDiff ℝ 1 (fun p : GKEK.Pos d => g (GKEK.Phase.mk x.q p)) := hg.comp hmk
  have hdiff := hslice.differentiable one_ne_zero x.p
  simp only [GKEK.gradP]
  change gradient (fun p : GKEK.Pos d => a x.q * g (GKEK.Phase.mk x.q p)) x.p =
    a x.q • gradient (fun p : GKEK.Pos d => g (GKEK.Phase.mk x.q p)) x.p
  rw [gradient, gradient, fderiv_const_mul hdiff (a x.q)]
  simp

private theorem gradP_zero_of_not_mem_tsupport {d : ℕ} {ψ : GKEK.Phase d → ℝ}
    {x : GKEK.Phase d} (hx : x ∉ tsupport ψ) :
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => ψ z.2) (0, x) = 0 := by
  have hψ0 : ψ =ᶠ[𝓝 x] 0 := (notMem_tsupport_iff_eventuallyEq).mp hx
  have hmkx : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
  have hc' : ContinuousAt (fun p : GKEK.Pos d => e.symm (x.q, p)) x.p := by fun_prop
  have hc : ContinuousAt (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) x.p := by
    simpa [GKEK.Phase.mk, e] using hc'
  have hmap : Tendsto (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p)
      (𝓝 x.p) (𝓝 x) := by
    simpa [hmkx] using hc.tendsto
  have hslice : (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) =ᶠ[𝓝 x.p]
      (fun _ => (0 : ℝ)) := hmap.eventually hψ0
  have hderiv : fderiv ℝ (fun p : GKEK.Pos d => ψ (GKEK.Phase.mk x.q p)) x.p = 0 := by
    rw [hslice.fderiv_eq]
    simp
  simp [GKEK.gradP, gradient, hderiv]

private theorem continuous_gradP_of_contDiff {d : ℕ} {g : GKEK.Phase d → ℝ}
    (hg : ContDiff ℝ 1 g) :
    Continuous (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z : ℝ × GKEK.Phase d => g z.2) (0, x)) := by
  have hfd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hcont : Continuous (fun x : GKEK.Phase d => phaseMomentumGradient g x) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ (GKEK.Pos d)).symm
      ((fderiv ℝ g x).comp (phaseMomentumIncl d)))
    fun_prop
  have heq : (fun x : GKEK.Phase d =>
      GKEK.gradP (fun z : ℝ × GKEK.Phase d => g z.2) (0, x)) =
      fun x => phaseMomentumGradient g x :=
    funext (gradP_eq_phaseMomentumGradient hg)
  rw [heq]
  exact hcont

private def configGibbsDensity {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ) :
    GKEK.Pos d → ℝ := fun q => Real.exp (-U q / ε)

private noncomputable def mollifiedConfigGibbsDensity {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (n : ℕ) (q : GKEK.Pos d) : ℝ :=
  ((ContDiffBump.shrinking (c := (0 : GKEK.Pos d)) one_pos n).normed volume ⋆[
    ContinuousLinearMap.lsmul ℝ ℝ, volume] configGibbsDensity U ε) q

private theorem gibbsDensity_factor {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (x : GKEK.Phase d) :
    configGibbsDensity U ε x.q * Real.exp (-(‖x.p‖ ^ 2 / (2 * ε))) =
      GKEK.gibbsDensity U ε x := by
  dsimp [configGibbsDensity, GKEK.gibbsDensity, GKEK.ham]
  rw [← Real.exp_add]
  congr 1
  ring

private theorem integral_eq_setIntegral_of_zero_off {d : ℕ} {K : Set (GKEK.Phase d)}
    {f : GKEK.Phase d → ℝ} (hf : ∀ x ∉ K, f x = 0) :
    ∫ x, f x ∂volume = ∫ x in K, f x ∂volume := by
  rw [← MeasureTheory.setIntegral_univ]
  exact MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (subset_univ K) (fun x hx => hf x hx.2)

/-- Extends the weak momentum-divergence identity to the Gibbs-weighted smooth multiplier for the
gibbs weighted divergence test step in the proof of equation (ca:eq:kinetic-smooth-local-energy). -/
theorem weakMomentumDivergenceGibbsWeightedTest {d : ℕ} (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (ε : ℝ) (hε : 0 < ε)
    (h : GKEK.Phase d → ℝ) (hh : LocallyIntegrableOn h Set.univ volume)
    (F : GKEK.Phase d → GKEK.Pos d)
    (hF : ∀ K, IsCompact K → MemLp F (2 : ℝ≥0∞) (volume.restrict K))
    (hweak : ∀ ψ, GKEK.IsPhaseTest ψ →
      ∫ x, ψ x * h x ∂volume =
        -∫ x, inner ℝ (F x) (GKEK.gradP (fun z => ψ z.2) (0, x)) ∂volume)
    (w : GKEK.Phase d → ℝ) (hw : ContDiff ℝ ∞ w)
    (χ : GKEK.Phase d → ℝ) (hχ : GKEK.IsPhaseTest χ) :
    ∫ x, χ x * w x * GKEK.gibbsDensity U ε x * h x ∂volume =
      -∫ x, inner ℝ (F x)
        (GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume := by
  let _hε := hε
  let a := configGibbsDensity U ε
  let rho (n : ℕ) : ContDiffBump (0 : GKEK.Pos d) :=
    ContDiffBump.shrinking one_pos n
  let an (n : ℕ) := mollifiedConfigGibbsDensity U ε n
  let b (x : GKEK.Phase d) := Real.exp (-(‖x.p‖ ^ 2 / (2 * ε)))
  let B (x : GKEK.Phase d) := χ x * (w x * b x)
  let φ (n : ℕ) (x : GKEK.Phase d) := an n x.q * B x
  let target (x : GKEK.Phase d) := χ x * w x * GKEK.gibbsDensity U ε x
  let gradB (x : GKEK.Phase d) :=
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => B z.2) (0, x)
  let gradφ (n : ℕ) (x : GKEK.Phase d) :=
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => φ n z.2) (0, x)
  let gradTarget (x : GKEK.Phase d) :=
    GKEK.gradP (fun z : ℝ × GKEK.Phase d => target z.2) (0, x)
  have hUc : Continuous U := hUlip.continuous
  have haC : Continuous a := by
    change Continuous (fun q => Real.exp (-U q / ε))
    fun_prop
  have haLoc : LocallyIntegrable a volume := haC.locallyIntegrable
  have haMeas : AEStronglyMeasurable a volume := haC.aestronglyMeasurable
  have hanSmooth (n : ℕ) : ContDiff ℝ ∞ (an n) := by
    exact (rho n).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (rho n).contDiff_normed haLoc
  have hrho : Tendsto (fun n => (rho n).rOut) atTop (𝓝 0) := by
    simpa [rho] using
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : GKEK.Pos d)) one_pos)
  have hanTendsto (q : GKEK.Pos d) :
      Tendsto (fun n => an n q) atTop (𝓝 (a q)) := by
    simpa [an, mollifiedConfigGibbsDensity, a, configGibbsDensity, rho] using
      (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
        hrho haC q)
  have hbSmooth : ContDiff ℝ ∞ b := by
    have hp : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.p) := by
      change ContDiff ℝ ∞ (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d))
      exact (WithLp.sndL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
    have hnorm : ContDiff ℝ ∞ (fun x : GKEK.Phase d => ‖x.p‖ ^ 2) := hp.norm_sq ℝ
    change ContDiff ℝ ∞
      (Real.exp ∘ fun x : GKEK.Phase d => -(‖x.p‖ ^ 2 / (2 * ε)))
    exact Real.contDiff_exp.comp ((hnorm.div_const (2 * ε)).neg)
  have hBSmooth : ContDiff ℝ ∞ B := by
    dsimp [B]
    exact hχ.1.mul (hw.mul hbSmooth)
  have hBOne : ContDiff ℝ 1 B := hBSmooth.of_le (by simp)
  have hBSupp : HasCompactSupport B := by
    change HasCompactSupport (fun x => χ x * (w x * b x))
    exact hχ.2.mul_right
  have hgradBCont : Continuous gradB := by
    dsimp [gradB]
    exact continuous_gradP_of_contDiff hBOne
  have hqSmooth : ContDiff ℝ ∞ (fun x : GKEK.Phase d => x.q) := by
    change ContDiff ℝ ∞ (fun x : GKEK.Phase d =>
      (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)) x)
    exact (WithLp.fstL 2 ℝ (GKEK.Pos d) (GKEK.Pos d)).contDiff
  have hqCont : Continuous (fun x : GKEK.Phase d => x.q) := hqSmooth.continuous
  have hFactor (x : GKEK.Phase d) : a x.q * B x = target x := by
    have hden : a x.q * Real.exp (-(‖x.p‖ ^ 2 / (2 * ε))) =
        GKEK.gibbsDensity U ε x := by
      simpa [a] using gibbsDensity_factor U ε x
    calc
      a x.q * B x = configGibbsDensity U ε x.q *
          (χ x * (w x * Real.exp (-(‖x.p‖ ^ 2 / (2 * ε))))) := by
            simp [a, B, b]
      _ = χ x * w x * (a x.q * Real.exp (-(‖x.p‖ ^ 2 / (2 * ε)))) := by ring
      _ = target x := by
        dsimp [target]
        rw [hden]
  have hGradTarget (x : GKEK.Phase d) : gradTarget x = a x.q • gradB x := by
    dsimp [gradTarget, gradB]
    have hfun : (fun z : ℝ × GKEK.Phase d => target z.2) =
        fun z => a z.2.q * B z.2 := by
      funext z
      exact (hFactor z.2).symm
    rw [hfun]
    exact gradP_configScalar_mul a hBOne x
  obtain ⟨K, hK, hKzero⟩ :=
    (exists_compact_iff_hasCompactSupport (f := χ)).2 hχ.2
  have hsupportχ : support χ ⊆ K := by
    intro x hx
    by_contra hxK
    exact (mem_support.mp hx) (hKzero x hxK)
  have htsupportχ : tsupport χ ⊆ K := closure_minimal hsupportχ hK.isClosed
  have htsupportB : tsupport B ⊆ tsupport χ := by
    dsimp [B]
    exact tsupport_mul_subset_left
  have htsupportφ (n : ℕ) : tsupport (φ n) ⊆ tsupport χ := by
    calc
      tsupport (φ n) ⊆ tsupport B := by
        exact tsupport_mul_subset_right
      _ ⊆ tsupport χ := htsupportB
  have hφSmooth (n : ℕ) : ContDiff ℝ ∞ (φ n) := by
    dsimp [φ]
    exact (hanSmooth n).comp hqSmooth |>.mul hBSmooth
  have hφSupp (n : ℕ) : HasCompactSupport (φ n) := by
    change HasCompactSupport (fun x => an n x.q * B x)
    exact hBSupp.mul_left
  have hφTest (n : ℕ) : GKEK.IsPhaseTest (φ n) := ⟨hφSmooth n, hφSupp n⟩
  have hφKzero (n : ℕ) : ∀ x ∉ K, φ n x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact hx (htsupportχ (htsupportφ n hmem))
  have htargetKzero : ∀ x ∉ K, target x = 0 := by
    intro x hx
    have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun hmem => hx (htsupportχ hmem))
    simp [target, hχzero]
  have hgradφKzero (n : ℕ) : ∀ x ∉ K, gradφ n x = 0 := by
    intro x hx
    apply gradP_zero_of_not_mem_tsupport
    intro hmem
    exact hx (htsupportχ (htsupportφ n hmem))
  have hgradBzero (x : GKEK.Phase d) (hx : x ∉ K) : gradB x = 0 := by
    apply gradP_zero_of_not_mem_tsupport
    intro hmem
    exact hx (htsupportχ (htsupportB hmem))
  have hgradTargetKzero : ∀ x ∉ K, gradTarget x = 0 := by
    intro x hx
    rw [hGradTarget x, hgradBzero x hx, smul_zero]
  let Kq := GKEK.Phase.q '' K
  have hKq : IsCompact Kq := hK.image hqCont
  let KqExt := Metric.cthickening 1 Kq
  have hKqExt : IsCompact KqExt := hKq.cthickening
  obtain ⟨A₀, hA₀⟩ := hKqExt.exists_bound_of_continuousOn haC.continuousOn
  let Amax := max 1 A₀
  have hAmaxpos : 0 < Amax := lt_of_lt_of_le one_pos (le_max_left _ _)
  have haBound (q : GKEK.Pos d) (hq : q ∈ KqExt) : ‖a q‖ ≤ Amax :=
    (hA₀ q hq).trans (le_max_right _ _)
  have hanBound (n : ℕ) (q : GKEK.Pos d) (hq : q ∈ Kq) : ‖an n q‖ ≤ 3 * Amax := by
    have hradius : (rho n).rOut ≤ 1 := by
      simp only [rho, ContDiffBump.rOut_shrinking]
      exact (div_le_one (by positivity)).2
        (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n)))
    have hconvDist (y : GKEK.Pos d) (hy : y ∈ Metric.ball q (rho n).rOut) :
        dist (a y) (a q) ≤ 2 * Amax := by
      have hyThick : y ∈ Metric.thickening 1 Kq := by
        apply Metric.mem_thickening_iff.mpr
        refine ⟨q, hq, ?_⟩
        exact (Metric.mem_ball.mp hy).trans_le hradius
      have hyExt : y ∈ KqExt := Metric.thickening_subset_cthickening 1 Kq hyThick
      have hqExt : q ∈ KqExt := Metric.self_subset_cthickening Kq hq
      rw [Real.dist_eq]
      calc
        ‖a y - a q‖ ≤ ‖a y‖ + ‖a q‖ := norm_sub_le _ _
        _ ≤ Amax + Amax := add_le_add (haBound y hyExt) (haBound q hqExt)
        _ = 2 * Amax := by ring
    have hconv := (rho n).dist_normed_convolution_le (μ := volume) haMeas hconvDist
    have hqExt : q ∈ KqExt := Metric.self_subset_cthickening Kq hq
    calc
      ‖an n q‖ = dist (an n q) 0 := by simp
      _ ≤ dist (an n q) (a q) + dist (a q) 0 := dist_triangle _ _ _
      _ ≤ 2 * Amax + Amax := by
        apply add_le_add hconv
        simpa [Real.dist_eq] using haBound q hqExt
      _ = 3 * Amax := by ring
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hBSmooth.continuous.continuousOn
  let Bmax := max 1 B₀
  have hBmaxpos : 0 < Bmax := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hBbound (x : GKEK.Phase d) (hx : x ∈ K) : ‖B x‖ ≤ Bmax :=
    (hB₀ x hx).trans (le_max_right _ _)
  obtain ⟨G₀, hG₀⟩ := hK.exists_bound_of_continuousOn hgradBCont.continuousOn
  let Gmax := max 1 G₀
  have hGmaxpos : 0 < Gmax := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hGbound (x : GKEK.Phase d) (hx : x ∈ K) : ‖gradB x‖ ≤ Gmax :=
    (hG₀ x hx).trans (le_max_right _ _)
  let Mψ := (3 * Amax) * Bmax
  let MG := (3 * Amax) * Gmax
  have hMψpos : 0 ≤ Mψ := by positivity
  have hMGpos : 0 ≤ MG := by positivity
  have hψbound (n : ℕ) (x : GKEK.Phase d) (hx : x ∈ K) : ‖φ n x‖ ≤ Mψ := by
    dsimp [φ]
    calc
      ‖an n x.q * B x‖ = ‖an n x.q‖ * ‖B x‖ := norm_mul _ _
      _ ≤ (3 * Amax) * Bmax :=
        mul_le_mul (hanBound n x.q ⟨x, hx, rfl⟩) (hBbound x hx) (norm_nonneg _) (by positivity)
  have hgradφbound (n : ℕ) (x : GKEK.Phase d) (hx : x ∈ K) :
      ‖gradφ n x‖ ≤ MG := by
    rw [show gradφ n x = an n x.q • gradB x from by
      dsimp [gradφ, gradB, φ]
      exact gradP_configScalar_mul (an n) hBOne x]
    rw [norm_smul]
    exact mul_le_mul (hanBound n x.q ⟨x, hx, rfl⟩) (hGbound x hx)
      (norm_nonneg _) (by positivity)
  have hgradTargetFactor (x : GKEK.Phase d) :
      gradTarget x = a x.q • gradB x := hGradTarget x
  have hgradφFactor (n : ℕ) (x : GKEK.Phase d) :
      gradφ n x = an n x.q • gradB x := by
    dsimp [gradφ, gradB, φ]
    exact gradP_configScalar_mul (an n) hBOne x
  have hhK : Integrable h (volume.restrict K) :=
    hh.integrableOn_compact_subset (subset_univ K) hK
  have hFmemK : MemLp F (2 : ℝ≥0∞) (volume.restrict K) := hF K hK
  haveI instGibbsWeightedDivergenceFiniteCompact : IsFiniteMeasure (volume.restrict K) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top
  have hFintK : Integrable F (volume.restrict K) :=
    hFmemK.integrable (by norm_num : 1 ≤ (2 : ℝ≥0∞))
  have hLdom : Integrable (fun x => Mψ * ‖h x‖) (volume.restrict K) :=
    hhK.norm.const_mul Mψ
  have hLmeas (n : ℕ) : AEStronglyMeasurable (fun x => φ n x * h x)
      (volume.restrict K) :=
    (hφSmooth n).continuous.aestronglyMeasurable.mul hhK.1
  have hLbound (n : ℕ) : ∀ᵐ x ∂(volume.restrict K), ‖φ n x * h x‖ ≤ Mψ * ‖h x‖ := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · calc
        ‖φ n x * h x‖ = ‖φ n x‖ * ‖h x‖ := norm_mul _ _
        _ ≤ Mψ * ‖h x‖ := mul_le_mul_of_nonneg_right (hψbound n x hx) (norm_nonneg _)
    · have hzero := hφKzero n x hx
      rw [hzero]
      simpa only [zero_mul, norm_zero] using mul_nonneg hMψpos (norm_nonneg (h x))
  have hLlim (x : GKEK.Phase d) :
      Tendsto (fun n => φ n x * h x) atTop (𝓝 (target x * h x)) := by
    have hcoeff : Tendsto (fun n => an n x.q * B x) atTop (𝓝 (a x.q * B x)) :=
      ((continuous_id.mul continuous_const).tendsto (a x.q)).comp (hanTendsto x.q)
    have hmul : Tendsto (fun n => (an n x.q * B x) * h x) atTop
        (𝓝 ((a x.q * B x) * h x)) :=
      ((continuous_id.mul continuous_const).tendsto (a x.q * B x)).comp hcoeff
    simpa [φ, hFactor x] using hmul
  have hLset : Tendsto (fun n => ∫ x, φ n x * h x ∂(volume.restrict K)) atTop
      (𝓝 (∫ x, target x * h x ∂(volume.restrict K))) := by
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => Mψ * ‖h x‖) hLmeas hLdom hLbound
      (Filter.Eventually.of_forall hLlim)
  have hgradφCont (n : ℕ) : Continuous (gradφ n) := by
    dsimp [gradφ, φ]
    exact continuous_gradP_of_contDiff ((hφSmooth n).of_le (by simp))
  have hRdom : Integrable (fun x => MG * ‖F x‖) (volume.restrict K) :=
    hFintK.norm.const_mul MG
  have hRmeas (n : ℕ) : AEStronglyMeasurable (fun x => inner ℝ (F x) (gradφ n x))
      (volume.restrict K) := hFmemK.aestronglyMeasurable.inner
        (hgradφCont n).aestronglyMeasurable
  have hRbound (n : ℕ) : ∀ᵐ x ∂(volume.restrict K),
      ‖inner ℝ (F x) (gradφ n x)‖ ≤ MG * ‖F x‖ := by
    filter_upwards [] with x
    by_cases hx : x ∈ K
    · calc
        ‖inner ℝ (F x) (gradφ n x)‖ ≤ ‖F x‖ * ‖gradφ n x‖ := norm_inner_le_norm _ _
        _ ≤ ‖F x‖ * MG := mul_le_mul_of_nonneg_left (hgradφbound n x hx) (norm_nonneg _)
        _ = MG * ‖F x‖ := by ring
    · have hzero := hgradφKzero n x hx
      rw [hzero]
      simpa only [inner_zero_right, norm_zero] using mul_nonneg hMGpos (norm_nonneg (F x))
  have hRlim (x : GKEK.Phase d) :
      Tendsto (fun n => inner ℝ (F x) (gradφ n x)) atTop
        (𝓝 (inner ℝ (F x) (gradTarget x))) := by
    have hsmul : Tendsto (fun n => an n x.q • gradB x) atTop
        (𝓝 (a x.q • gradB x)) := by
      have hc : Continuous (fun t : ℝ => t • gradB x) := by fun_prop
      exact (hc.tendsto (a x.q)).comp (hanTendsto x.q)
    have hinner : Continuous (fun v : GKEK.Pos d => inner ℝ (F x) v) := by fun_prop
    have hgradseq : (fun n => gradφ n x) = fun n => an n x.q • gradB x := by
      funext n
      exact hgradφFactor n x
    have hgradlimit : Tendsto (fun n => gradφ n x) atTop (𝓝 (gradTarget x)) := by
      rw [hgradseq, hgradTargetFactor]
      exact hsmul
    exact (hinner.tendsto (gradTarget x)).comp hgradlimit
  have hRset : Tendsto
      (fun n => ∫ x, inner ℝ (F x) (gradφ n x) ∂(volume.restrict K)) atTop
      (𝓝 (∫ x, inner ℝ (F x) (gradTarget x) ∂(volume.restrict K))) := by
    exact MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun x => MG * ‖F x‖) hRmeas hRdom hRbound
      (Filter.Eventually.of_forall hRlim)
  have hLzero (n : ℕ) : ∀ x ∉ K, φ n x * h x = 0 := by
    intro x hx
    simp [hφKzero n x hx]
  have hLtargetZero : ∀ x ∉ K, target x * h x = 0 := by
    intro x hx
    simp [htargetKzero x hx]
  have hRzero (n : ℕ) : ∀ x ∉ K, inner ℝ (F x) (gradφ n x) = 0 := by
    intro x hx
    simp [hgradφKzero n x hx]
  have hRtargetZero : ∀ x ∉ K, inner ℝ (F x) (gradTarget x) = 0 := by
    intro x hx
    simp [hgradTargetKzero x hx]
  have hLwhole : Tendsto (fun n => ∫ x, φ n x * h x ∂volume) atTop
      (𝓝 (∫ x, target x * h x ∂volume)) := by
    have hseq := hLset.congr' (Filter.Eventually.of_forall fun n =>
      (integral_eq_setIntegral_of_zero_off (hLzero n)).symm)
    rw [integral_eq_setIntegral_of_zero_off hLtargetZero]
    exact hseq
  have hRwhole : Tendsto
      (fun n => ∫ x, inner ℝ (F x) (gradφ n x) ∂volume) atTop
      (𝓝 (∫ x, inner ℝ (F x) (gradTarget x) ∂volume)) := by
    have hseq := hRset.congr' (Filter.Eventually.of_forall fun n =>
      (integral_eq_setIntegral_of_zero_off (hRzero n)).symm)
    rw [integral_eq_setIntegral_of_zero_off hRtargetZero]
    exact hseq
  have hneg := hRwhole.neg
  have hseqEq : (fun n => ∫ x, φ n x * h x ∂volume) =ᶠ[atTop]
      fun n => -(∫ x, inner ℝ (F x) (gradφ n x) ∂volume) := by
    filter_upwards [] with n
    exact hweak (φ n) (hφTest n)
  have hneg' := hneg.congr' hseqEq.symm
  exact tendsto_nhds_unique hLwhole hneg'

end GKEK.Internal.Capacity

end
