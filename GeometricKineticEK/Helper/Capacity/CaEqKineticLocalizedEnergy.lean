/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaEqKineticSmoothLocalEnergy
public import GeometricKineticEK.Helper.Capacity.CaEqKineticLocalizedEnergy.AdjointLimit
public import GeometricKineticEK.Helper.Capacity.CaEqKineticLocalizedEnergy.SplitSource
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyStrongGradientLimit
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyMeasurePairing
public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyMollifiedMeasureEquation
public import GeometricKineticEK.Helper.Cauchy.CaEqKineticForceEnergyError
public import GeometricKineticEK.Helper.Cauchy.CaEqLocalPairing.ExistsPhaseMollifier
public import GeometricKineticEK.Helper.Cauchy.CaLemCommutatorSpatialAlgebra.MollifierSupport
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import Mathlib.Topology.MetricSpace.Thickening

import TauCeti.Analysis.Calculus.Gradient

/-!
# Localized kinetic energy with a signed measure source
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution Laplacian

namespace GKEK.Internal.Capacity

private theorem kineticLocalizedEnergy_integralGibbsToVolume
    {d : ℕ} (U : GKEK.Pos d → ℝ) (ε : ℝ)
    (hUlip : LocallyLipschitz U) (f : GKEK.Phase d → ℝ) :
    ∫ x, f x ∂GKEK.gibbs U ε =
      ∫ x, GKEK.gibbsDensity U ε x * f x ∂volume := by
  have hUcont : Continuous U := hUlip.continuous
  have hUq : Continuous (fun x : GKEK.Phase d => U x.q) := by
    exact hUcont.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
  have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
    exact continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
  have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
    ((continuous_pow 2).comp hp).div_const 2
  have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
    hUq.add hkin
  have hexp : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
  have hρcont : Continuous (GKEK.gibbsDensity U ε) := by
    change Continuous (fun x : GKEK.Phase d => Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact hexp.comp hham
  have hρmeas : Measurable (fun x : GKEK.Phase d =>
      ENNReal.ofReal (GKEK.gibbsDensity U ε x)) := hρcont.measurable.ennreal_ofReal
  have hρtop : ∀ᵐ x ∂volume,
      ENNReal.ofReal (GKEK.gibbsDensity U ε x) < (⊤ : ℝ≥0∞) := by
    filter_upwards with x
    exact ENNReal.ofReal_lt_top
  change ∫ x, f x ∂(volume.withDensity fun x =>
    ENNReal.ofReal (GKEK.gibbsDensity U ε x)) = _
  rw [integral_withDensity_eq_integral_toReal_smul hρmeas hρtop f]
  apply integral_congr_ae
  filter_upwards with x
  change (ENNReal.ofReal (Real.exp (-GKEK.ham U x / ε))).toReal * f x =
    Real.exp (-GKEK.ham U x / ε) * f x
  rw [ENNReal.toReal_ofReal (le_of_lt (Real.exp_pos _))]

private theorem kineticLocalizedEnergyGradientMul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  refine ext_inner_right ℝ fun v => ?_
  rw [inner_gradient_left, fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul, inner_add_left, inner_smul_left,
    inner_gradient_left, starRingEnd_apply, star_trivial]
  ring_nf

private theorem kineticLocalizedEnergyCutoffProductGradient {d : ℕ}
    (U : GKEK.Pos d → ℝ) (ε : ℝ) (_hε : 0 < ε)
    (χ w : GKEK.Phase d → ℝ) (hχ : ContDiff ℝ ∞ χ) (hw : ContDiff ℝ ∞ w)
    (x : GKEK.Phase d) :
    GKEK.gradP (fun z => χ z.2 * w z.2 * GKEK.gibbsDensity U ε z.2) (0, x) =
      (χ x * GKEK.gibbsDensity U ε x) •
          GKEK.gradP (fun z => w z.2) (0, x) +
        (w x * GKEK.gibbsDensity U ε x) •
          GKEK.gradP (fun z => χ z.2) (0, x) -
        (ε⁻¹ * χ x * w x * GKEK.gibbsDensity U ε x) • x.p := by
  let f : GKEK.Pos d → ℝ := fun p => χ (GKEK.Phase.mk x.q p)
  let g : GKEK.Pos d → ℝ := fun p => w (GKEK.Phase.mk x.q p)
  let ρ : GKEK.Pos d → ℝ := fun p => GKEK.gibbsDensity U ε (GKEK.Phase.mk x.q p)
  let a : ℝ := -ε⁻¹
  let c : ℝ := -U x.q / ε
  have hmk : GKEK.Phase.mk x.q x.p = x := by
    change WithLp.toLp 2 (WithLp.ofLp x) = x
    exact WithLp.toLp_ofLp 2 x
  have hf : ContDiff ℝ 1 f := by
    dsimp [f]
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    have he : ContDiff ℝ 1 (fun p : GKEK.Pos d => e.symm (x.q, p)) := by fun_prop
    simpa [Function.comp_def, GKEK.Phase.mk, e] using hχ.of_le (by norm_num) |>.comp he
  have hg : ContDiff ℝ 1 g := by
    dsimp [g]
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (GKEK.Pos d) (GKEK.Pos d)
    have he : ContDiff ℝ 1 (fun p : GKEK.Pos d => e.symm (x.q, p)) := by fun_prop
    simpa [Function.comp_def, GKEK.Phase.mk, e] using hw.of_le (by norm_num) |>.comp he
  let qfun : GKEK.Pos d → ℝ := fun p => a / 2 * ‖p‖ ^ 2 + c
  have hρeq : ρ = fun p => Real.exp (qfun p) := by
    funext p
    simp only [ρ, qfun, a, c, GKEK.gibbsDensity, GKEK.ham,
      GKEK.Phase.q, GKEK.Phase.p, GKEK.Phase.mk]
    field_simp [ne_of_gt _hε]
    ring_nf
  have hquad : HasGradientAt qfun (a • x.p) x.p := by
    simpa [qfun] using TauCeti.hasGradientAt_mul_norm_sq_add a c x.p
  have hρchain : HasGradientAt (Real.exp ∘ qfun)
      (Real.exp (qfun x.p) • (a • x.p)) x.p :=
    (Real.hasDerivAt_exp (qfun x.p)).comp_hasGradientAt hquad
  have hρdiff : DifferentiableAt ℝ ρ x.p := by
    rw [hρeq]
    exact hρchain.differentiableAt
  have hρgrad : gradient ρ x.p = (Real.exp (qfun x.p)) • (a • x.p) := by
    rw [hρeq]
    exact hρchain.gradient
  have hρvalue : ρ x.p = GKEK.gibbsDensity U ε x := by simp [ρ, hmk]
  have hexp : Real.exp (qfun x.p) = GKEK.gibbsDensity U ε x :=
    (congrFun hρeq x.p).symm.trans hρvalue
  have hρgrad' : gradient ρ x.p = (-ε⁻¹ * GKEK.gibbsDensity U ε x) • x.p := by
    rw [hρgrad, hexp]
    dsimp [a]
    module
  have hfg : DifferentiableAt ℝ (fun p => f p * g p) x.p :=
    (hf.differentiable (by norm_num) x.p).mul (hg.differentiable (by norm_num) x.p)
  have hfggrad := kineticLocalizedEnergyGradientMul
    (hf.differentiable (by norm_num) x.p) (hg.differentiable (by norm_num) x.p)
  have hprodgrad := kineticLocalizedEnergyGradientMul hfg hρdiff
  have hχgrad : gradient f x.p = GKEK.gradP (fun z => χ z.2) (0, x) := rfl
  have hwgrad : gradient g x.p = GKEK.gradP (fun z => w z.2) (0, x) := rfl
  change gradient (fun p => f p * g p * ρ p) x.p = _
  have hfval : f x.p = χ x := by simp [f, hmk]
  have hgval : g x.p = w x := by simp [g, hmk]
  rw [hprodgrad, hfggrad, hρgrad', hχgrad, hwgrad, hfval, hgval, hρvalue]
  module

private theorem kineticLocalizedEnergy_uniformMollification
    {d : ℕ} (f : GKEK.Phase d → ℝ) (hf : Continuous f)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (k : ℝ → GKEK.Phase d → ℝ)
    (hkNonneg : ∀ δ, 0 < δ → ∀ x, 0 ≤ k δ x)
    (hkIntegral : ∀ δ, 0 < δ → ∫ x, k δ x ∂volume = 1)
    (hkSupport : ∀ δ, 0 < δ → tsupport (k δ) ⊆ Metric.closedBall 0 δ) :
    TendstoUniformlyOn
      (fun δ x => ∫ y, f (x-y) * k δ y ∂volume) f
      (nhdsWithin 0 (Ioi 0)) K := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro η hη
  obtain ⟨r, hr, hrK⟩ := hK.exists_cthickening_subset_open isOpen_univ (subset_univ K)
  let K' : Set (GKEK.Phase d) := Metric.cthickening r K
  have hK' : IsCompact K' := hK.cthickening
  have hu : UniformContinuousOn f K' :=
    hK'.uniformContinuousOn_of_continuous (hf.continuousOn.mono hrK)
  obtain ⟨s, hs, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu (η / 2) (by positivity)
  let δ₀ : ℝ := min (r / 4) (s / 4)
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min (by positivity) (by positivity)
  have hsmall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ < δ₀ := by
    have hIio : ∀ᶠ δ : ℝ in nhds 0, δ ∈ Iio δ₀ := Iio_mem_nhds hδ₀
    have h' : ∀ᶠ δ : ℝ in nhds 0, δ < δ₀ := by
      simpa only [mem_Iio] using hIio
    exact h'.filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with δ hδsmall hδpos x hx
  let R : ℝ := 2 * δ
  have hδpos' : 0 < δ := hδpos
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hRr : R < r := by
    dsimp [R, δ₀] at hδsmall ⊢
    have := lt_of_lt_of_le hδsmall (min_le_left _ _)
    linarith
  have hRs : R < s := by
    dsimp [R, δ₀] at hδsmall ⊢
    have := lt_of_lt_of_le hδsmall (min_le_right _ _)
    linarith
  have hkernelSupport : Function.support (k δ) ⊆ Metric.ball (0 : GKEK.Phase d) R := by
    intro y hy
    have hts : y ∈ tsupport (k δ) := subset_closure hy
    have hyδ := hkSupport δ hδpos' hts
    have hyNorm : ‖y‖ ≤ δ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hyδ
    have hyNorm' : ‖y‖ < R := lt_of_le_of_lt hyNorm (by dsimp [R]; linarith)
    simpa [Metric.mem_ball, dist_zero_right] using hyNorm'
  have hnear : ∀ y ∈ Metric.ball x R, dist (f y) (f x) ≤ η / 2 := by
    intro y hy
    have hxy : dist y x < R := Metric.mem_ball.mp hy
    have hyK' : y ∈ K' := by
      change y ∈ Metric.cthickening r K
      apply Metric.thickening_subset_cthickening_of_le (le_of_lt hRr)
      rw [Metric.mem_thickening_iff]
      exact ⟨x, hx, hxy⟩
    have hxK' : x ∈ K' := by
      change x ∈ Metric.cthickening r K
      exact closure_subset_cthickening r K (subset_closure hx)
    exact (hmod y hyK' x hxK' (hxy.trans hRs)).le
  have hconv := MeasureTheory.dist_convolution_le
    (f := k δ) (g := f) (x₀ := x) (R := R) (ε := η / 2)
    (by positivity) hkernelSupport (hkNonneg δ hδpos') (hkIntegral δ hδpos')
    hf.aestronglyMeasurable hnear
  have hconvEq :
      (∫ y, f (x-y) * k δ y ∂volume) = ((k δ) ⋆ f) x := by
    rw [convolution_def]
    apply integral_congr_ae
    filter_upwards with y
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    ring
  rw [hconvEq, dist_comm]
  exact lt_of_le_of_lt hconv (by linarith)

private theorem kineticLocalizedEnergy_integralSq_eq_LpNormSq
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure α}
    {f : α → E} (hf : MemLp f (2 : ℝ≥0∞) μ) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  calc
    ∫ x, ‖f x‖ ^ 2 ∂μ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [MemLp.coeFn_toLp hf] with x hx
      simp [hx]
    _ = inner ℝ (hf.toLp f) (hf.toLp f) :=
      (L2.inner_def (𝕜 := ℝ) (f := hf.toLp f) (g := hf.toLp f)).symm
    _ = ‖hf.toLp f‖ ^ 2 := by
      rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℝ)]
      simp

private theorem kineticLocalizedEnergy_weightedSquareTendsto {d : ℕ}
    (gδ : ℝ → GKEK.Phase d → GKEK.Pos d) (g : GKEK.Phase d → GKEK.Pos d)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (a : GKEK.Phase d → ℝ) (ha : Continuous a)
    (hanonneg : ∀ x, 0 ≤ a x)
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, a x ≤ B)
    (hGδ : ∀ δ, MemLp (gδ δ) (2 : ℝ≥0∞) (volume.restrict K))
    (hG : MemLp g (2 : ℝ≥0∞) (volume.restrict K))
    (hconv : Tendsto (fun δ => ∫ x in K, ‖gδ δ x - g x‖ ^ 2 ∂volume)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)) :
    Tendsto (fun δ => ∫ x in K, a x * ‖gδ δ x‖ ^ 2 ∂volume)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (∫ x in K, a x * ‖g x‖ ^ 2 ∂volume)) := by
  classical
  let instCapacityKineticLocalizedEnergyEuclideanTopology :
      TopologicalSpace (GKEK.Pos d) :=
    (inferInstance : PseudoMetricSpace (GKEK.Pos d)).toUniformSpace.toTopologicalSpace
  let μ : Measure (GKEK.Phase d) := volume.restrict K
  obtain ⟨B, hB, hBa⟩ := hbound
  let m : GKEK.Phase d → ℝ := fun x => Real.sqrt (a x)
  have hmcont : Continuous m := Real.continuous_sqrt.comp ha
  have hmnonneg (x : GKEK.Phase d) : 0 ≤ m x := Real.sqrt_nonneg _
  have hmBound (x : GKEK.Phase d) (hx : x ∈ K) : |m x| ≤ Real.sqrt B := by
    rw [abs_of_nonneg (hmnonneg x)]
    exact Real.sqrt_le_sqrt (hBa x hx)
  have hmBoundAE : ∀ᵐ x ∂μ, ‖m x‖ ≤ Real.sqrt B := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    simpa [Real.norm_eq_abs] using hmBound x hx
  have instCapacityKineticLocalizedEnergyFinite :
      IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top⟩
  have hmMem : MemLp m ⊤ μ :=
    MemLp.of_bound (hmcont.aestronglyMeasurable.restrict) (Real.sqrt B) hmBoundAE
  let vδ (δ : ℝ) : GKEK.Phase d → GKEK.Pos d := fun x => m x • gδ δ x
  let v : GKEK.Phase d → GKEK.Pos d := fun x => m x • g x
  have hvδ (δ : ℝ) : MemLp (vδ δ) 2 μ := by
    change MemLp (m • gδ δ) 2 (volume.restrict K)
    exact hmMem.smul (hGδ δ)
  have hv : MemLp v 2 μ := by
    change MemLp (m • g) 2 (volume.restrict K)
    exact hmMem.smul hG
  have hdiffG (δ : ℝ) : MemLp (fun x => gδ δ x - g x) 2 μ := by
    change MemLp (gδ δ - g) 2 (volume.restrict K)
    exact (hGδ δ).sub hG
  have hdiffV (δ : ℝ) : MemLp (fun x => vδ δ x - v x) 2 μ := by
    have heq : (fun x => vδ δ x - v x) =ᵐ[μ]
        (fun x => m x • (gδ δ x - g x)) := by
      filter_upwards with x
      simp [vδ, v, smul_sub]
    rw [memLp_congr_ae heq]
    apply (hdiffG δ).of_le_mul (c := Real.sqrt B)
      ((hmcont.aestronglyMeasurable.restrict).smul
        (hdiffG δ).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    have hmx := hmBound x hx
    calc
      ‖m x • (gδ δ x - g x)‖ ≤ ‖m x‖ * ‖gδ δ x - g x‖ :=
        norm_smul_le _ _
      _ ≤ Real.sqrt B * ‖gδ δ x - g x‖ :=
        mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hmx) (norm_nonneg _)
  let unweightedDeltaLp (δ : ℝ) : GKEK.Phase d →₂[μ] GKEK.Pos d :=
    (hdiffG δ).toLp (fun x => gδ δ x - g x)
  let vδLp (δ : ℝ) : GKEK.Phase d →₂[μ] GKEK.Pos d :=
    (hvδ δ).toLp (vδ δ)
  let vLp : GKEK.Phase d →₂[μ] GKEK.Pos d := hv.toLp v
  have hconv' : Tendsto
      (fun δ => ∫ x, ‖gδ δ x - g x‖ ^ 2 ∂μ)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    change Tendsto (fun δ => ∫ x in K, ‖gδ δ x - g x‖ ^ 2 ∂volume)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0)
    exact hconv
  have hnormsq (δ : ℝ) :
      ∫ x, ‖gδ δ x - g x‖ ^ 2 ∂μ = ‖unweightedDeltaLp δ‖ ^ 2 := by
    simpa [unweightedDeltaLp] using kineticLocalizedEnergy_integralSq_eq_LpNormSq
      (hdiffG δ)
  have hnorm : Tendsto (fun δ => ‖unweightedDeltaLp δ‖)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.continuousAt.tendsto).comp hconv'
    have heq : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
        Real.sqrt (∫ x, ‖gδ δ x - g x‖ ^ 2 ∂μ) =
          ‖unweightedDeltaLp δ‖ := by
      filter_upwards with δ
      rw [hnormsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    have h' : Tendsto (fun δ => Real.sqrt (∫ x, ‖gδ δ x - g x‖ ^ 2 ∂μ))
        (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by simpa [Function.comp_def] using h
    exact h'.congr' heq
  have hweightBound (δ : ℝ) :
      eLpNorm (fun x => vδ δ x - v x) 2 μ ≤
        ENNReal.ofReal (Real.sqrt B) *
          eLpNorm (fun x => gδ δ x - g x) 2 μ := by
    let c : NNReal := ⟨Real.sqrt B, Real.sqrt_nonneg B⟩
    have hpoint : ∀ᵐ x ∂μ,
        ‖vδ δ x - v x‖₊ ≤ c * ‖gδ δ x - g x‖₊ := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hmx := hmBound x hx
      have hreal : ‖vδ δ x - v x‖ ≤
          Real.sqrt B * ‖gδ δ x - g x‖ := by
        calc
          ‖vδ δ x - v x‖ = ‖m x • (gδ δ x - g x)‖ := by simp [vδ, v, smul_sub]
          _ ≤ ‖m x‖ * ‖gδ δ x - g x‖ := norm_smul_le _ _
          _ ≤ Real.sqrt B * ‖gδ δ x - g x‖ :=
            mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hmx) (norm_nonneg _)
      exact_mod_cast hreal
    have h := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (hdiffV δ).aestronglyMeasurable hpoint (2 : ℝ≥0∞)
    change eLpNorm (fun x => vδ δ x - v x) 2 μ ≤
      ENNReal.ofNNReal c * eLpNorm (fun x => gδ δ x - g x) 2 μ at h
    have hc : ENNReal.ofNNReal c = ENNReal.ofReal (Real.sqrt B) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (Real.sqrt_nonneg B)]
      apply congrArg (fun r : NNReal => (r : ENNReal))
      apply Subtype.ext
      rfl
    rw [hc] at h
    exact h
  have hweightNorm : Tendsto
      (fun δ => (eLpNorm (fun x => vδ δ x - v x) 2 μ).toReal)
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    apply (tendsto_order.2 ⟨?_, ?_⟩)
    · intro a ha
      filter_upwards with δ
      exact lt_of_lt_of_le ha ENNReal.toReal_nonneg
    · intro a ha
      have hsmall := (tendsto_order.1 hnorm).2 (a / (Real.sqrt B + 1)) (by positivity)
      filter_upwards [hsmall] with δ hδ
      have hRHSneTop : ENNReal.ofReal (Real.sqrt B) *
          eLpNorm (fun x => gδ δ x - g x) 2 μ ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (hdiffG δ).eLpNorm_ne_top
      have hle := ENNReal.toReal_mono hRHSneTop (hweightBound δ)
      have hmul :
          (ENNReal.ofReal (Real.sqrt B) *
            eLpNorm (fun x => gδ δ x - g x) 2 μ).toReal =
            Real.sqrt B * (eLpNorm (fun x => gδ δ x - g x) 2 μ).toReal := by
        rw [ENNReal.toReal_mul]
        rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg B)]
      rw [hmul] at hle
      have hcoef : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
      have hnormδ : (eLpNorm (fun x => gδ δ x - g x) 2 μ).toReal =
          ‖unweightedDeltaLp δ‖ := by
        rw [Lp.norm_def]
        apply congrArg ENNReal.toReal
        exact eLpNorm_congr_ae ((hdiffG δ).coeFn_toLp).symm
      rw [hnormδ] at hle
      calc
        (eLpNorm (fun x => vδ δ x - v x) 2 μ).toReal ≤
            Real.sqrt B * ‖unweightedDeltaLp δ‖ := hle
        _ < a := by
          calc
            Real.sqrt B * ‖unweightedDeltaLp δ‖ ≤
                Real.sqrt B * (a / (Real.sqrt B + 1)) :=
              mul_le_mul_of_nonneg_left hδ.le hcoef
            _ < a := by
              have hsqrt : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
              have hratio : Real.sqrt B / (Real.sqrt B + 1) < 1 := by
                apply (div_lt_one (by positivity)).2
                linarith
              calc
                Real.sqrt B * (a / (Real.sqrt B + 1)) =
                    a * (Real.sqrt B / (Real.sqrt B + 1)) := by ring
                _ < a * 1 := mul_lt_mul_of_pos_left hratio ha
                _ = a := by ring
  have hvDeltaNorm (δ : ℝ) :
      dist (vδLp δ) vLp = (eLpNorm (fun x => vδ δ x - v x) 2 μ).toReal := by
    rw [Lp.dist_def]
    apply congrArg ENNReal.toReal
    have hδae := (hvδ δ).coeFn_toLp
    have hae := hv.coeFn_toLp
    exact eLpNorm_congr_ae (hδae.sub hae)
  have hvTendsto : Tendsto vδLp (nhdsWithin 0 (Ioi 0)) (𝓝 vLp) := by
    apply Metric.tendsto_nhds.2
    intro r hr
    filter_upwards [(tendsto_order.1 hweightNorm).2 r hr] with δ hδ
    rw [hvDeltaNorm]
    simpa [Real.dist_eq] using hδ
  have hvEnergy (δ : ℝ) :
      ∫ x in K, a x * ‖gδ δ x‖ ^ 2 ∂volume = ‖vδLp δ‖ ^ 2 := by
    rw [show (∫ x in K, a x * ‖gδ δ x‖ ^ 2 ∂volume) =
        ∫ x, ‖vδ δ x‖ ^ 2 ∂μ by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      calc
        a x * ‖gδ δ x‖ ^ 2 = (Real.sqrt (a x)) ^ 2 * ‖gδ δ x‖ ^ 2 := by
          rw [Real.sq_sqrt (hanonneg x)]
        _ = ‖vδ δ x‖ ^ 2 := by
          simp [vδ, m, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          ring]
    simpa [vδLp] using kineticLocalizedEnergy_integralSq_eq_LpNormSq (hvδ δ)
  have hvEnergyLimit :
      ∫ x in K, a x * ‖g x‖ ^ 2 ∂volume = ‖vLp‖ ^ 2 := by
    rw [show (∫ x in K, a x * ‖g x‖ ^ 2 ∂volume) =
        ∫ x, ‖v x‖ ^ 2 ∂μ by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      calc
        a x * ‖g x‖ ^ 2 = (Real.sqrt (a x)) ^ 2 * ‖g x‖ ^ 2 := by
          rw [Real.sq_sqrt (hanonneg x)]
        _ = ‖v x‖ ^ 2 := by
          simp [v, m, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          ring]
    simpa [vLp] using kineticLocalizedEnergy_integralSq_eq_LpNormSq hv
  have hcont : Continuous (fun f : GKEK.Phase d →₂[μ] GKEK.Pos d => ‖f‖ ^ 2) :=
    continuous_norm.pow 2
  have henergyTendsto : Tendsto (fun δ => ‖vδLp δ‖ ^ 2)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (‖vLp‖ ^ 2)) :=
    hcont.continuousAt.tendsto.comp hvTendsto
  simpa [hvEnergy, hvEnergyLimit] using henergyTendsto

set_option linter.style.haveILetI false in
/-- Mollified localized energy identity for a bounded continuous solution with a finite signed
measure source (equation (ca:eq:kinetic-localized-energy)). This is the smooth identity step before
taking the mollification limit. -/
theorem kineticLocalizedEnergyMollifiedIdentity {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ)
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (hbounded : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (hcontinuous : Continuous u)
    (heq : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε u σ) :
    ∃ φ₀ : GKEK.Phase d → ℝ,
      GKEK.Internal.Cauchy.IsPhaseMollifier φ₀ ∧
      ∃ φ : ℝ → GKEK.Phase d → ℝ,
        (∀ δ (hδ : 0 < δ) x,
          φ δ x = GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ x) ∧
        (∀ δ, 0 < δ → GKEK.IsPhaseTest (φ δ)) ∧
        (∀ δ, 0 < δ → ∀ x, φ δ (-x) = φ δ x) ∧
        (∀ δ, 0 < δ → ∫ x, φ δ x ∂volume = 1) ∧
        (∀ δ, 0 < δ → tsupport (φ δ) ⊆ Metric.closedBall 0 δ) ∧
      ∃ ν : GKEK.SignedRadonMeasureOn Set.univ,
        GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν ∧
        ∃ C : ℝ → GKEK.Phase d → ℝ,
        ∃ F : ℝ → GKEK.Phase d → GKEK.Pos d,
        ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∃ Gδ : ℝ → GKEK.Phase d → GKEK.Pos d,
        ∃ G : GKEK.Phase d → GKEK.Pos d,
          GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
          (∀ K, IsCompact K → MemLp G (2 : ℝ≥0∞) (volume.restrict K)) ∧
          (∀ δ (hδ : 0 < δ) x,
            Gδ δ x = GKEK.gradP (fun z =>
              GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0,x)) ∧
          (∀ K, IsCompact K → ∃ M, ∀ δ, 0 < δ → δ < δ₀ →
            ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume ≤ M) ∧
          (∀ K, IsCompact K → Tendsto
            (fun δ : ℝ => ∫ x in K, ‖Gδ δ x - G x‖ ^ 2 ∂volume)
            (nhdsWithin 0 (Ioi 0)) (𝓝 0)) ∧
          (∀ ψ, GKEK.IsPhaseTest ψ →
            GKEK.signedRadonPairing σ
              (fun x => ψ x / GKEK.gibbsDensity U ε x) =
              GKEK.signedRadonPairing ν ψ) ∧
          (∀ δ, 0 < δ → δ < δ₀ → ∀ K, IsCompact K →
            IntegrableOn (C δ) K volume ∧
            MemLp (F δ) (2 : ℝ≥0∞) (volume.restrict K)) ∧
          (∀ K, IsCompact K → Tendsto
            (fun δ => eLpNorm (C δ) 1 (volume.restrict K))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
            Tendsto (fun δ => eLpNorm (F δ) 2 (volume.restrict K))
            (nhdsWithin 0 (Ioi 0)) (𝓝 0) ∧
            ∀ η : ℝ, 0 < η → ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
              ∀ x ∈ K, |C δ x| < η) ∧
          (∀ δ (hδ : 0 < δ) x,
            F δ x = GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδ⟩
              (fun z => u z.2) 0 x) ∧
          (∀ δ, 0 < δ → Continuous (fun x : GKEK.Phase d =>
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, φ δ (x-y.1)
              ∂ν.positive) -
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, φ δ (x-y.1)
              ∂ν.negative))) ∧
          ∀ χ, GKEK.IsPhaseTest χ → (∀ x, 0 ≤ χ x) →
          ∀ δ (hδ : 0 < δ), δ < δ₀ →
            γ * ε * ∫ x, χ x *
                ‖GKEK.gradP (fun z =>
                  GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0, x)‖ ^ 2
                ∂GKEK.gibbs U ε =
              ∫ x, χ x *
                  GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u x *
                  (((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                      GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ (x-y.1)
                        ∂ν.positive) -
                    (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                      GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ (x-y.1)
                        ∂ν.negative)) - C δ x) ∂GKEK.gibbs U ε -
                ∫ x, inner ℝ (F δ x)
                  (GKEK.gradP (fun z => χ z.2 *
                    GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2 *
                    GKEK.gibbsDensity U ε z.2) (0, x)) ∂volume +
                (1 / 2) * ∫ x,
                  (GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u x) ^ 2 *
                    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
                    ∂GKEK.gibbs U ε := by
  classical
  letI instCapacityKineticLocalizedEnergyPhaseVolumeNegInvariant :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
    letI instCapacityKineticLocalizedEnergyPhasePseudoMetrizable :
        TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
    letI instCapacityKineticLocalizedEnergyPhaseInnerRegular :
        (volume : Measure (GKEK.Phase d)).InnerRegular :=
      Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
        volume
    exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
  let φ₀ : GKEK.Phase d → ℝ :=
    Classical.choose (GKEK.Internal.Cauchy.localPairing_existsPhaseMollifier d)
  have hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀ :=
    Classical.choose_spec (GKEK.Internal.Cauchy.localPairing_existsPhaseMollifier d)
  let positiveScale (δ : ℝ) : {δ : ℝ // 0 < δ} :=
    if hδ : 0 < δ then ⟨δ, hδ⟩ else ⟨1, by norm_num⟩
  let φ : ℝ → GKEK.Phase d → ℝ := fun δ x =>
    GKEK.Internal.Cauchy.phaseMollifier φ₀ (positiveScale δ) x
  have hφfixed : ∀ δ (hδ : 0 < δ) x,
      φ δ x = GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ x := by
    intro δ hδ x
    simp [φ, positiveScale, hδ]
  have hkernel (δ : ℝ) (hδ : 0 < δ) :=
    GKEK.Internal.Cauchy.phaseMollifier_isPhaseTest_and_support φ₀ hφ₀ ⟨δ, hδ⟩
  have hφ : ∀ δ, 0 < δ → GKEK.IsPhaseTest (φ δ) := by
    intro δ hδ
    simpa [φ, positiveScale, hδ] using (hkernel δ hδ).1
  have hφeven : ∀ δ, 0 < δ → ∀ x, φ δ (-x) = φ δ x := by
    intro δ hδ x
    simp [φ, positiveScale, hδ, GKEK.Internal.Cauchy.phaseMollifier,
      hφ₀.2.2.1]
  have hφsupp : ∀ δ, 0 < δ →
      tsupport (φ δ) ⊆ Metric.closedBall 0 δ := by
    intro δ hδ
    simpa [φ, positiveScale, hδ] using (hkernel δ hδ).2.1
  have hdim : Module.finrank ℝ (GKEK.Phase d) = 2 * d := by
    calc
      Module.finrank ℝ (GKEK.Phase d) =
          Module.finrank ℝ (GKEK.Pos d × GKEK.Pos d) :=
        (WithLp.linearEquiv 2 ℝ (GKEK.Pos d × GKEK.Pos d)).finrank_eq
      _ = Module.finrank ℝ (GKEK.Pos d) + Module.finrank ℝ (GKEK.Pos d) :=
        Module.finrank_prod
      _ = 2 * d := by simp [GKEK.Pos, two_mul]
  have hφunit : ∀ δ, 0 < δ → ∫ x, φ δ x ∂volume = 1 := by
    intro δ hδ
    let a : ℝ := δ⁻¹
    have ha : 0 < a := inv_pos.mpr hδ
    have hscale := Measure.integral_comp_smul
      (μ := (volume : Measure (GKEK.Phase d))) φ₀ a
    have hpow : 0 < a ^ (2 * d) := pow_pos ha _
    rw [show (∫ x, φ δ x ∂volume) =
        a ^ (2 * d) * ∫ x, φ₀ (a • x) ∂volume by
      simp [φ, positiveScale, hδ, GKEK.Internal.Cauchy.phaseMollifier, a,
        ← integral_const_mul]]
    rw [hscale, hdim, hφ₀.2.2.2.2]
    rw [abs_of_pos (inv_pos.mpr hpow)]
    simp only [smul_eq_mul]
    simp [mul_inv_cancel₀ (pow_ne_zero _ ha.ne')]
  obtain ⟨ν, hν, hνpair, C, F, δ₀, hδ₀, hforce, hFloc, hsmall, hkernelSmooth,
      hCident, hFident⟩ :=
    GKEK.Internal.Capacity.kineticEnergyMollifiedMeasureEquation
      hd U hUlip hU0 hUconf γ ε hγ hε u hcontinuous hbounded σ hσ heq
      φ₀ hφ₀ φ hφfixed hφ hφeven hφunit hφsupp
  let Gδ : ℝ → GKEK.Phase d → GKEK.Pos d := fun δ x =>
    GKEK.gradP
      (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ (positiveScale δ) u z.2) (0, x)
  have hGδ : ∀ (δ : ℝ) (hδ : 0 < δ) (x : GKEK.Phase d),
      Gδ δ x = GKEK.gradP
        (fun z => GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0, x) := by
    intro δ hδ x
    simp [Gδ, positiveScale, hδ]
  obtain ⟨hGenergyBound, G, hGweak, hGlimit⟩ :=
    GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit
      hd U hUlip hU0 hUconf γ ε hγ hε u hcontinuous hbounded σ hσ heq
      φ₀ hφ₀ φ hφfixed hφ hφeven hφunit hφsupp δ₀ hδ₀ C F ν hν hνpair
      (fun δ hδ hδlt K hK => (hFloc δ hδ hδlt K hK).1)
      (fun δ hδ hδlt K hK => (hFloc δ hδ hδlt K hK).2)
      hforce (fun K hK => (hsmall K hK).1)
      (fun K hK => (hsmall K hK).2.1) Gδ hGδ
  refine ⟨φ₀, hφ₀, φ, hφfixed, hφ, hφeven, hφunit, hφsupp,
    ν, hν, C, F, δ₀, hδ₀, Gδ, G, hGweak, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro K hK
    exact (hGlimit K hK).1
  · exact hGδ
  · exact hGenergyBound
  · intro K hK
    exact (hGlimit K hK).2
  · exact hνpair
  · intro δ hδ hδlt K hK
    exact hFloc δ hδ hδlt K hK
  · exact hsmall
  · exact hFident
  · intro δ hδ
    exact (hkernelSmooth δ hδ).continuous
  · intro χ hχ hχnonneg δ hδ hδlt
    let K : Set (GKEK.Phase d) := tsupport χ
    have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
    let mollified (δ : ℝ) : GKEK.Phase d → ℝ := fun x =>
      GKEK.Internal.Cauchy.phaseMollify φ₀ (positiveScale δ) u x
    let jordanConvolution (δ : ℝ) : GKEK.Phase d → ℝ := fun x =>
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, φ δ (x-y.1) ∂ν.positive) -
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, φ δ (x-y.1) ∂ν.negative)
    let residual (δ : ℝ) : GKEK.Phase d → ℝ := fun x =>
      jordanConvolution δ x - C δ x
    have hmollifiedSmooth (δ : ℝ) (hδ : 0 < δ) :
        ContDiff ℝ ∞ (mollified δ) := by
      simpa [mollified, positiveScale, hδ] using
        GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit_mollifySmooth
          φ₀ hφ₀ u hcontinuous ⟨δ, hδ⟩
    have hmollifiedConvolution (δ : ℝ) (hδ : 0 < δ) (x : GKEK.Phase d) :
        mollified δ x = ∫ y, u (x-y) * φ δ y ∂volume := by
      have hφδ : φ δ = GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ :=
        funext (hφfixed δ hδ)
      calc
        mollified δ x =
            ∫ y, u y * GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ (x-y)
              ∂volume := by
          simp [mollified, positiveScale, hδ,
            GKEK.Internal.Cauchy.phaseMollify]
        _ = ∫ y, (fun z => u (x-z) * φ δ z) (x-y) ∂volume := by
          apply integral_congr_ae
          filter_upwards with y
          rw [hφδ]
          simp
        _ = ∫ y, u (x-y) * φ δ y ∂volume := by
          exact integral_sub_left_eq_self
            (fun z => u (x-z) * φ δ z) volume x
    have hJcontinuous (δ : ℝ) (hδ : 0 < δ) :
        Continuous (jordanConvolution δ) := by
      simpa [jordanConvolution] using (hkernelSmooth δ hδ).continuous
    have hresidualLocallyIntegrable (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀) :
        LocallyIntegrableOn (residual δ) Set.univ volume := by
      have hJloc : LocallyIntegrableOn (jordanConvolution δ) Set.univ volume :=
        (hJcontinuous δ hδ).locallyIntegrable.locallyIntegrableOn Set.univ
      have hCloc : LocallyIntegrableOn (C δ) Set.univ volume := by
        rw [locallyIntegrableOn_iff isOpen_univ.isLocallyClosed]
        intro K' _ hK'
        exact (hFloc δ hδ hδlt K' hK').1
      change LocallyIntegrableOn (jordanConvolution δ - C δ) Set.univ volume
      exact hJloc.sub hCloc
    have hmollifiedForceEquation (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀) :
        ∀ ψ, GKEK.IsPhaseTest ψ →
          ∫ x, mollified δ x *
              (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x) ∂volume =
            ∫ x, residual δ x * ψ x ∂volume -
              ∫ x, inner ℝ (F δ x)
                (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
      intro ψ hψ
      have heq := hforce δ hδ hδlt ψ hψ
      have hleft : (fun x => mollified δ x *
          (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x)) =ᵐ[volume]
          (fun x => (∫ y, u (x-y) * φ δ y ∂volume) *
          (-GKEK.phaseLebesgueAdjointFor .forward U γ ε ψ x)) := by
        filter_upwards with x
        rw [hmollifiedConvolution δ hδ x]
      rw [integral_congr_ae hleft]
      calc
        _ = ∫ x,
            ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.positive) -
              (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.negative) - C δ x) * ψ x ∂volume -
              ∫ x, inner ℝ (F δ x)
                (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := heq
        _ = ∫ x, residual δ x * ψ x ∂volume -
              ∫ x, inner ℝ (F δ x)
                (GKEK.gradP (fun z => ψ z.2) (0,x)) ∂volume := by
          simp only [residual, jordanConvolution]
    have henergyForSmallδ (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀) :
        γ * ε * ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε =
          ∫ x, χ x * mollified δ x * residual δ x ∂GKEK.gibbs U ε -
            ∫ x, inner ℝ (F δ x)
              (GKEK.gradP (fun z => χ z.2 * mollified δ z.2 *
                GKEK.gibbsDensity U ε z.2) (0,x)) ∂volume +
            (1 / 2) * ∫ x, mollified δ x ^ 2 *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0,x) ∂GKEK.gibbs U ε := by
      let r := residual δ
      have hr := hresidualLocallyIntegrable δ hδ hδlt
      have hF : ∀ K', IsCompact K' →
          MemLp (F δ) (2 : ℝ≥0∞) (volume.restrict K') := by
        intro K' hK'
        exact (hFloc δ hδ hδlt K' hK').2
      have hweak :=
        GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit_smoothWeakEquation
          U hUlip γ ε hγ hε (mollified δ) (hmollifiedSmooth δ hδ)
          r hr (F δ) hF (hmollifiedForceEquation δ hδ hδlt)
      have hsmooth :=
        (GKEK.Internal.Capacity.kineticSmoothLocalEnergy
          hd U hUlip γ ε hγ hε (mollified δ) (hmollifiedSmooth δ hδ) χ hχ).2
          r hr (F δ) hF hweak
      have hGδeq (x : GKEK.Phase d) :
          Gδ δ x = GKEK.gradP (fun z => mollified δ z.2) (0,x) := by
        simp [Gδ, mollified, positiveScale, hδ]
      have hleft : (fun x => χ x * ‖Gδ δ x‖ ^ 2) =ᵐ[GKEK.gibbs U ε]
          (fun x => χ x *
            ‖GKEK.gradP (fun z => mollified δ z.2) (0,x)‖ ^ 2) := by
        filter_upwards with x
        rw [hGδeq x]
      rw [integral_congr_ae hleft]
      simpa [r, residual, mollified] using hsmooth
    simpa [Gδ, positiveScale, mollified, residual, jordanConvolution, φ, hδ] using
      henergyForSmallδ δ hδ hδlt

private theorem kineticLocalizedEnergy_integral_eq_setIntegral_of_tsupport_subset
    {d : ℕ} {K : Set (GKEK.Phase d)} {f : GKEK.Phase d → ℝ}
    (hSupport : tsupport f ⊆ K) :
    ∫ x, f x ∂volume = ∫ x in K, f x ∂volume := by
  rw [← MeasureTheory.setIntegral_univ]
  apply MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (subset_univ K)
  intro x hx
  exact image_eq_zero_of_notMem_tsupport (fun h => hx.2 (hSupport h))

private theorem kineticLocalizedEnergy_absMulIntegral_le_eLpNormOne
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {B : ℝ}
    (hg : MemLp g (1 : ℝ≥0∞) μ)
    (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) :
    |∫ x, f x * g x ∂μ| ≤ B * (eLpNorm g 1 μ).toReal := by
  have hgInt : Integrable g μ := memLp_one_iff_integrable.mp hg
  have hprod : Integrable (fun x => f x * g x) μ := hgInt.bdd_mul hf hbound
  have hmajor : Integrable (fun x => B * ‖g x‖) μ := hgInt.norm.const_mul B
  have hmono : (∫ x, ‖f x * g x‖ ∂μ) ≤ ∫ x, B * ‖g x‖ ∂μ := by
    apply integral_mono_ae hprod.norm hmajor
    filter_upwards [hbound] with x hx
    calc
      ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
      _ ≤ B * ‖g x‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have hnormEq : ∫ x, ‖g x‖ ∂μ = (eLpNorm g 1 μ).toReal := by
    calc
      ∫ x, ‖g x‖ ∂μ = (∫⁻ x, ‖g x‖ₑ ∂μ).toReal :=
        integral_norm_eq_lintegral_eNorm hgInt.aestronglyMeasurable
      _ = (eLpNorm g 1 μ).toReal := by
        rw [← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
  calc
    |∫ x, f x * g x ∂μ| = ‖∫ x, f x * g x ∂μ‖ := by rw [Real.norm_eq_abs]
    _ ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, B * ‖g x‖ ∂μ := hmono
    _ = B * ∫ x, ‖g x‖ ∂μ := by rw [integral_const_mul]
    _ = B * (eLpNorm g 1 μ).toReal := by rw [hnormEq]

private theorem kineticLocalizedEnergy_gradP_zero_of_notMem_tsupport
    {d : ℕ} (χ : GKEK.Phase d → ℝ)
    {x : GKEK.Phase d} (hx : x ∉ tsupport χ) :
    GKEK.gradP (fun z => χ z.2) (0, x) = 0 := by
  let f : GKEK.Pos d → ℝ := fun p => χ (GKEK.Phase.mk x.q p)
  have hphase : ContDiff ℝ ∞ (fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) := by
    change ContDiff ℝ ∞ (fun p => WithLp.toLp 2 (x.q, p))
    exact WithLp.contDiff_toLp.comp (contDiff_const.prodMk contDiff_id)
  have hnot : x.p ∉ tsupport f := by
    intro hp
    have hpull := tsupport_comp_subset_preimage
      (f := fun p : GKEK.Pos d => GKEK.Phase.mk x.q p) χ hphase.continuous hp
    have hmk : GKEK.Phase.mk x.q x.p = x := by
      apply (WithLp.equiv 2 (GKEK.Pos d × GKEK.Pos d)).injective
      apply Prod.ext <;>
        simp [GKEK.Phase.mk, GKEK.Phase.q, GKEK.Phase.p,
          WithLp.equiv_apply, WithLp.ofLp_fst, WithLp.ofLp_snd]
    exact hx (by simpa [f, hmk] using hpull)
  change gradient f x.p = 0
  ext i
  calc
    (gradient f x.p).ofLp i =
        inner ℝ (gradient f x.p) (EuclideanSpace.single i 1) := by
          rw [EuclideanSpace.inner_single_right]
          simp
    _ = fderiv ℝ f x.p (EuclideanSpace.single i 1) := inner_gradient_left
    _ = 0 := by rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) hnot]; simp

set_option linter.style.haveILetI false in
/-- Localized energy identity after removing the phase mollification (equation
(ca:eq:kinetic-localized-energy)). -/
theorem kineticLocalizedEnergy {d : ℕ} (hd : 1 ≤ d)
    (U : GKEK.Pos d → ℝ) (hUlip : LocallyLipschitz U)
    (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ)
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (hbounded : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (hcontinuous : Continuous u)
    (heq : GKEK.GibbsWeightedDistributionEquationOn .forward Set.univ U γ ε u σ) :
    ∃ G : GKEK.Phase d → GKEK.Pos d,
      GKEK.HasWeakMomentumGradientOn Set.univ u G ∧
      (∀ K, IsCompact K → MemLp G (2 : ℝ≥0∞) (volume.restrict K)) ∧
      ∀ χ, GKEK.IsPhaseTest χ → (∀ x, 0 ≤ χ x) →
        γ * ε * ∫ x, χ x * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε =
          GKEK.signedRadonPairing σ (fun x => χ x * u x) +
            (1 / 2) * ∫ x, u x ^ 2 *
              GKEK.adjOp U γ ε (fun z => χ z.2) (0, x) ∂GKEK.gibbs U ε := by
  classical
  rcases kineticLocalizedEnergyMollifiedIdentity hd U hUlip hU0 hUconf γ ε hγ hε
      u σ hσ hbounded hcontinuous heq with
    ⟨φ₀, hφ₀, φ, hφfixed, hφ, hφeven, hφunit, hφsupp,
      ν, hν, C, F, δ₀, hδ₀, Gδ, G, hGweak, hGlocal, hGδ, hGenergyBound,
      hGstrong, hνpair, hFloc, hsmall, hFidentity, hJkernelContinuous, henergy⟩
  refine ⟨G, hGweak, hGlocal, ?_⟩
  intro χ hχ hχnonneg
  let l : Filter ℝ := nhdsWithin 0 (Ioi 0)
  let K : Set (GKEK.Phase d) := tsupport χ
  have hK : IsCompact K := by simpa [K] using hχ.2.isCompact
  let mollified : ℝ → GKEK.Phase d → ℝ := fun δ x =>
    GKEK.Internal.Cauchy.phaseMollify φ₀
      (if hδ : 0 < δ then ⟨δ, hδ⟩ else ⟨1, by norm_num⟩) u x
  letI instCapacityKineticLocalizedEnergyPhaseVolumeNegInvariant :
      (volume : Measure (GKEK.Phase d)).IsNegInvariant := by
    letI instCapacityKineticLocalizedEnergyPhasePseudoMetrizable :
        TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
    letI instCapacityKineticLocalizedEnergyPhaseInnerRegular :
        (volume : Measure (GKEK.Phase d)).InnerRegular :=
      Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
        volume
    exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume
  have hmollifiedConv (δ : ℝ) (hδ : 0 < δ) (x : GKEK.Phase d) :
      mollified δ x = ∫ y, u (x-y) * φ δ y ∂volume := by
    have hφδ : φ δ = GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ :=
      funext (hφfixed δ hδ)
    calc
      mollified δ x =
          ∫ y, u y * GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ (x-y)
            ∂volume := by
        simp [mollified, hδ, GKEK.Internal.Cauchy.phaseMollify]
      _ = ∫ y, (fun z => u (x-z) * φ δ z) (x-y) ∂volume := by
        apply integral_congr_ae
        filter_upwards with y
        rw [hφδ]
        simp
      _ = ∫ y, u (x-y) * φ δ y ∂volume :=
        integral_sub_left_eq_self (fun z => u (x-z) * φ δ z) volume x
  have hmollifiedUniform : TendstoUniformlyOn mollified u l K := by
    have h := kineticLocalizedEnergy_uniformMollification u hcontinuous K hK φ
      (fun δ hδ x => by
        rw [hφfixed δ hδ x, GKEK.Internal.Cauchy.phaseMollifier]
        exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _) (hφ₀.2.1 _))
      hφunit hφsupp
    apply Metric.tendstoUniformlyOn_iff.2
    intro η hη
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h η hη,
      self_mem_nhdsWithin] with δ hclose hδ
    intro x hx
    have hclose' := hclose x hx
    rw [← hmollifiedConv δ hδ x] at hclose'
    exact hclose'
  let jordan : ℝ → GKEK.Phase d → ℝ := fun δ x =>
    (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, φ δ (x-y.1) ∂ν.positive) -
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, φ δ (x-y.1) ∂ν.negative)
  have hmeasurePairing := kineticEnergyMeasurePairing hd U hUlip hU0 hUconf
    γ ε hγ hε u hcontinuous hbounded σ hσ ν hν hνpair φ₀ hφ₀ φ hφfixed hφ
    hφeven hφunit hφsupp χ hχ
  have hmeasureEq (δ : ℝ) (hδ : 0 < δ) :
      ∫ x, χ x * mollified δ x * jordan δ x ∂GKEK.gibbs U ε =
        ∫ x, χ x * (∫ y, u (x-y) * φ δ y ∂volume) *
          GKEK.gibbsDensity U ε x * jordan δ x ∂volume := by
    rw [kineticLocalizedEnergy_integralGibbsToVolume U ε hUlip]
    apply integral_congr_ae
    filter_upwards with x
    rw [hmollifiedConv δ hδ x]
    simp only [jordan]
    ring
  have hmeasureLimit : Tendsto
      (fun δ => ∫ x, χ x * mollified δ x * jordan δ x ∂GKEK.gibbs U ε)
      l (𝓝 (GKEK.signedRadonPairing σ (fun x => χ x * u x))) := by
    apply Filter.Tendsto.congr' ?_ hmeasurePairing
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (hmeasureEq δ hδ).symm
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  let a : GKEK.Phase d → ℝ := fun x => χ x * ρ x
  have hρcont : Continuous ρ := by
    have hUcont : Continuous U := hUlip.continuous
    have hq : Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_fst 2 _ _
    have hp : Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) :=
      WithLp.continuous_snd 2 _ _
    have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
      (hUcont.comp hq).add ((continuous_norm.comp hp).pow 2 |>.div_const 2)
    change Continuous (fun x => Real.exp (-GKEK.ham U x / ε))
    exact Real.continuous_exp.comp (hham.neg.div_const ε)
  have ha : Continuous a := hχ.1.continuous.mul hρcont
  have hanonneg (x : GKEK.Phase d) : 0 ≤ a x :=
    mul_nonneg (hχnonneg x) (le_of_lt (Real.exp_pos _))
  obtain ⟨Bρ, hBρ⟩ := hK.exists_bound_of_continuousOn hρcont.continuousOn
  obtain ⟨Bχ, hBχ⟩ := hK.exists_bound_of_continuousOn hχ.1.continuous.norm.continuousOn
  obtain ⟨B, huB⟩ := hbounded
  have hB0 : 0 ≤ B := le_trans (abs_nonneg (u 0)) (huB 0)
  let B' : ℝ := (|Bχ| + 1) * (|Bρ| + 1)
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  have haBound : ∀ x ∈ K, a x ≤ B' := by
    intro x hx
    have hρx : ‖ρ x‖ ≤ Bρ := hBρ x hx
    have hχx : ‖χ x‖ ≤ Bχ := by simpa using hBχ x hx
    have hρabs : |ρ x| ≤ |Bρ| := by
      rw [Real.norm_eq_abs] at hρx
      exact hρx.trans (le_abs_self _)
    have hχabs : |χ x| ≤ |Bχ| := by
      rw [Real.norm_eq_abs] at hχx
      exact hχx.trans (le_abs_self _)
    have hρpos : 0 ≤ ρ x := le_of_lt (Real.exp_pos _)
    calc
      a x = χ x * ρ x := rfl
      _ ≤ |χ x| * |ρ x| := by
        rw [abs_of_nonneg (hχnonneg x), abs_of_nonneg hρpos]
      _ ≤ (|Bχ| + 1) * (|Bρ| + 1) := by
        calc
          |χ x| * |ρ x| ≤ (|Bχ| + 1) * |ρ x| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ ≤ (|Bχ| + 1) * (|Bρ| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = B' := rfl
  obtain ⟨Ba, hBa⟩ := hK.exists_bound_of_continuousOn ha.continuousOn
  have haBound' : ∀ x ∈ K, a x ≤ max 0 Ba := by
    intro x hx
    calc
      a x ≤ ‖a x‖ := le_abs_self _
      _ ≤ Ba := hBa x hx
      _ ≤ max 0 Ba := le_max_right _ _
  have hGδmem (δ : ℝ) (hδ : 0 < δ) :
      MemLp (Gδ δ) (2 : ℝ≥0∞) (volume.restrict K) := by
    exact GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit_mollifiedGradientLocallyMemLp
      φ₀ hφ₀ u hcontinuous ⟨δ, hδ⟩ (Gδ δ) (fun x => hGδ δ hδ x) K hK
  let Gδpos : ℝ → GKEK.Phase d → GKEK.Pos d := fun δ =>
    if hδ : 0 < δ then Gδ δ else 0
  have hGδposmem (δ : ℝ) :
      MemLp (Gδpos δ) (2 : ℝ≥0∞) (volume.restrict K) := by
    by_cases hδ : 0 < δ
    · simpa [Gδpos, hδ] using hGδmem δ hδ
    · simp [Gδpos, hδ]
  have hGstrongpos : Tendsto
      (fun δ => ∫ x in K, ‖Gδpos δ x - G x‖ ^ 2 ∂volume) l (𝓝 0) := by
    apply Filter.Tendsto.congr' ?_ (hGstrong K hK)
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    simp [Gδpos, hδpos]
  have hweightedSquare := kineticLocalizedEnergy_weightedSquareTendsto
    Gδpos G K hK a ha hanonneg ⟨max 0 Ba, le_max_left _ _, haBound'⟩
    (fun δ => hGδposmem δ)
    (hGlocal K hK) hGstrongpos
  have hquadraticEq (δ : ℝ) :
      ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε =
        ∫ x in K, a x * ‖Gδ δ x‖ ^ 2 ∂volume := by
    rw [kineticLocalizedEnergy_integralGibbsToVolume U ε hUlip]
    have hindicator : (fun x => ρ x * (χ x * ‖Gδ δ x‖ ^ 2)) =ᵐ[volume]
        K.indicator (fun x => ρ x * (χ x * ‖Gδ δ x‖ ^ 2)) := by
      filter_upwards with x
      by_cases hx : x ∈ K
      · simp [hx]
      · have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (by simpa [K] using hx)
        simp [hx, hχzero]
    rw [integral_congr_ae hindicator, integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hquadLimit : Tendsto
      (fun δ => ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε)
      l (𝓝 (∫ x in K, a x * ‖G x‖ ^ 2 ∂volume)) := by
    apply Filter.Tendsto.congr' ?_ hweightedSquare
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    simpa [Gδpos, hδpos] using (hquadraticEq δ).symm
  have hmollifiedCont (δ : ℝ) (hδ : 0 < δ) : Continuous (mollified δ) := by
    simpa [mollified, hδ] using
      (GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit_mollifySmooth
        φ₀ hφ₀ u hcontinuous ⟨δ, hδ⟩).continuous
  have hδlt : ∀ᶠ δ in l, δ < δ₀ := by
    have hIio : ∀ᶠ δ : ℝ in nhds 0, δ ∈ Iio δ₀ := Iio_mem_nhds hδ₀
    have h' : ∀ᶠ δ : ℝ in nhds 0, δ < δ₀ := by
      simpa only [mem_Iio] using hIio
    exact h'.filter_mono nhdsWithin_le_nhds
  have hcloseUniform : ∀ᶠ δ in l, ∀ x ∈ K, |mollified δ x - u x| < 1 := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hmollifiedUniform 1 (by norm_num)]
      with δ hδ x hx
    have h := hδ x hx
    simpa [Real.dist_eq, abs_sub_comm] using h
  let μK : Measure (GKEK.Phase d) := volume.restrict K
  let Bcomm : ℝ := (|Bχ| + 1) * (|Bρ| + 1) * (B + 1)
  have hBcomm : 0 ≤ Bcomm := by dsimp [Bcomm]; positivity
  have hcommEq (δ : ℝ) :
      ∫ x, χ x * mollified δ x * C δ x ∂GKEK.gibbs U ε =
        ∫ x in K, (χ x * ρ x * mollified δ x) * C δ x ∂volume := by
    rw [kineticLocalizedEnergy_integralGibbsToVolume U ε hUlip]
    have hzero : (fun x => ρ x * (χ x * mollified δ x * C δ x)) =ᵐ[volume]
        K.indicator (fun x => ρ x * (χ x * mollified δ x * C δ x)) := by
      filter_upwards with x
      by_cases hx : x ∈ K
      · simp [hx]
      · have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport (by simpa [K] using hx)
        simp [hx, hχzero]
    rw [integral_congr_ae hzero, integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hCmem (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀) :
      MemLp (C δ) 1 μK := by
    exact memLp_one_iff_integrable.mpr (hFloc δ hδ hδlt K hK).1
  have hcommEstimate : ∀ᶠ δ in l,
      |∫ x, χ x * mollified δ x * C δ x ∂GKEK.gibbs U ε| ≤
        Bcomm * (eLpNorm (C δ) 1 μK).toReal := by
    filter_upwards [self_mem_nhdsWithin, hδlt, hcloseUniform] with δ hδ hδlt' hclose
    have hCoeffBound : ∀ᵐ x ∂μK,
        ‖χ x * ρ x * mollified δ x‖ ≤ Bcomm := by
      filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
      have hχx : |χ x| ≤ |Bχ| := by
        have h := hBχ x hx
        simpa [Real.norm_eq_abs] using h.trans (le_abs_self _)
      have hρx : |ρ x| ≤ |Bρ| := by
        have h := hBρ x hx
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_abs_self _)
      have hmδx : |mollified δ x| ≤ B + 1 := by
        have hdiff : |mollified δ x - u x| < 1 := hclose x hx
        have htriangle : |mollified δ x| ≤
            |mollified δ x - u x| + |u x| := by
          calc
            |mollified δ x| = |(mollified δ x - u x) + u x| := by congr 1; ring
            _ ≤ |mollified δ x - u x| + |u x| := abs_add_le _ _
        linarith [huB x]
      calc
        ‖χ x * ρ x * mollified δ x‖ = |χ x| * |ρ x| * |mollified δ x| := by
          simp [Real.norm_eq_abs, mul_assoc]
        _ ≤ (|Bχ| + 1) * (|Bρ| + 1) * (B + 1) := by
          have hχ' : |χ x| ≤ |Bχ| + 1 := by linarith
          have hρ' : |ρ x| ≤ |Bρ| + 1 := by linarith
          have hm' : |mollified δ x| ≤ B + 1 := hmδx
          calc
            |χ x| * |ρ x| * |mollified δ x| ≤
                (|Bχ| + 1) * (|Bρ| + 1) * |mollified δ x| := by
              gcongr
            _ ≤ (|Bχ| + 1) * (|Bρ| + 1) * (B + 1) := by
              gcongr
        _ = Bcomm := rfl
    have hCmemδ := hCmem δ hδ hδlt'
    have hCbound := kineticLocalizedEnergy_absMulIntegral_le_eLpNormOne
      hCmemδ ((hχ.1.continuous.mul hρcont).mul (hmollifiedCont δ hδ)).aestronglyMeasurable.restrict
      hCoeffBound
    rw [hcommEq δ]
    exact hCbound
  have hCnormReal : Tendsto (fun δ => (eLpNorm (C δ) 1 μK).toReal) l (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsmall K hK).1
  have hCboundReal : Tendsto
      (fun δ => Bcomm * (eLpNorm (C δ) 1 μK).toReal) l (𝓝 0) := by
    simpa using hCnormReal.const_mul Bcomm
  have hcommLimit : Tendsto
      (fun δ => ∫ x, χ x * mollified δ x * C δ x ∂GKEK.gibbs U ε)
      l (𝓝 0) := by
    apply Metric.tendsto_nhds.2
    intro η hη
    have hsmallNorm := (tendsto_order.1 hCboundReal).2 η hη
    filter_upwards [hsmallNorm, hcommEstimate] with δ hnorm herr
    rw [Real.dist_eq]
    simpa using lt_of_le_of_lt herr hnorm
  let operator : GKEK.Phase d → ℝ := fun x =>
    GKEK.adjOp U γ ε (fun z => χ z.2) (0, x)
  let forceIntegral : ℝ → ℝ := fun δ =>
    ∫ x, inner ℝ (F δ x)
      (GKEK.gradP (fun z => χ z.2 * mollified δ z.2 * ρ z.2) (0, x)) ∂volume
  have hzeroSpaceTest : GKEK.IsSmoothCompactTimePhaseTest
      (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) := by
    exact ⟨contDiff_const, by
      change IsCompact (tsupport (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)))
      simp⟩
  have hforceError := GKEK.Internal.Cauchy.kineticForceEnergyError
    γ ε hγ hε (fun _ : ℝ × GKEK.Phase d => (0 : ℝ)) hzeroSpaceTest
    ∅ isCompact_empty (by simp) 0 (by norm_num)
  obtain ⟨Cforce, hCforce, hforceEstimate⟩ :=
    hforceError.2 χ hχ K hK Subset.rfl (max 0 Bρ) (le_max_left _ _)
  have hULoc : LocallyLipschitzOn
      (GKEK.projQ (Set.univ : Set (GKEK.Phase d))) U := by
    exact hUlip.locallyLipschitzOn
  have hρBound : ∀ x ∈ K, GKEK.gibbsDensity U ε x ≤ max 0 Bρ := by
    intro x hx
    have hn := hBρ x hx
    rw [Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans (hn.trans (le_max_right _ _))
  have hforceLimit : Tendsto forceIntegral l (𝓝 0) := by
    let Benergy := (hGenergyBound K hK).choose
    let Menergy := max 0 Benergy
    let Dforce := Cforce * (B + 1 + Real.sqrt Menergy)
    have hMenergy : 0 ≤ Menergy := le_max_left _ _
    have hDforce : 0 ≤ Dforce := by
      dsimp [Dforce]
      positivity
    have hforceBound : ∀ᶠ δ in l,
        |forceIntegral δ| ≤ Dforce * (eLpNorm (F δ) 2 μK).toReal := by
      filter_upwards [self_mem_nhdsWithin, hδlt, hcloseUniform] with δ hδ hδlt' hclose
      have hδpos : 0 < δ := hδ
      have hmollifiedSmooth' := hmollifiedCont δ hδpos
      have hGδ' : ∀ x, Gδ δ x =
          GKEK.gradP (fun z => mollified δ z.2) (0, x) := by
        intro x
        rw [hGδ δ hδpos x]
        simp [mollified, hδpos]
      have hweakδ :=
        GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit_smoothHasWeakMomentumGradient
        (mollified δ) (by
          simpa [mollified, hδpos] using
            (GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit_mollifySmooth
              φ₀ hφ₀ u hcontinuous ⟨δ, hδpos⟩))
        (Gδ δ) hGδ'
      have hlocmollified : GKEK.LocallyMemLpOn volume Set.univ (mollified δ) :=
        hweakδ.2.2.1
      have hfiniteK : IsFiniteMeasure μK := ⟨by
        simpa [μK] using hK.measure_lt_top⟩
      have haBoundAE : ∀ᵐ x ∂μK, ‖mollified δ x‖ ≤ B + 1 := by
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        have hdiff := hclose x hx
        have htri : |mollified δ x| ≤ |mollified δ x - u x| + |u x| := by
          calc
            |mollified δ x| = |(mollified δ x - u x) + u x| := by congr 1; ring
            _ ≤ |mollified δ x - u x| + |u x| := abs_add_le _ _
        have hbound := huB x
        rw [Real.norm_eq_abs]
        linarith
      have hmollifiedMemTop : MemLp (mollified δ) ⊤ μK :=
        MemLp.of_bound
          (hmollifiedSmooth'.aestronglyMeasurable.restrict) (B + 1) haBoundAE
      have hGδMem : MemLp (Gδ δ) 2 μK := hGδmem δ hδpos
      rcases hforceEstimate U Set.univ isOpen_univ (subset_univ K) hULoc
          φ₀ hφ₀ ⟨δ, hδpos⟩ (by intro x hx; exact subset_univ _)
          (mollified δ) (Gδ δ) u hGweak.2.2.1 hρBound
          hmollifiedMemTop hweakδ hGδMem with
        ⟨_hFMem, _hdivMem, _hFsmooth, Q, _hQweak, hQeq, _hQmem,
          _hpair, hQestimate, _habsorb⟩
      have hGenergy : ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume ≤ Benergy :=
        (hGenergyBound K hK).choose_spec δ hδpos hδlt'
      let gLp : GKEK.Phase d →₂[μK] GKEK.Pos d := hGδMem.toLp (Gδ δ)
      have hGnormSq : ∫ x in K, ‖Gδ δ x‖ ^ 2 ∂volume = ‖gLp‖ ^ 2 := by
        simpa [gLp, μK] using kineticLocalizedEnergy_integralSq_eq_LpNormSq hGδMem
      have hGnormEq : (eLpNorm (Gδ δ) 2 μK).toReal = ‖gLp‖ := by
        rw [Lp.norm_def]
        apply congrArg ENNReal.toReal
        exact eLpNorm_congr_ae (hGδMem.coeFn_toLp).symm
      have hGnormBound : (eLpNorm (Gδ δ) 2 μK).toReal ≤ Real.sqrt Menergy := by
        rw [hGnormEq]
        have hsqrt : (Real.sqrt Menergy) ^ 2 = Menergy := Real.sq_sqrt hMenergy
        have hleM : ‖gLp‖ ^ 2 ≤ Menergy := by
          rw [← hGnormSq]
          exact hGenergy.trans (le_max_right _ _)
        nlinarith [hsqrt, sq_nonneg (‖gLp‖ - Real.sqrt Menergy), norm_nonneg gLp,
          Real.sqrt_nonneg Menergy]
      have hAnormBound : (eLpNorm (mollified δ) ⊤ μK).toReal ≤ B + 1 := by
        have htop : eLpNorm (mollified δ) ⊤ μK ≤ ENNReal.ofReal (B + 1) := by
          rw [eLpNorm_exponent_top hmollifiedMemTop.aestronglyMeasurable]
          exact eLpNormEssSup_le_of_ae_bound haBoundAE
        have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top htop
        rw [ENNReal.toReal_ofReal] at hreal
        · exact hreal
        · linarith [hB0]
      have hforceRaw := hQestimate
      have hFfamily :
          (fun x => GKEK.Internal.Cauchy.forceCommutator U φ₀ ⟨δ, hδpos⟩
            (fun z => u z.2) 0 x) = F δ := by
        funext x
        exact (hFidentity δ hδpos x).symm
      rw [hFfamily] at hforceRaw
      have hforceLpEstimate :
          |∫ x in K, inner ℝ (F δ x) (Q x) ∂volume| ≤
            Cforce * (eLpNorm (F δ) 2 μK).toReal *
              ((eLpNorm (mollified δ) ⊤ μK).toReal +
                (eLpNorm (Gδ δ) 2 μK).toReal) := by
        simpa [μK] using hforceRaw
      have hfactor : (eLpNorm (mollified δ) ⊤ μK).toReal +
          (eLpNorm (Gδ δ) 2 μK).toReal ≤ B + 1 + Real.sqrt Menergy :=
        add_le_add hAnormBound hGnormBound
      have hproductGrad (x : GKEK.Phase d) :
          GKEK.gradP (fun z => χ z.2 * mollified δ z.2 * ρ z.2) (0, x) =
            (χ x * ρ x) • Gδ δ x + (mollified δ x * ρ x) •
              GKEK.gradP (fun z => χ z.2) (0, x) -
              (ε⁻¹ * χ x * mollified δ x * ρ x) • x.p := by
        calc
          _ = (χ x * GKEK.gibbsDensity U ε x) •
                GKEK.gradP (fun z => mollified δ z.2) (0, x) +
              (mollified δ x * GKEK.gibbsDensity U ε x) •
                GKEK.gradP (fun z => χ z.2) (0, x) -
              (ε⁻¹ * χ x * mollified δ x * GKEK.gibbsDensity U ε x) • x.p :=
            kineticLocalizedEnergyCutoffProductGradient U ε hε χ (mollified δ)
              hχ.1 (by
                simpa [mollified, hδpos] using
                  (GKEK.Internal.Capacity.kineticEnergyStrongGradientLimit_mollifySmooth
                    φ₀ hφ₀ u hcontinuous ⟨δ, hδpos⟩)) x
          _ = (χ x * ρ x) • Gδ δ x + (mollified δ x * ρ x) •
                GKEK.gradP (fun z => χ z.2) (0, x) -
              (ε⁻¹ * χ x * mollified δ x * ρ x) • x.p := by
            rw [← hGδ' x]
      have hQeqAE : ∀ᵐ x ∂μK,
          GKEK.gradP (fun z => χ z.2 * mollified δ z.2 * ρ z.2) (0, x) = Q x := by
        filter_upwards [hQeq] with x hx
        rw [hproductGrad x, hx]
      let forceFun : GKEK.Phase d → ℝ := fun x => inner ℝ (F δ x)
        (GKEK.gradP (fun z => χ z.2 * mollified δ z.2 * ρ z.2) (0, x))
      have hforceSupport : tsupport forceFun ⊆ K := by
        apply closure_minimal
        · intro x hx
          by_contra hxK
          have hχzero : χ x = 0 :=
            image_eq_zero_of_notMem_tsupport (by simpa [K] using hxK)
          have hgradχzero := kineticLocalizedEnergy_gradP_zero_of_notMem_tsupport
            χ (by simpa [K] using hxK)
          have hgradzero : GKEK.gradP
              (fun z => χ z.2 * mollified δ z.2 * ρ z.2) (0, x) = 0 := by
            rw [hproductGrad x, hχzero, hgradχzero]
            simp
          exact hx (by simp [forceFun, hgradzero])
        · exact hK.isClosed
      have hforceIntegralEq : forceIntegral δ =
          ∫ x in K, inner ℝ (F δ x) (Q x) ∂volume := by
        calc
          forceIntegral δ = ∫ x, forceFun x ∂volume := by rfl
          _ = ∫ x in K, forceFun x ∂volume :=
            kineticLocalizedEnergy_integral_eq_setIntegral_of_tsupport_subset hforceSupport
          _ = ∫ x in K, inner ℝ (F δ x) (Q x) ∂volume := by
            apply integral_congr_ae
            filter_upwards [hQeqAE] with x hx
            simp [forceFun, hx]
      have hforceK : |forceIntegral δ| =
          |∫ x in K, inner ℝ (F δ x) (Q x) ∂volume| := congrArg abs hforceIntegralEq
      have hforceEstimate' := hforceLpEstimate
      rw [← hforceK] at hforceEstimate'
      calc
        |forceIntegral δ| ≤ Cforce * (eLpNorm (F δ) 2 μK).toReal *
            (B + 1 + Real.sqrt Menergy) := by
          exact le_trans hforceEstimate'
            (mul_le_mul_of_nonneg_left hfactor (by positivity))
        _ = Dforce * (eLpNorm (F δ) 2 μK).toReal := by
          dsimp [Dforce]
          ring
    have hFnormReal : Tendsto (fun δ => (eLpNorm (F δ) 2 μK).toReal) l (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hsmall K hK).2.1
    have hsmallBound : Tendsto
        (fun δ => Dforce * (eLpNorm (F δ) 2 μK).toReal) l (𝓝 0) := by
      simpa using hFnormReal.const_mul Dforce
    apply Metric.tendsto_nhds.2
    intro η hη
    have hη' := (tendsto_order.1 hsmallBound).2 η hη
    filter_upwards [hη', hforceBound] with δ hδ herr
    rw [Real.dist_eq]
    simpa using lt_of_le_of_lt herr hδ
  have hAdjointLimit :=
    GKEK.Internal.Capacity.kineticLocalizedEnergy_adjointLimit
      U hUlip γ ε hγ hε χ hχ mollified u hcontinuous.continuousOn
      (by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        exact (hmollifiedCont δ hδ).aestronglyMeasurable.restrict)
      hmollifiedUniform
  have hχcompact : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    exact hK
  have hsourceSplit (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀) :
      (∫ x, χ x * mollified δ x * (jordan δ x - C δ x)
          ∂GKEK.gibbs U ε) =
        (∫ x, χ x * mollified δ x * jordan δ x ∂GKEK.gibbs U ε) -
          (∫ x, χ x * mollified δ x * C δ x ∂GKEK.gibbs U ε) := by
    apply GKEK.Internal.Capacity.kineticLocalizedEnergy_splitSource
      U hUlip.continuous ε hε χ hχ.1.continuous.continuousOn hχcompact
      (mollified δ) (hmollifiedCont δ hδ).continuousOn (jordan δ) (C δ)
    · simpa [jordan] using (hJkernelContinuous δ hδ).continuousOn.integrableOn_compact hK
    · exact (hFloc δ hδ hδlt K hK).1
  have hgradientTargetEq :
      (∫ x, χ x * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε) =
        ∫ x in K, a x * ‖G x‖ ^ 2 ∂volume := by
    rw [kineticLocalizedEnergy_integralGibbsToVolume U ε hUlip]
    have hzero : (fun x => ρ x * (χ x * ‖G x‖ ^ 2)) =ᵐ[volume]
        K.indicator (fun x => ρ x * (χ x * ‖G x‖ ^ 2)) := by
      filter_upwards with x
      by_cases hx : x ∈ K
      · simp [hx]
      · have hχzero : χ x = 0 :=
          image_eq_zero_of_notMem_tsupport (by simpa [K] using hx)
        simp [hx, hχzero]
    rw [integral_congr_ae hzero, integral_indicator hK.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    simp only [a]
    ring
  have hquadraticLimit : Tendsto
      (fun δ => γ * ε * ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε)
      l (𝓝 (γ * ε * ∫ x, χ x * ‖G x‖ ^ 2 ∂GKEK.gibbs U ε)) := by
    simpa [hgradientTargetEq] using hquadLimit.const_mul (γ * ε)
  have hidentityForSmallδ (δ : ℝ) (hδ : 0 < δ) (hδlt : δ < δ₀) :
      γ * ε * ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε =
        (∫ x, χ x * mollified δ x * jordan δ x ∂GKEK.gibbs U ε) -
          (∫ x, χ x * mollified δ x * C δ x ∂GKEK.gibbs U ε) -
          forceIntegral δ +
          (1 / 2) * ∫ x, mollified δ x ^ 2 * operator x ∂GKEK.gibbs U ε := by
    have he := henergy χ hχ hχnonneg δ hδ hδlt
    have hgradientEq :
        (∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε) =
          ∫ x, χ x * ‖GKEK.gradP (fun z =>
            GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0, x)‖ ^ 2
            ∂GKEK.gibbs U ε := by
      apply integral_congr_ae
      filter_upwards with x
      rw [hGδ δ hδ x]
    have he' :
        γ * ε * ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε =
          (∫ x, χ x * mollified δ x * (jordan δ x - C δ x)
            ∂GKEK.gibbs U ε) -
            forceIntegral δ +
            (1 / 2) * ∫ x, mollified δ x ^ 2 * operator x
              ∂GKEK.gibbs U ε := by
      calc
        _ = γ * ε * ∫ x, χ x *
            ‖GKEK.gradP (fun z =>
              GKEK.Internal.Cauchy.phaseMollify φ₀ ⟨δ, hδ⟩ u z.2) (0, x)‖ ^ 2
            ∂GKEK.gibbs U ε := by rw [hgradientEq]
        _ = _ := by
          simpa [mollified, jordan, forceIntegral, operator, ρ, hδ,
            hφfixed δ hδ] using he
    rw [hsourceSplit δ hδ hδlt] at he'
    exact he'
  have hidentityEventually : ∀ᶠ δ in l,
      γ * ε * ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε =
        (∫ x, χ x * mollified δ x * jordan δ x ∂GKEK.gibbs U ε) -
          (∫ x, χ x * mollified δ x * C δ x ∂GKEK.gibbs U ε) -
          forceIntegral δ +
          (1 / 2) * ∫ x, mollified δ x ^ 2 * operator x ∂GKEK.gibbs U ε := by
    filter_upwards [self_mem_nhdsWithin, hδlt] with δ hδ hδlt
    exact hidentityForSmallδ δ hδ hδlt
  have hRhsLimit : Tendsto
      (fun δ =>
        (∫ x, χ x * mollified δ x * jordan δ x ∂GKEK.gibbs U ε) -
          (∫ x, χ x * mollified δ x * C δ x ∂GKEK.gibbs U ε) -
          forceIntegral δ +
          (1 / 2) * ∫ x, mollified δ x ^ 2 * operator x
            ∂GKEK.gibbs U ε)
      l (𝓝 (GKEK.signedRadonPairing σ (fun x => χ x * u x) +
        (1 / 2) * ∫ x, u x ^ 2 * operator x ∂GKEK.gibbs U ε)) := by
    have hbase := (hmeasureLimit.sub hcommLimit).sub hforceLimit
    have hadjHalf := hAdjointLimit.const_mul (1 / 2)
    simpa [operator] using hbase.add hadjHalf
  have hLhsLimit : Tendsto
      (fun δ => γ * ε * ∫ x, χ x * ‖Gδ δ x‖ ^ 2 ∂GKEK.gibbs U ε)
      l (𝓝 (GKEK.signedRadonPairing σ (fun x => χ x * u x) +
        (1 / 2) * ∫ x, u x ^ 2 * operator x ∂GKEK.gibbs U ε)) :=
    Filter.Tendsto.congr' (hidentityEventually.mono fun _ h => h.symm) hRhsLimit
  have hfinal := tendsto_nhds_unique hquadraticLimit hLhsLimit
  simpa [operator] using hfinal

end GKEK.Internal.Capacity

end
