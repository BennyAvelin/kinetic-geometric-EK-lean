/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cauchy.CaEqKineticCommutator
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity

import TauCeti.Analysis.Calculus.Gradient
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Local convergence of the force commutator
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open TopologicalSpace
open scoped ENNReal ContDiff Convolution

namespace GKEK.Internal.Cauchy

variable {d : ℕ}

private instance instKineticForceCommutatorPhaseContinuousSMul {d : ℕ} :
    ContinuousSMul ℝ (Phase d) where
  continuous_smul := by
    let e := WithLp.prodContinuousLinearEquiv 2 ℝ (Pos d) (Pos d)
    change Continuous (e.symm ∘ fun z : ℝ × Phase d => z.1 • e z.2)
    apply e.symm.continuous.comp
    exact continuous_smul.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))

private instance instKineticForceCommutatorVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (Phase d)) := by
  refine ⟨?_⟩
  change Measure.map Neg.neg (volume : Measure (Phase d)) = volume
  have hmap := Measure.map_addHaar_smul (volume : Measure (Phase d))
    (r := -1) (by norm_num)
  have hfun : (fun x : Phase d => (-1 : ℝ) • x) = Neg.neg := by
    funext x
    simp
  rw [← hfun, hmap]
  simp

private def kineticForceCommutator_linearDriftCLM (d : ℕ)
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) : Phase d →L[ℝ] Phase d :=
  let e : Phase d ≃ₗ[ℝ] Pos d × Pos d := WithLp.linearEquiv 2 ℝ (Pos d × Pos d)
  let s : (Pos d × Pos d) →L[ℝ] Pos d := ContinuousLinearMap.snd ℝ (Pos d) (Pos d)
  let first : (Pos d × Pos d) →L[ℝ] Pos d := match direction with
    | .forward => s
    | .adjoint => -s
  e.symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.prod first ((-γ) • s)).comp e.toContinuousLinearMap)

private theorem kineticForceCommutator_linearDriftCLM_apply (d : ℕ)
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (x : Phase d) :
    kineticForceCommutator_linearDriftCLM d direction γ x = linearDrift direction γ x := by
  cases direction <;> simp [kineticForceCommutator_linearDriftCLM, linearDrift,
    GKEK.Phase.p, GKEK.Phase.mk, WithLp.linearEquiv]

private theorem kineticForceCommutator_phaseFinrank (d : ℕ) :
    Module.finrank ℝ (Phase d) = 2 * d := by
  calc
    Module.finrank ℝ (Phase d) = Module.finrank ℝ (Pos d × Pos d) :=
      (WithLp.linearEquiv 2 ℝ (Pos d × Pos d)).finrank_eq
    _ = Module.finrank ℝ (Pos d) + Module.finrank ℝ (Pos d) := Module.finrank_prod
    _ = 2 * d := by simp [Pos, two_mul]

private theorem kineticForceCommutator_phaseMollifier_integral
    (ψ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (hψ : ∫ x, ψ x ∂volume = 1) :
    ∫ x, phaseMollifier ψ δ x ∂volume = 1 := by
  let a : ℝ := δ.1⁻¹
  have ha : a ≠ 0 := by simp [a, δ.2.ne']
  have hscale := Measure.integral_comp_smul (μ := (volume : Measure (Phase d))) ψ a
  have ha_pos : 0 < a := by simp [a, δ.2]
  have hp : 0 < a ^ (2 * d) := pow_pos ha_pos _
  rw [show (∫ x, phaseMollifier ψ δ x ∂volume) =
      a ^ (2 * d) * ∫ x, ψ (a • x) ∂volume by
        simp [phaseMollifier, a, ← integral_const_mul]]
  rw [hscale, kineticForceCommutator_phaseFinrank, hψ]
  rw [abs_of_pos (inv_pos.mpr hp)]
  simp only [smul_eq_mul]
  simp [mul_inv_cancel₀ (pow_ne_zero _ ha)]

private theorem kineticForceCommutator_phaseMollifier_tsupport_subset
    (ψ : Phase d → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hψ : tsupport ψ ⊆ Metric.closedBall 0 R)
    (δ : {δ : ℝ // 0 < δ}) :
    tsupport (phaseMollifier ψ δ) ⊆ Metric.closedBall 0 (R * δ.1) := by
  let a : ℝ := δ.1⁻¹
  change tsupport (fun x : Phase d => a ^ (2 * d) * ψ (a • x)) ⊆ _
  have hcomp : Continuous (fun x : Phase d => a • x) := by fun_prop
  have hpre : tsupport (fun x : Phase d => ψ (a • x)) ⊆
      (fun x : Phase d => a • x) ⁻¹' tsupport ψ :=
    tsupport_comp_subset_preimage ψ hcomp
  intro x hx
  have hax : a • x ∈ tsupport ψ := hpre
    (tsupport_smul_subset_right (fun _ : Phase d => a ^ (2 * d))
      (fun y => ψ (a • y)) hx)
  have hnorm : ‖a • x‖ ≤ R := by
    have h := Metric.mem_closedBall.mp (hψ hax)
    simpa only [dist_zero_right] using h
  have ha_pos : 0 < a := by simp [a, δ.2]
  have hnorm' : a * ‖x‖ ≤ R := by
    simpa [norm_smul, abs_of_pos ha_pos] using hnorm
  have hmul := mul_le_mul_of_nonneg_left hnorm' δ.2.le
  have hδa : δ.1 * a = 1 := by simp [a, δ.2.ne']
  have hxnorm : ‖x‖ ≤ R * δ.1 := by
    nlinarith [hmul, mul_nonneg hR δ.2.le]
  exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hxnorm)

private theorem kineticForceCommutator_kernelProfile
    (γ : ℝ) (φ : Phase d → ℝ)
    (hφ : IsPhaseMollifier φ) (direction : GKEK.KineticOperatorDirection)
    (hmean : ∫ x, commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ x ∂volume = 0)
    (hsupport : tsupport (commutatorKernel direction γ φ ⟨1, zero_lt_one⟩) ⊆
      Metric.closedBall 0 1) :
    ∃ ψ ψ₀ : Phase d → ℝ, ∃ A : ℝ, 0 < A ∧ ContDiff ℝ ∞ ψ ∧
      (∀ x, 0 ≤ ψ x) ∧ (∫ x, ψ x ∂volume = 1) ∧
      tsupport ψ ⊆ Metric.closedBall 0 2 ∧
      ContDiff ℝ ∞ ψ₀ ∧ (∀ x, 0 ≤ ψ₀ x) ∧ (∫ x, ψ₀ x ∂volume = 1) ∧
      tsupport ψ₀ ⊆ Metric.closedBall 0 2 ∧
      (∀ δ : {δ : ℝ // 0 < δ}, ∀ x,
        commutatorKernel direction γ φ δ x =
          A * (phaseMollifier ψ δ x - phaseMollifier ψ₀ δ x)) := by
  classical
  let β : ContDiffBump (0 : Phase d) := ⟨1, 2, by norm_num, by norm_num⟩
  let ψ₀ : Phase d → ℝ := β.normed volume
  let k : Phase d → ℝ := commutatorKernel direction γ φ ⟨1, zero_lt_one⟩
  have hφone : phaseMollifier φ ⟨1, zero_lt_one⟩ = φ := by
    funext x
    simp [phaseMollifier]
  have hφsmooth : ContDiff ℝ ∞ φ := hφ.1.1
  have hkdiff : ContDiff ℝ ∞ k := by
    have hgrad : ContDiff ℝ ∞ (gradient φ) := hφsmooth.gradient_right (m := ∞) (by simp)
    have hdf : ContDiff ℝ ∞ (fun x : Phase d => fderiv ℝ φ x) :=
      hφsmooth.fderiv_right (m := ∞) (by simp)
    have hdrift : ContDiff ℝ ∞ (linearDrift direction γ : Phase d → Phase d) := by
      have heq : (linearDrift direction γ : Phase d → Phase d) =
          kineticForceCommutator_linearDriftCLM d direction γ := by
        funext x
        exact (kineticForceCommutator_linearDriftCLM_apply d direction γ x).symm
      rw [heq]
      exact (kineticForceCommutator_linearDriftCLM d direction γ).contDiff
    have hkeq : k = fun x => fderiv ℝ φ x (linearDrift direction γ x) -
        γ * (d : ℝ) * φ x := by
      funext x
      simp [k, commutatorKernel, linearDriftDerivative, hφone,
        inner_gradient_right]
    rw [hkeq]
    fun_prop
  have hkcompact : HasCompactSupport k := by
    apply (ProperSpace.isCompact_closedBall (0 : Phase d) 1).of_isClosed_subset
      (isClosed_tsupport k)
    exact hsupport
  have hkcont : Continuous k := hkdiff.continuous
  obtain ⟨M₀, hM₀⟩ := hkcont.bounded_above_of_compact_support hkcompact
  let M : ℝ := max 0 M₀
  have hM : 0 ≤ M := le_max_left _ _
  have hkbound (x : Phase d) : |k x| ≤ M := by
    have h := hM₀ x
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)
  have hβmass : 0 < ∫ x, β x ∂volume := β.integral_pos
  have hψsmooth : ContDiff ℝ ∞ ψ₀ := by
    exact β.contDiff_normed
  have hψnonneg (x : Phase d) : 0 ≤ ψ₀ x := β.nonneg_normed x
  have hψmass : ∫ x, ψ₀ x ∂volume = 1 := β.integral_normed
  have hψsupport : tsupport ψ₀ ⊆ Metric.closedBall 0 2 := by
    rw [β.tsupport_normed_eq]
  have hψconst (x : Phase d) (hx : x ∈ Metric.closedBall 0 1) : ψ₀ x = ψ₀ 0 := by
    have hxβ : x ∈ Metric.closedBall (0 : Phase d) β.rIn := by
      simpa [β] using hx
    have h0β : (0 : Phase d) ∈ Metric.closedBall 0 β.rIn := by simp [β]
    simp [ψ₀, ContDiffBump.normed_def, β.one_of_mem_closedBall hxβ,
      β.one_of_mem_closedBall h0β]
  have hψ0 : 0 < ψ₀ 0 := by
    have hβzero : β 0 = 1 := β.one_of_mem_closedBall (by simp [β])
    rw [show ψ₀ 0 = β 0 / ∫ x, β x ∂volume by rfl, hβzero]
    exact one_div_pos.mpr hβmass
  let A : ℝ := 2 * M / ψ₀ 0 + 1
  have hA : 0 < A := by dsimp [A]; positivity
  have hAψ : 2 * M ≤ A * ψ₀ 0 := by
    calc
      2 * M ≤ 2 * M + ψ₀ 0 := le_add_of_nonneg_right hψ0.le
      _ = A * ψ₀ 0 := by
        dsimp [A]
        field_simp [hψ0.ne']
  have hMdiv : M / A ≤ ψ₀ 0 := by
    rw [div_le_iff₀ hA]
    nlinarith [hAψ]
  let ψ : Phase d → ℝ := fun x => ψ₀ x + A⁻¹ • k x
  have hψsmooth' : ContDiff ℝ ∞ ψ := by
    exact hψsmooth.add (ContDiff.const_smul A⁻¹ hkdiff)
  have hψnonneg' (x : Phase d) : 0 ≤ ψ x := by
    by_cases hx : x ∈ tsupport k
    · have hx1 : x ∈ Metric.closedBall 0 1 := hsupport hx
      change 0 ≤ ψ₀ x + A⁻¹ * k x
      rw [hψconst x hx1]
      have hklo : -M ≤ k x := (abs_le.mp (hkbound x)).1
      have hmul := mul_le_mul_of_nonneg_right hklo (inv_nonneg.mpr hA.le)
      have hlow : -(M / A) ≤ A⁻¹ * k x := by
        simpa [div_eq_mul_inv, mul_comm, neg_mul] using hmul
      nlinarith [hMdiv]
    · have hkx : k x = 0 := by
        exact (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simp [ψ, hkx, hψnonneg]
  have hψmass' : ∫ x, ψ x ∂volume = 1 := by
    have hψi : Integrable ψ₀ volume := β.integrable.div_const _
    have hki : Integrable k volume := hkcont.integrable_of_hasCompactSupport hkcompact
    calc
      ∫ x, ψ x ∂volume = ∫ x, ψ₀ x ∂volume + ∫ x, A⁻¹ • k x ∂volume :=
        integral_add hψi (by
          change Integrable (fun x => A⁻¹ * k x) volume
          exact hki.const_mul A⁻¹)
      _ = 1 := by
        rw [hψmass, integral_smul, hmean]
        simp
  have hψsupport' : tsupport ψ ⊆ Metric.closedBall 0 2 := by
    change closure (Function.support ψ) ⊆ Metric.closedBall 0 2
    apply closure_minimal _ (Metric.isClosed_closedBall)
    intro x hx
    by_contra hx2
    have hψ₀x : ψ₀ x = 0 := by
      have hx' : x ∉ tsupport ψ₀ := fun h => hx2 (hψsupport h)
      exact (notMem_tsupport_iff_eventuallyEq.mp hx').eq_of_nhds
    have hkx : k x = 0 := by
      have hx' : x ∉ tsupport k := by
        intro h
        have hx1 := hsupport h
        have hxnorm : ‖x‖ ≤ 1 := by simpa using (Metric.mem_closedBall.mp hx1)
        have hxnorm2 : ‖x‖ ≤ 2 := by linarith
        exact hx2 (Metric.mem_closedBall.mpr (by simpa using hxnorm2))
      exact (notMem_tsupport_iff_eventuallyEq.mp hx').eq_of_nhds
    have hψx : ψ x = 0 := by simp [ψ, hψ₀x, hkx]
    exact (Function.mem_support.mp hx) hψx
  have hscale : ∀ δ : {δ : ℝ // 0 < δ}, ∀ x,
      commutatorKernel direction γ φ δ x =
        A * (phaseMollifier ψ δ x - phaseMollifier ψ₀ δ x) := by
    intro δ x
    rw [commutatorKernel_scale direction γ φ hφ δ x]
    simp only [phaseMollifier]
    rw [show ψ ((δ.1⁻¹) • x) = ψ₀ ((δ.1⁻¹) • x) +
      A⁻¹ * commutatorKernel direction γ φ ⟨1, zero_lt_one⟩ ((δ.1⁻¹) • x) by rfl]
    field_simp [hA.ne']
    ring
  exact ⟨ψ, ψ₀, A, hA, hψsmooth', hψnonneg', hψmass', hψsupport',
    hψsmooth, hψnonneg, hψmass, hψsupport, hscale⟩

private theorem kineticForceCommutator_scaledProfileSmooth
    (ψ : Phase d → ℝ) (hψ : ContDiff ℝ ∞ ψ) (δ : {δ : ℝ // 0 < δ}) :
    ContDiff ℝ ∞ (phaseMollifier ψ δ) := by
  have hψ' : ContDiff ℝ (⊤ : ℕ∞) ψ := hψ
  change ContDiff ℝ (⊤ : ℕ∞)
    (fun x : Phase d => (δ.1⁻¹) ^ (2 * d) * ψ ((δ.1⁻¹) • x))
  fun_prop

private theorem kineticForceCommutator_localConvolutionAlongScales
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Ω : Opens (ℝ × Phase d)) (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (ℝ × Phase d))) (f : ℝ × Phase d → F)
    (hLoc : ∀ K' : Set (ℝ × Phase d), IsCompact K' →
      K' ⊆ (Ω : Set (ℝ × Phase d)) →
        MemLp f 2 (volume.restrict K'))
    (ψ : Phase d → ℝ) (hψsmooth : ContDiff ℝ ∞ ψ)
    (hψnonneg : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂volume = 1)
    (hψsupport : tsupport ψ ⊆ Metric.closedBall 0 2)
    (δ : ℕ → {δ : ℝ // 0 < δ}) (hδ : Tendsto (fun n => (δ n).1) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm
      (fun z => (∫ x, phaseMollifier ψ (δ n) x • f (z.1, z.2 - x) ∂volume) - f z)
      2 (volume.restrict K)) atTop (𝓝 0) := by
  have hradius : Tendsto (fun n : ℕ => 2 * (δ n).1) atTop (𝓝 0) := by
    simpa [mul_comm] using hδ.mul_const (2 : ℝ)
  have hcont (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (phaseMollifier ψ (δ n)) := by
    have hψsmooth' : ContDiff ℝ (⊤ : ℕ∞) ψ := hψsmooth
    change ContDiff ℝ (⊤ : ℕ∞)
      (fun x : Phase d => ((δ n).1⁻¹) ^ (2 * d) * ψ (((δ n).1⁻¹) • x))
    fun_prop
  have hnonneg (n : ℕ) (x : Phase d) : 0 ≤ phaseMollifier ψ (δ n) x := by
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr (δ n).2.le) _)
      (hψnonneg _)
  have hint (n : ℕ) : ∫ x, phaseMollifier ψ (δ n) x ∂volume = 1 :=
    kineticForceCommutator_phaseMollifier_integral ψ (δ n) hψmass
  have hsupport (n : ℕ) : tsupport (phaseMollifier ψ (δ n)) ⊆
      {x : Phase d | ‖x‖ ≤ 2 * (δ n).1} := by
    intro x hx
    have hx' := kineticForceCommutator_phaseMollifier_tsupport_subset ψ 2
      (by norm_num) hψsupport (δ n) hx
    simpa [Metric.mem_closedBall, dist_zero_right] using hx'
  exact GKEK.Internal.Std.approximateIdentity_localConvolutionLp
    (p := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)
    Ω K hK hKΩ f hLoc (fun n => phaseMollifier ψ (δ n))
    (fun n => 2 * (δ n).1) hcont hnonneg hint hsupport
    (fun n => mul_pos (by norm_num) (δ n).2) hradius

private theorem kineticForceCommutator_localConvolutionSmall
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (Ω : Opens (ℝ × Phase d)) (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKΩ : K ⊆ (Ω : Set (ℝ × Phase d))) (f : ℝ × Phase d → F)
    (hLoc : ∀ K' : Set (ℝ × Phase d), IsCompact K' →
      K' ⊆ (Ω : Set (ℝ × Phase d)) →
        MemLp f 2 (volume.restrict K'))
    (ψ : Phase d → ℝ) (hψsmooth : ContDiff ℝ ∞ ψ)
    (hψnonneg : ∀ x, 0 ≤ ψ x) (hψmass : ∫ x, ψ x ∂volume = 1)
    (hψsupport : tsupport ψ ⊆ Metric.closedBall 0 2)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
      eLpNorm
        (fun z => (∫ x, phaseMollifier ψ δ x • f (z.1, z.2 - x) ∂volume) - f z)
        2 (volume.restrict K) < η := by
  let E : {δ : ℝ // 0 < δ} → ℝ≥0∞ := fun δ => eLpNorm
    (fun z => (∫ x, phaseMollifier ψ δ x • f (z.1, z.2 - x) ∂volume) - f z)
    2 (volume.restrict K)
  by_contra hno
  have hbad (r : ℝ) (hr : 0 < r) :
      ∃ δ : {δ : ℝ // 0 < δ}, δ.1 < r ∧ η ≤ E δ := by
    by_contra hn
    have hsmall : ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < r → E δ < η := by
      intro δ hδ
      exact lt_of_not_ge (fun hle => hn ⟨δ, hδ, hle⟩)
    exact hno ⟨r, hr, hsmall⟩
  let δseq (n : ℕ) : {δ : ℝ // 0 < δ} :=
    Classical.choose (hbad (1 / (n + 1 : ℝ)) (by positivity))
  have hδseq (n : ℕ) :=
    Classical.choose_spec (hbad (1 / (n + 1 : ℝ)) (by positivity))
  have hδlim : Tendsto (fun n => (δseq n).1) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ ?_
    · exact Filter.Eventually.of_forall fun n => (δseq n).2.le
    · exact Filter.Eventually.of_forall fun n => (hδseq n).1.le
  have hconv := kineticForceCommutator_localConvolutionAlongScales Ω K hK hKΩ f
    hLoc ψ hψsmooth hψnonneg hψmass hψsupport δseq hδlim
  have hconvSmall : ∀ᶠ n in atTop, E (δseq n) < η :=
    hconv.eventually (gt_mem_nhds hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hconvSmall
  exact False.elim ((not_lt_of_ge (hδseq N).2) (hN N le_rfl))

private theorem kineticForceCommutator_compactCollar
    {I : Set ℝ} {D : Set (Phase d)} (hD : IsOpen D)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKD : K ⊆ I ×ˢ D) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      K ⊆ I ×ˢ phaseδInterior D δ := by
  let Kx : Set (Phase d) := Prod.snd '' K
  have hKx : IsCompact Kx := hK.image continuous_snd
  have hKxD : Kx ⊆ D := by
    rintro x ⟨z, hz, rfl⟩
    exact (hKD hz).2
  obtain ⟨r, hr, hrD⟩ := hKx.exists_cthickening_subset_open hD hKxD
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr z hz
  refine ⟨(hKD hz).1, ?_⟩
  change Metric.closedBall z.2 δ ⊆ D
  intro y hy
  have hzKx : z.2 ∈ Kx := ⟨z, hz, rfl⟩
  exact hrD (Metric.cthickening_mono hδr.le Kx
    ((Metric.closedBall_subset_cthickening hzKx δ) hy))

private theorem kineticForceCommutator_aeMemLpSlice
    {I : Set ℝ} {D : Set (Phase d)} {w : ℝ × Phase d → ℝ}
    (Kt : Set ℝ) (Kx : Set (Phase d)) (hKt : IsCompact Kt) (hKx : IsCompact Kx)
    (hsub : Kt ×ˢ Kx ⊆ I ×ˢ D)
    (hw : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w) :
    ∀ᵐ t ∂(volume.restrict Kt),
      MemLp (fun x => w (t, x)) 2 (volume.restrict Kx) := by
  let instKineticForceCommutatorKtFact :
      Fact (volume Kt < (∞ : ℝ≥0∞)) := ⟨hKt.measure_lt_top⟩
  let instKineticForceCommutatorKxFact :
      Fact (volume Kx < (∞ : ℝ≥0∞)) := ⟨hKx.measure_lt_top⟩
  have hmem := hw (Kt ×ˢ Kx) (hKt.prod hKx) hsub
  have hprod : MemLp w 2 ((volume.restrict Kt).prod (volume.restrict Kx)) := by
    rw [Measure.prod_restrict]
    exact hmem
  have hsquare : Integrable (fun z => w z ^ 2)
      ((volume.restrict Kt).prod (volume.restrict Kx)) := hprod.integrable_sq
  let instKineticForceCommutatorProductFinite :
      IsFiniteMeasure ((volume.restrict Kt).prod (volume.restrict Kx)) := inferInstance
  have h1 : Integrable w ((volume.restrict Kt).prod (volume.restrict Kx)) := by
    exact (memLp_one_iff_integrable.mp (hprod.mono_exponent (by norm_num)))
  filter_upwards [h1.prod_right_ae, hsquare.prod_right_ae] with t ht hs
  exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).2 hs

private theorem kineticForceCommutator_aeMemLpGlobalSlice
    {w : ℝ × Phase d → ℝ}
    (hw : MemLp w 2 (volume.prod volume))
    (hInt : Integrable w (volume.prod volume)) :
    ∀ᵐ t ∂volume, MemLp (fun x => w (t, x)) 2 volume := by
  have hsquare := hw.integrable_sq
  filter_upwards [hInt.prod_right_ae, hsquare.prod_right_ae] with t ht hs
  exact (memLp_two_iff_integrable_sq ht.aestronglyMeasurable).2 hs

private theorem kineticForceCommutator_phasePairMemThickening
    (K : Set (ℝ × Phase d)) (r : ℝ) (z : ℝ × Phase d) (hz : z ∈ K)
    (x : Phase d) (hdis : dist z.2 x ≤ r) :
    (z.1, x) ∈ Metric.cthickening r K := by
  apply Metric.closedBall_subset_cthickening hz r
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  have hdiff : (z.1, x) - z = ((0 : ℝ), x - z.2) := by ext <;> simp
  rw [hdiff]
  calc
    ‖((0 : ℝ), x - z.2)‖ = ‖x - z.2‖ := by simp
    _ = dist z.2 x := by
      rw [show x - z.2 = -(z.2 - x) by abel, norm_neg, dist_eq_norm]
    _ ≤ r := hdis

private theorem kineticForceCommutator_integrable_mul_supported
    {S : Set (Phase d)} (hScompact : IsCompact S)
    (f g : Phase d → ℝ) (hf : MemLp f 2 (volume.restrict S))
    (hg : Measurable g) (M : ℝ)
    (hgbound : ∀ x, ‖g x‖ ≤ M)
    (hgsupport : ∀ x, g x ≠ 0 → x ∈ S) :
    Integrable (fun x => f x * g x) volume := by
  let instKineticForceCommutatorFiniteMeasureFact :
      Fact (volume S < (∞ : ℝ≥0∞)) := ⟨hScompact.measure_lt_top⟩
  let instKineticForceCommutatorRestrictedFinite :
      IsFiniteMeasure (volume.restrict S) := inferInstance
  have hf1 : MemLp f 1 (volume.restrict S) := hf.mono_exponent (by norm_num)
  have hfint : Integrable f (volume.restrict S) := memLp_one_iff_integrable.mp hf1
  have hgmeas : AEStronglyMeasurable g (volume.restrict S) :=
    hg.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hprodmeas : AEStronglyMeasurable (fun x => f x * g x) (volume.restrict S) :=
    hfint.aestronglyMeasurable.mul hgmeas
  have hmajor : Integrable (fun x => M * ‖f x‖) (volume.restrict S) := by
    simpa [mul_comm] using hfint.norm.const_mul M
  have hprodRestr : Integrable (fun x => f x * g x) (volume.restrict S) := by
    apply hmajor.mono' hprodmeas
    filter_upwards [] with x
    calc
      ‖f x * g x‖ = ‖f x‖ * ‖g x‖ := norm_mul _ _
      _ ≤ ‖f x‖ * M := mul_le_mul_of_nonneg_left (hgbound x) (norm_nonneg _)
      _ = M * ‖f x‖ := mul_comm _ _
  have hindicator : Integrable (S.indicator (fun x => f x * g x)) volume :=
    (integrable_indicator_iff hScompact.measurableSet).2 hprodRestr
  have heq : (fun x => f x * g x) = S.indicator (fun x => f x * g x) := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · have hgx : g x = 0 := by
        by_contra hne
        exact hx (hgsupport x hne)
      simp [hx, hgx]
  rw [heq]
  exact hindicator

private theorem kineticForceCommutator_integrable_mul_translate
    {S : Set (Phase d)} (hScompact : IsCompact S)
    (f k : Phase d → ℝ) (hf : MemLp f 2 (volume.restrict S))
    (hkcont : Continuous k) (hkcompact : HasCompactSupport k)
    (x : Phase d) (hksupport : ∀ y, k (x - y) ≠ 0 → y ∈ S) :
    Integrable (fun y => f y * k (x-y)) volume := by
  obtain ⟨M₀, hM₀⟩ := hkcont.bounded_above_of_compact_support hkcompact
  let M : ℝ := max 0 M₀
  have hM (y : Phase d) : ‖k (x-y)‖ ≤ M := (hM₀ (x-y)).trans (le_max_right _ _)
  exact kineticForceCommutator_integrable_mul_supported hScompact f
    (fun y => k (x-y)) hf (hkcont.comp (continuous_const.sub continuous_id)).measurable
    M hM hksupport

private theorem kineticForceCommutator_translateSupport
    (Kx : Set (Phase d)) (x : Phase d) (hx : x ∈ Kx)
    (k : Phase d → ℝ) (R r : ℝ)
    (hksupport : tsupport k ⊆ Metric.closedBall 0 R) (hR : R < r) :
    ∀ y, k (x-y) ≠ 0 → y ∈ Metric.cthickening r Kx := by
  intro y hy
  have hxy : x-y ∈ tsupport k := subset_tsupport k (Function.mem_support.mpr hy)
  have hxy' : ‖x-y‖ ≤ R := by
    have h := Metric.mem_closedBall.mp (hksupport hxy)
    simpa only [dist_zero_right] using h
  have hdist : dist y x ≤ R := by
    rw [dist_eq_norm]
    calc
      ‖y-x‖ = ‖-(x-y)‖ := by congr 1; abel
      _ = ‖x-y‖ := norm_neg _
      _ ≤ R := hxy'
  have hyball : y ∈ Metric.closedBall x R := Metric.mem_closedBall.mpr hdist
  exact Metric.cthickening_mono hR.le Kx
    (Metric.closedBall_subset_cthickening hx R hyball)

private theorem kineticForceCommutator_integralConvolutionFlip
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (η : Phase d → ℝ) (f : ℝ × Phase d → F) (t : ℝ) (x : Phase d) :
    ∫ z, η z • f (t, x-z) ∂volume =
      ∫ y, η (x-y) • f (t, y) ∂volume := by
  rw [← integral_sub_left_eq_self (fun y => η (x-y) • f (t,y)) volume x]
  apply integral_congr_ae
  exact ae_of_all _ fun y => by simp

private def kineticForceCommutator_average {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (f : ℝ × Phase d → F) (z : ℝ × Phase d) : F :=
  ∫ y, phaseMollifier φ δ y • f (z.1, z.2-y) ∂volume

private theorem kineticForceCommutator_commutatorIntegral_profiles
    {S : Set (Phase d)} (hScompact : IsCompact S)
    (f : Phase d → ℝ) (hf : MemLp f 2 (volume.restrict S))
    (t : ℝ) (x : Phase d) (δ : {δ : ℝ // 0 < δ})
    (k ψ ψ₀ : Phase d → ℝ) (A : ℝ)
    (hkcont : Continuous k) (hkcompact : HasCompactSupport k)
    (hkSupportOn : ∀ y, k (x - y) ≠ 0 → y ∈ S)
    (hψcont : Continuous (phaseMollifier ψ δ))
    (hψcompact : HasCompactSupport (phaseMollifier ψ δ))
    (hψSupportOn : ∀ y, phaseMollifier ψ δ (x - y) ≠ 0 → y ∈ S)
    (hψ₀cont : Continuous (phaseMollifier ψ₀ δ))
    (hψ₀compact : HasCompactSupport (phaseMollifier ψ₀ δ))
    (hψ₀SupportOn : ∀ y, phaseMollifier ψ₀ δ (x - y) ≠ 0 → y ∈ S)
    (hmean : ∫ y, k y ∂volume = 0)
    (hdecomp : ∀ y, k y = A * (phaseMollifier ψ δ y - phaseMollifier ψ₀ δ y)) :
    ∫ y, (f y - f x) * k (x-y) ∂volume =
      A * ((kineticForceCommutator_average ψ δ (fun z => f z.2) (t,x) - f x) -
        (kineticForceCommutator_average ψ₀ δ (fun z => f z.2) (t,x) - f x)) := by
  let instKineticForceCommutatorSFiniteFact :
      Fact (volume S < (∞ : ℝ≥0∞)) := ⟨hScompact.measure_lt_top⟩
  let instKineticForceCommutatorSFinite :
      IsFiniteMeasure (volume.restrict S) := inferInstance
  have hconst : MemLp (fun _ : Phase d => f x) 2 (volume.restrict S) := memLp_const _
  have hfk := kineticForceCommutator_integrable_mul_translate hScompact f k hf
    hkcont hkcompact x hkSupportOn
  have hconstk := kineticForceCommutator_integrable_mul_translate hScompact
    (fun _ : Phase d => f x) k hconst hkcont hkcompact x hkSupportOn
  have hfψ := kineticForceCommutator_integrable_mul_translate hScompact f
    (phaseMollifier ψ δ) hf hψcont hψcompact x hψSupportOn
  have hfψ₀ := kineticForceCommutator_integrable_mul_translate hScompact f
    (phaseMollifier ψ₀ δ) hf hψ₀cont hψ₀compact x hψ₀SupportOn
  have hshiftMean : ∫ y, k (x-y) ∂volume = 0 := by
    have hflip := kineticForceCommutator_integralConvolutionFlip
      (η := k) (f := fun _ : ℝ × Phase d => (1 : ℝ)) 0 x
    simpa [smul_eq_mul] using hflip.symm.trans (by simpa using hmean)
  have hcommSub :
      (∫ y, (f y - f x) * k (x-y) ∂volume) =
        (∫ y, f y * k (x-y) ∂volume) - (∫ y, f x * k (x-y) ∂volume) := by
    calc
      _ = ∫ y, (f y * k (x-y) - f x * k (x-y)) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by ring
      _ = _ := integral_sub hfk hconstk
  have hcomm :
      (∫ y, (f y - f x) * k (x-y) ∂volume) =
        ∫ y, f y * k (x-y) ∂volume := by
    rw [hcommSub, integral_const_mul, hshiftMean, mul_zero, sub_zero]
  have hkernelInt :
      (∫ y, f y * k (x-y) ∂volume) =
        A * ((∫ y, f y * phaseMollifier ψ δ (x-y) ∂volume) -
          (∫ y, f y * phaseMollifier ψ₀ δ (x-y) ∂volume)) := by
    calc
      _ = ∫ y, A * (f y * phaseMollifier ψ δ (x-y) -
            f y * phaseMollifier ψ₀ δ (x-y)) ∂volume := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          change f y * k (x-y) = A *
            (f y * phaseMollifier ψ δ (x-y) - f y * phaseMollifier ψ₀ δ (x-y))
          rw [hdecomp (x-y)]
          ring
      _ = A * (∫ y, f y * phaseMollifier ψ δ (x-y) ∂volume -
            ∫ y, f y * phaseMollifier ψ₀ δ (x-y) ∂volume) := by
        rw [integral_const_mul, integral_sub hfψ hfψ₀]
      _ = _ := by ring
  have hflipψ := kineticForceCommutator_integralConvolutionFlip
    (η := phaseMollifier ψ δ) (f := fun z => f z.2) t x
  have hflipψ₀ := kineticForceCommutator_integralConvolutionFlip
    (η := phaseMollifier ψ₀ δ) (f := fun z => f z.2) t x
  have havgψ :
      (∫ y, f y * phaseMollifier ψ δ (x-y) ∂volume) =
        kineticForceCommutator_average ψ δ (fun z => f z.2) (t,x) := by
    simpa [kineticForceCommutator_average, smul_eq_mul, mul_comm] using hflipψ.symm
  have havgψ₀ :
      (∫ y, f y * phaseMollifier ψ₀ δ (x-y) ∂volume) =
        kineticForceCommutator_average ψ₀ δ (fun z => f z.2) (t,x) := by
    simpa [kineticForceCommutator_average, smul_eq_mul, mul_comm] using hflipψ₀.symm
  rw [hcomm, hkernelInt, havgψ, havgψ₀]
  ring

private theorem kineticForceCommutator_phaseProjectionOpen
    (Ω : Set (ℝ × Phase d)) (hΩ : IsOpen Ω) :
    IsOpen (GKEK.projQ (Prod.snd '' Ω)) := by
  have hphase : IsOpen (Prod.snd '' Ω) := isOpenMap_snd _ hΩ
  have hq : IsOpenMap (GKEK.Phase.q : Phase d → Pos d) := by
    change IsOpenMap ((Prod.fst : Pos d × Pos d → Pos d) ∘ WithLp.ofLp)
    exact isOpenMap_fst.comp (WithLp.homeomorphProd 2 (Pos d) (Pos d)).isOpenMap
  exact hq _ hphase

private theorem kineticForceCommutator_gradientBoundOn
    (U : Pos d → ℝ) (V : Set (Pos d)) (hV : IsOpen V)
    (hLip : LocallyLipschitzOn V U)
    (K : Set (Pos d)) (hK : IsCompact K) (hKV : K ⊆ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K, ‖gradient U q‖ ≤ C := by
  classical
  obtain ⟨r, hr, hrV⟩ := hK.exists_cthickening_subset_open hV hKV
  let K₀ : Set (Pos d) := Metric.cthickening r K
  have hK₀ : IsCompact K₀ := hK.cthickening
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK₀
    (hLip.mono hrV)
  refine ⟨(L : ℝ), L.2, ?_⟩
  intro q hq
  have hqInterior : q ∈ interior K₀ := by
    apply Metric.thickening_subset_interior_cthickening
    apply Metric.mem_thickening_iff.mpr
    exact ⟨q, hq, by simpa using hr⟩
  have hLInterior : LipschitzOnWith L U (interior K₀) := hL.mono interior_subset
  have hderiv := norm_fderiv_le_of_lipschitzOn ℝ
    (isOpen_interior.mem_nhds hqInterior) hLInterior
  calc
    ‖gradient U q‖ = ‖fderiv ℝ U q‖ := by
      rw [gradient]
      exact (InnerProductSpace.toDual ℝ (Pos d)).symm.norm_map _
    _ ≤ L := hderiv

private theorem kineticForceCommutator_measurableGradient (U : Pos d → ℝ) :
    Measurable (gradient U) := by
  change Measurable (fun q => (InnerProductSpace.toDual ℝ (Pos d)).symm
    (fderiv ℝ U q))
  exact (InnerProductSpace.toDual ℝ (Pos d)).symm.continuous.measurable.comp
    (measurable_fderiv ℝ U)

private theorem kineticForceCommutator_productLocallyMemLp
    (U : Pos d → ℝ) (V : Set (Pos d)) (hV : IsOpen V)
    (hLip : LocallyLipschitzOn V U)
    {Ω : Set (ℝ × Phase d)}
    (hproj : GKEK.projQ (Prod.snd '' Ω) ⊆ V)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) Ω w) :
    LocallyMemLpOn (volume.prod volume) Ω
      (fun z => w z • gradient U z.2.q) := by
  intro K hK hKD
  have hwK := hw K hK hKD
  let Q : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hQcompact : IsCompact Q := by
    exact (hK.image continuous_snd).image
      (continuous_fst.comp (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d)))
  have hQV : Q ⊆ V := by
    rintro q ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hz, rfl⟩
    exact hproj ⟨z.2, ⟨z, hKD hz, rfl⟩, rfl⟩
  obtain ⟨C, hC, hgradbound⟩ :=
    kineticForceCommutator_gradientBoundOn U V hV hLip Q hQcompact hQV
  have hqPhase : Continuous (Phase.q : Phase d → Pos d) := by
    change Continuous (Prod.fst ∘ WithLp.ofLp)
    exact continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))
  have hqcont : Continuous (fun z : ℝ × Phase d => z.2.q) := by
    exact hqPhase.comp continuous_snd
  have hgradMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    (kineticForceCommutator_measurableGradient U).comp hqcont.measurable
  have hgradAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => gradient U z.2.q)
      (volume.restrict K) :=
    hgradMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hprodAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => w z • gradient U z.2.q)
      (volume.restrict K) := hwK.aestronglyMeasurable.smul hgradAEM
  refine hwK.of_le_mul (c := C) hprodAEM ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
  have hq : z.2.q ∈ Q := ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  calc
    ‖w z • gradient U z.2.q‖ = ‖w z‖ * ‖gradient U z.2.q‖ := norm_smul _ _
    _ ≤ C * ‖w z‖ := by
      calc
        ‖w z‖ * ‖gradient U z.2.q‖ ≤ ‖w z‖ * C :=
          mul_le_mul_of_nonneg_left (hgradbound z.2.q hq) (norm_nonneg _)
        _ = C * ‖w z‖ := mul_comm _ _

private theorem kineticForceCommutator_forceSplit
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (w : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) :
    forceCommutator U φ δ w t x =
      (spacetimePhaseMollify φ δ w t x - w (t, x)) • gradient U x.q +
        (w (t, x) • gradient U x.q -
          ∫ y, (w (t, y) * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) := by
  unfold forceCommutator spacetimePhaseMollify
  rw [sub_smul]
  abel

private theorem kineticForceCommutator_average_eq_spacetimePhaseMollify
    (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (w : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) :
    kineticForceCommutator_average φ δ w (t, x) =
      spacetimePhaseMollify φ δ w t x := by
  have hflip := kineticForceCommutator_integralConvolutionFlip
    (η := phaseMollifier φ δ) (f := w) t x
  simpa [kineticForceCommutator_average, spacetimePhaseMollify, phaseMollify,
    smul_eq_mul, mul_comm] using hflip

private theorem kineticForceCommutator_forceIntegral_eq_average
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (δ : {δ : ℝ // 0 < δ})
    (w : ℝ × Phase d → ℝ) (t : ℝ) (x : Phase d) :
    (∫ y, (w (t, y) * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) =
      kineticForceCommutator_average φ δ
        (fun z => w z • gradient U z.2.q) (t, x) := by
  have hflip := kineticForceCommutator_integralConvolutionFlip
    (η := phaseMollifier φ δ)
    (f := fun z => w z • gradient U z.2.q) t x
  calc
    (∫ y, (w (t, y) * phaseMollifier φ δ (x-y)) • gradient U y.q ∂volume) =
        ∫ y, phaseMollifier φ δ (x-y) •
          (w (t, y) • gradient U y.q) ∂volume := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [smul_smul]
        congr 1
        ring
    _ = kineticForceCommutator_average φ δ
          (fun z => w z • gradient U z.2.q) (t, x) := by
      simpa [kineticForceCommutator_average] using hflip.symm

private theorem kineticForceCommutator_aestronglyMeasurable_of_eLpNorm_lt_top
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {f : α → F} {μ : Measure α} {p : ℝ≥0∞}
    (hf : eLpNorm f p μ < (∞ : ℝ≥0∞)) : AEStronglyMeasurable f μ := by
  by_contra hnot
  rw [eLpNorm_of_not_aestronglyMeasurable hnot] at hf
  exact (lt_irrefl (∞ : ℝ≥0∞)) hf

private theorem kineticForceCommutator_smallTolerance
    (η : ℝ≥0∞) (hη : 0 < η) (c : ℝ) (hc : 0 ≤ c) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ ε < (∞ : ℝ≥0∞) ∧
      ENNReal.ofReal c * ε + ε < η := by
  let ηr : ℝ := if η = (∞ : ℝ≥0∞) then 1 else η.toReal
  have hηr : 0 < ηr := by
    by_cases htop : η = (∞ : ℝ≥0∞)
    · simp [ηr, htop]
    · have hpos := ENNReal.toReal_pos hη.ne' htop
      simpa [ηr, htop] using hpos
  have hηr_le : ENNReal.ofReal ηr ≤ η := by
    by_cases htop : η = (∞ : ℝ≥0∞)
    · simp [ηr, htop]
    · change ENNReal.ofReal (if η = (∞ : ℝ≥0∞) then 1 else η.toReal) ≤ η
      rw [ite_eq_right htop]
      exact ENNReal.ofReal_toReal_le
  let er : ℝ := ηr / (2 * (c + 1))
  have her : 0 < er := by dsimp [er]; positivity
  have hfactor : (c + 1) * er = ηr / 2 := by
    dsimp [er]
    field_simp
  have hreal : c * er + er < ηr := by
    calc
      c * er + er = (c + 1) * er := by ring
      _ = ηr / 2 := hfactor
      _ < ηr := by linarith
  refine ⟨ENNReal.ofReal er, ENNReal.ofReal_pos.mpr her,
    lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top, ?_⟩
  have hrewrite : ENNReal.ofReal c * ENNReal.ofReal er + ENNReal.ofReal er =
      ENNReal.ofReal (c * er + er) := by
    rw [← ENNReal.ofReal_mul hc,
      ← ENNReal.ofReal_add (mul_nonneg hc her.le) her.le]
  rw [hrewrite]
  exact (ENNReal.ofReal_lt_ofReal_iff hηr).2 hreal |>.trans_le hηr_le

private theorem kineticForceCommutator_forceELpBound
    (U : Pos d → ℝ) (δ : {δ : ℝ // 0 < δ}) (φ : Phase d → ℝ)
    (w : ℝ × Phase d → ℝ) (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (C : ℝ) (hC : 0 ≤ C)
    (ew : ℝ × Phase d → ℝ) (eg : ℝ × Phase d → Pos d)
    (heq : ∀ᵐ z ∂(volume.restrict K),
      forceCommutator U φ δ w z.1 z.2 =
        ew z • gradient U z.2.q - eg z)
    (hew : AEStronglyMeasurable ew (volume.restrict K))
    (heg : AEStronglyMeasurable eg (volume.restrict K))
    (hgrad : ∀ z ∈ K, ‖gradient U z.2.q‖ ≤ C) :
    eLpNorm (fun z => ‖forceCommutator U φ δ w z.1 z.2‖) 2
      (volume.restrict K) ≤ ENNReal.ofReal C * eLpNorm ew 2 (volume.restrict K) +
        eLpNorm eg 2 (volume.restrict K) := by
  let μ := volume.restrict K
  let h₁ : ℝ × Phase d → Pos d := fun z => ew z • gradient U z.2.q
  have hqcont : Continuous (fun z : ℝ × Phase d => z.2.q) := by
    change Continuous ((Prod.fst ∘ WithLp.ofLp) ∘ Prod.snd)
    exact (continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))).comp continuous_snd
  have hgradMeasGlobal : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    (kineticForceCommutator_measurableGradient U).comp hqcont.measurable
  have hgradMeas : AEStronglyMeasurable (fun z : ℝ × Phase d => gradient U z.2.q) μ :=
    hgradMeasGlobal.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have h₁meas : AEStronglyMeasurable h₁ μ := hew.smul hgradMeas
  have h₂meas : AEStronglyMeasurable (fun z => -eg z) μ := heg.neg
  have hforceMeas : AEStronglyMeasurable
      (fun z => forceCommutator U φ δ w z.1 z.2) μ := by
    have heqfun : (fun z => forceCommutator U φ δ w z.1 z.2) =ᵐ[μ]
        (h₁ - eg) := heq
    exact (h₁meas.sub heg).congr heqfun.symm
  let Cn : NNReal := ⟨C, hC⟩
  have hCn : (Cn : ℝ) = C := rfl
  have hCenn : (Cn : ℝ≥0∞) = ENNReal.ofReal C := by
    change (NNReal.mk C hC : ℝ≥0∞) = ENNReal.ofReal C
    exact (ENNReal.ofReal_eq_coe_nnreal hC).symm
  have h₁bound : eLpNorm (fun z => ‖h₁ z‖) 2 μ ≤
      ENNReal.ofReal C * eLpNorm ew 2 μ := by
    rw [eLpNorm_norm h₁ h₁meas]
    calc
      eLpNorm h₁ 2 μ ≤ Cn • eLpNorm ew 2 μ := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul h₁meas ?_ (2 : ℝ≥0∞)
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        change ‖h₁ z‖₊ ≤ Cn * ‖ew z‖₊
        have hnorm := hgrad z hz
        have hpoint : ‖h₁ z‖ ≤ C * ‖ew z‖ := by
          calc
            ‖h₁ z‖ = ‖ew z‖ * ‖gradient U z.2.q‖ := by
              dsimp [h₁]
              rw [norm_smul, Real.norm_eq_abs]
            _ ≤ ‖ew z‖ * C :=
              mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
            _ = C * ‖ew z‖ := mul_comm _ _
        exact_mod_cast hpoint
      _ = ENNReal.ofReal C * eLpNorm ew 2 μ := by
        calc
          Cn • eLpNorm ew 2 μ = (Cn : ℝ≥0∞) * eLpNorm ew 2 μ := by
            rw [ENNReal.smul_def, smul_eq_mul]
          _ = ENNReal.ofReal C * eLpNorm ew 2 μ := by rw [hCenn]
  have h₂bound : eLpNorm (fun z => ‖-eg z‖) 2 μ = eLpNorm eg 2 μ := by
    calc
      eLpNorm (fun z => ‖-eg z‖) 2 μ = eLpNorm (fun z => -eg z) 2 μ :=
        eLpNorm_norm (fun z => -eg z) h₂meas
      _ = eLpNorm eg 2 μ := by
        change eLpNorm (-eg) 2 μ = eLpNorm eg 2 μ
        exact eLpNorm_neg eg 2 μ
  calc
    eLpNorm (fun z => ‖forceCommutator U φ δ w z.1 z.2‖) 2 μ ≤
        eLpNorm (fun z => ‖h₁ z‖ + ‖-eg z‖) 2 μ := by
      apply eLpNorm_mono_ae hforceMeas.norm
      filter_upwards [heq] with z hz
      rw [hz]
      have htriangle :
          ‖ew z • gradient U z.2.q - eg z‖ ≤ ‖h₁ z‖ + ‖-eg z‖ := by
        calc
          ‖ew z • gradient U z.2.q - eg z‖ = ‖h₁ z - eg z‖ := by rfl
          _ ≤ ‖h₁ z‖ + ‖eg z‖ := norm_sub_le _ _
          _ = ‖h₁ z‖ + ‖-eg z‖ := by rw [norm_neg]
      simpa only [Real.norm_of_nonneg (norm_nonneg _),
        Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] using htriangle
    _ ≤ eLpNorm (fun z => ‖h₁ z‖) 2 μ + eLpNorm (fun z => ‖-eg z‖) 2 μ :=
      eLpNorm_add_le (by norm_num)
    _ ≤ ENNReal.ofReal C * eLpNorm ew 2 μ + eLpNorm eg 2 μ := by
      rw [h₂bound]
      exact add_le_add h₁bound le_rfl

private theorem kineticForceCommutator_forceSmallEstimate
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (w : ℝ × Phase d → ℝ) (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (C : ℝ) (hC : 0 ≤ C)
    (hgradbound : ∀ z ∈ K, ‖gradient U z.2.q‖ ≤ C)
    (Ω : Opens (ℝ × Phase d)) (hKΩ : K ⊆ Ω)
    (hw : LocallyMemLpOn (volume.prod volume) Ω w)
    (g : ℝ × Phase d → Pos d)
    (hgDef : ∀ z, g z = w z • gradient U z.2.q)
    (hgLoc : LocallyMemLpOn (volume.prod volume) Ω g)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < r →
      eLpNorm (fun z => ‖forceCommutator U φ δ w z.1 z.2‖) 2
        (volume.restrict K) < η ∧
      AEStronglyMeasurable (fun z => forceCommutator U φ δ w z.1 z.2)
        (volume.restrict K) := by
  obtain ⟨ε, hεpos, hεtop, hε⟩ :=
    kineticForceCommutator_smallTolerance η hη C hC
  have hφsupport2 : tsupport φ ⊆ Metric.closedBall 0 2 :=
    hφ.2.2.2.1.trans (Metric.closedBall_subset_closedBall (by norm_num))
  obtain ⟨rw, hrw, hsmallW⟩ := kineticForceCommutator_localConvolutionSmall
    Ω K hK hKΩ w hw φ hφ.1.1 hφ.2.1 hφ.2.2.2.2 hφsupport2 ε hεpos
  obtain ⟨rg, hrg, hsmallG⟩ := kineticForceCommutator_localConvolutionSmall
    Ω K hK hKΩ g hgLoc φ hφ.1.1 hφ.2.1 hφ.2.2.2.2 hφsupport2 ε hεpos
  refine ⟨min rw rg, lt_min hrw hrg, ?_⟩
  intro δ hδ
  have hδw : δ.1 < rw := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδg : δ.1 < rg := lt_of_lt_of_le hδ (min_le_right _ _)
  let ew : ℝ × Phase d → ℝ := fun z =>
    kineticForceCommutator_average φ δ w z - w z
  let eg : ℝ × Phase d → Pos d := fun z =>
    kineticForceCommutator_average φ δ g z - g z
  have hEw : eLpNorm ew 2 (volume.restrict K) < ε := by
    simpa [ew, kineticForceCommutator_average] using hsmallW δ hδw
  have hEg : eLpNorm eg 2 (volume.restrict K) < ε := by
    simpa [eg, kineticForceCommutator_average] using hsmallG δ hδg
  have hew : AEStronglyMeasurable ew (volume.restrict K) :=
    kineticForceCommutator_aestronglyMeasurable_of_eLpNorm_lt_top
      (lt_trans hEw hεtop)
  have heg : AEStronglyMeasurable eg (volume.restrict K) :=
    kineticForceCommutator_aestronglyMeasurable_of_eLpNorm_lt_top
      (lt_trans hEg hεtop)
  have heq : ∀ᵐ z ∂(volume.restrict K),
      forceCommutator U φ δ w z.1 z.2 = ew z • gradient U z.2.q - eg z := by
    filter_upwards [] with z
    rw [kineticForceCommutator_forceSplit U φ δ w z.1 z.2,
      ← kineticForceCommutator_average_eq_spacetimePhaseMollify φ δ w z.1 z.2,
      kineticForceCommutator_forceIntegral_eq_average U φ δ w z.1 z.2]
    simp only [ew, eg]
    have hgfun : g = fun z => w z • gradient U z.2.q := by
      funext z
      exact hgDef z
    rw [hgfun]
    abel
  have hqcont : Continuous (fun z : ℝ × Phase d => z.2.q) := by
    change Continuous ((Prod.fst ∘ WithLp.ofLp) ∘ Prod.snd)
    exact (continuous_fst.comp
      (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d))).comp continuous_snd
  have hgradMeas : Measurable (fun z : ℝ × Phase d => gradient U z.2.q) :=
    (kineticForceCommutator_measurableGradient U).comp hqcont.measurable
  have hgradAEM : AEStronglyMeasurable (fun z : ℝ × Phase d => gradient U z.2.q)
      (volume.restrict K) :=
    hgradMeas.aestronglyMeasurable.mono_measure Measure.restrict_le_self
  have hforceAEM : AEStronglyMeasurable
      (fun z => forceCommutator U φ δ w z.1 z.2) (volume.restrict K) := by
    have hparts := hew.smul hgradAEM
    have heqfun : (fun z => forceCommutator U φ δ w z.1 z.2) =ᵐ[volume.restrict K]
        (fun z => ew z • gradient U z.2.q - eg z) := heq
    exact (hparts.sub heg).congr heqfun.symm
  have hbound := kineticForceCommutator_forceELpBound U δ φ w K hK C hC
    ew eg heq hew heg hgradbound
  have hmul : ENNReal.ofReal C * eLpNorm ew 2 (volume.restrict K) ≤
      ENNReal.ofReal C * ε := by
    gcongr
  have hmulTop : ENNReal.ofReal C * eLpNorm ew 2 (volume.restrict K) ≠
      (∞ : ℝ≥0∞) :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (lt_top_iff_ne_top.mp (lt_trans hEw hεtop))
  have hsum : ENNReal.ofReal C * eLpNorm ew 2 (volume.restrict K) +
      eLpNorm eg 2 (volume.restrict K) < ENNReal.ofReal C * ε + ε :=
    ENNReal.add_lt_add_of_le_of_lt hmulTop hmul hEg
  have hnorm := lt_of_le_of_lt hbound (lt_of_lt_of_le hsum (le_of_lt hε))
  exact ⟨hnorm, hforceAEM⟩

private theorem kineticForceCommutator_forceSmall
    (U : Pos d → ℝ) (V : Set (Pos d)) (hV : IsOpen V)
    (hLip : LocallyLipschitzOn V U)
    {Ω : Set (ℝ × Phase d)} (hΩ : IsOpen Ω)
    (hproj : GKEK.projQ (Prod.snd '' Ω) ⊆ V)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) Ω w)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < r →
      eLpNorm (fun z => ‖forceCommutator U φ δ w z.1 z.2‖) 2
        (volume.restrict K) < η ∧
      AEStronglyMeasurable (fun z => forceCommutator U φ δ w z.1 z.2)
        (volume.restrict K) := by
  let Ω' : Opens (ℝ × Phase d) := ⟨Ω, hΩ⟩
  have hKΩ' : K ⊆ (Ω' : Set (ℝ × Phase d)) := hKΩ
  have hgLoc := kineticForceCommutator_productLocallyMemLp U V hV hLip hproj w hw
  let g : ℝ × Phase d → Pos d := fun z => w z • gradient U z.2.q
  have hgLoc' : LocallyMemLpOn (volume.prod volume) Ω g := by
    simpa [g] using hgLoc
  let Q : Set (Pos d) := Phase.q '' (Prod.snd '' K)
  have hQcompact : IsCompact Q := by
    exact (hK.image continuous_snd).image
      (continuous_fst.comp (WithLp.prod_continuous_ofLp (2 : ℝ≥0∞) (Pos d) (Pos d)))
  have hQV : Q ⊆ V := by
    rintro q ⟨x, hx, rfl⟩
    rcases hx with ⟨z, hz, rfl⟩
    exact hproj ⟨z.2, ⟨z, hKΩ hz, rfl⟩, rfl⟩
  obtain ⟨C, hC, hgradboundQ⟩ :=
    kineticForceCommutator_gradientBoundOn U V hV hLip Q hQcompact hQV
  have hgradbound (z : ℝ × Phase d) (hz : z ∈ K) :
      ‖gradient U z.2.q‖ ≤ C := by
    apply hgradboundQ
    exact ⟨z.2, ⟨z, hz, rfl⟩, rfl⟩
  have hgDef (z : ℝ × Phase d) : g z = w z • gradient U z.2.q := rfl
  exact kineticForceCommutator_forceSmallEstimate U φ hφ w K hK C hC hgradbound
    Ω' hKΩ' hw g hgDef hgLoc' η hη

private theorem kineticForceCommutator_liftTimeAE
    {Kt : Set ℝ} {S : Set (Phase d)} {K : Set (ℝ × Phase d)}
    (hKt : IsCompact Kt) (hK : IsCompact K) (hKsubset : K ⊆ Kt ×ˢ S)
    (P : ℝ → Prop) (hP : ∀ᵐ t ∂volume, t ∈ Kt → P t) :
    ∀ᵐ z ∂(volume.restrict K), P z.1 := by
  let B : Set ℝ := {t | ¬ (t ∈ Kt → P t)}
  have hBzero : volume B = 0 := by
    exact ae_iff.mp (by simpa [B] using hP)
  obtain ⟨N, hBN, hNmeas, hNzero⟩ := exists_measurable_superset_of_null hBzero
  have hNae : ∀ᵐ t ∂volume, t ∉ N := by
    rw [ae_iff]
    simpa using hNzero
  have hNrestrict : ∀ᵐ t ∂(volume.restrict Kt), t ∉ N := by
    apply (ae_restrict_iff' hKt.measurableSet).2
    filter_upwards [hNae] with t ht _
    exact ht
  have hNprod : ∀ᵐ z ∂(volume.restrict Kt).prod (volume.restrict S), z.1 ∉ N := by
    have hGood : ∀ᵐ z ∂(volume.restrict Kt).prod (volume.restrict S),
        z ∈ Nᶜ ×ˢ (Set.univ : Set (Phase d)) := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem
        ((MeasurableSet.compl hNmeas).prod MeasurableSet.univ)).2
      filter_upwards [hNrestrict] with t ht
      filter_upwards [] with x
      exact ⟨ht, Set.mem_univ _⟩
    exact hGood.mono fun z hz => hz.1
  have hmeasure : volume.restrict K ≤
      (volume.restrict Kt).prod (volume.restrict S) := by
    rw [Measure.prod_restrict]
    exact Measure.restrict_mono_set (μ := volume) hKsubset
  have hNprodK := Filter.Eventually.filter_mono
    (MeasureTheory.ae_mono hmeasure) hNprod
  filter_upwards [hNprodK,
    ae_restrict_mem hK.measurableSet] with z hzN hzK
  have htK : z.1 ∈ Kt := (hKsubset hzK).1
  by_contra hPz
  have hzB : z.1 ∈ B := by
    change ¬ (z.1 ∈ Kt → P z.1)
    intro hImp
    exact hPz (hImp htK)
  exact (Set.mem_compl_iff N z.1).mp hzN (hBN hzB)

private theorem kineticForceCommutator_commutatorEqAt
    (γ : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : Phase d → ℝ) (w : ℝ × Phase d → ℝ)
    (δ : {δ : ℝ // 0 < δ}) (K : Set (ℝ × Phase d))
    (r : ℝ) (hδr : δ.1 < r) (h2δr : 2 * δ.1 < r)
    (ψ ψ₀ : Phase d → ℝ) (A : ℝ)
    (hkernelEq : ∀ y, commutatorKernel direction γ φ δ y =
      A * (phaseMollifier ψ δ y - phaseMollifier ψ₀ δ y))
    (hkernelδsupport : tsupport (commutatorKernel direction γ φ δ) ⊆
      Metric.closedBall 0 δ.1)
    (hψδsupport : tsupport (phaseMollifier ψ δ) ⊆ Metric.closedBall 0 (2 * δ.1))
    (hψ₀δsupport : tsupport (phaseMollifier ψ₀ δ) ⊆ Metric.closedBall 0 (2 * δ.1))
    (hkernelCont : Continuous (commutatorKernel direction γ φ δ))
    (hkernelCompact : HasCompactSupport (commutatorKernel direction γ φ δ))
    (hψδcont : Continuous (phaseMollifier ψ δ))
    (hψδcompact : HasCompactSupport (phaseMollifier ψ δ))
    (hψ₀δcont : Continuous (phaseMollifier ψ₀ δ))
    (hψ₀δcompact : HasCompactSupport (phaseMollifier ψ₀ δ))
    (hmean : ∫ y, commutatorKernel direction γ φ δ y ∂volume = 0)
    (S : Set (Phase d)) (hScompact : IsCompact S)
    (hS : S = Prod.snd '' Metric.cthickening r K)
    (w₀ : ℝ × Phase d → ℝ)
    (hw₀_eq : ∀ q ∈ Metric.cthickening r K, w₀ q = w q)
    (z : ℝ × Phase d) (hz : z ∈ K)
    (hslice : MemLp (fun y => w₀ (z.1, y)) 2 (volume.restrict S)) :
    commutator w direction γ φ δ z.1 z.2 = A *
      ((kineticForceCommutator_average ψ δ w (z.1, z.2) - w z) -
        (kineticForceCommutator_average ψ₀ δ w (z.1, z.2) - w z)) := by
  have hzC : z ∈ Metric.cthickening r K := Metric.self_subset_cthickening K hz
  let f : Phase d → ℝ := fun y => w₀ (z.1, y)
  have hfx : f z.2 = w z := hw₀_eq z hzC
  have hkernelOnC : ∀ y, commutatorKernel direction γ φ δ (z.2-y) ≠ 0 →
      (z.1, y) ∈ Metric.cthickening r K := by
    intro y hy
    have hyts : z.2-y ∈ tsupport (commutatorKernel direction γ φ δ) :=
      subset_tsupport _ (Function.mem_support.mpr hy)
    have hyball := Metric.mem_closedBall.mp (hkernelδsupport hyts)
    have hnorm : ‖z.2-y‖ ≤ δ.1 := by simpa only [dist_zero_right] using hyball
    have hdist : dist z.2 y ≤ δ.1 := by
      rw [dist_eq_norm]
      simpa [norm_neg] using hnorm
    exact kineticForceCommutator_phasePairMemThickening K r z hz y
      (hdist.trans hδr.le)
  have hψOnC : ∀ y, phaseMollifier ψ δ (z.2-y) ≠ 0 →
      (z.1, y) ∈ Metric.cthickening r K := by
    intro y hy
    have hyts : z.2-y ∈ tsupport (phaseMollifier ψ δ) :=
      subset_tsupport _ (Function.mem_support.mpr hy)
    have hyball := Metric.mem_closedBall.mp (hψδsupport hyts)
    have hnorm : ‖z.2-y‖ ≤ 2 * δ.1 := by simpa only [dist_zero_right] using hyball
    have hdist : dist z.2 y ≤ 2 * δ.1 := by
      rw [dist_eq_norm]
      simpa [norm_neg] using hnorm
    exact kineticForceCommutator_phasePairMemThickening K r z hz y
      (hdist.trans h2δr.le)
  have hψ₀OnC : ∀ y, phaseMollifier ψ₀ δ (z.2-y) ≠ 0 →
      (z.1, y) ∈ Metric.cthickening r K := by
    intro y hy
    have hyts : z.2-y ∈ tsupport (phaseMollifier ψ₀ δ) :=
      subset_tsupport _ (Function.mem_support.mpr hy)
    have hyball := Metric.mem_closedBall.mp (hψ₀δsupport hyts)
    have hnorm : ‖z.2-y‖ ≤ 2 * δ.1 := by simpa only [dist_zero_right] using hyball
    have hdist : dist z.2 y ≤ 2 * δ.1 := by
      rw [dist_eq_norm]
      simpa [norm_neg] using hnorm
    exact kineticForceCommutator_phasePairMemThickening K r z hz y
      (hdist.trans h2δr.le)
  have hkOn : ∀ y, commutatorKernel direction γ φ δ (z.2-y) ≠ 0 → y ∈ S := by
    intro y hy
    rw [hS]
    exact ⟨(z.1, y), hkernelOnC y hy, rfl⟩
  have hψOn : ∀ y, phaseMollifier ψ δ (z.2-y) ≠ 0 → y ∈ S := by
    intro y hy
    rw [hS]
    exact ⟨(z.1, y), hψOnC y hy, rfl⟩
  have hψ₀On : ∀ y, phaseMollifier ψ₀ δ (z.2-y) ≠ 0 → y ∈ S := by
    intro y hy
    rw [hS]
    exact ⟨(z.1, y), hψ₀OnC y hy, rfl⟩
  have hInt := kineticForceCommutator_commutatorIntegral_profiles hScompact
    f hslice z.1 z.2 δ (commutatorKernel direction γ φ δ) ψ ψ₀ A hkernelCont
    hkernelCompact hkOn hψδcont hψδcompact hψOn hψ₀δcont hψ₀δcompact hψ₀On
    hmean hkernelEq
  have hcommTrunc : commutator w direction γ φ δ z.1 z.2 =
      ∫ y, (f y - f z.2) * commutatorKernel direction γ φ δ (z.2-y) ∂volume := by
    unfold commutator
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : commutatorKernel direction γ φ δ (z.2-y) = 0
    · simp [hy]
    · have htyC := hkernelOnC y hy
      have hfy : f y = w (z.1, y) := hw₀_eq (z.1,y) htyC
      rw [hfy, hfx]
  have havgψ : kineticForceCommutator_average ψ δ (fun q => f q.2) (z.1,z.2) =
      kineticForceCommutator_average ψ δ w (z.1,z.2) := by
    unfold kineticForceCommutator_average
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : phaseMollifier ψ δ y = 0
    · simp [hy]
    · have hyts : y ∈ tsupport (phaseMollifier ψ δ) :=
        subset_tsupport _ (Function.mem_support.mpr hy)
      have hyball := Metric.mem_closedBall.mp (hψδsupport hyts)
      have hnorm : ‖y‖ ≤ 2 * δ.1 := by simpa only [dist_zero_right] using hyball
      have hdist : dist z.2 (z.2-y) ≤ 2 * δ.1 := by
        rw [dist_eq_norm]
        simpa using hnorm
      have htyC := kineticForceCommutator_phasePairMemThickening K r z hz
        (z.2-y) (hdist.trans h2δr.le)
      have hfy : f (z.2-y) = w (z.1,z.2-y) := hw₀_eq (z.1,z.2-y) htyC
      simp [hfy]
  have havgψ₀ : kineticForceCommutator_average ψ₀ δ (fun q => f q.2) (z.1,z.2) =
      kineticForceCommutator_average ψ₀ δ w (z.1,z.2) := by
    unfold kineticForceCommutator_average
    apply integral_congr_ae
    filter_upwards [] with y
    by_cases hy : phaseMollifier ψ₀ δ y = 0
    · simp [hy]
    · have hyts : y ∈ tsupport (phaseMollifier ψ₀ δ) :=
        subset_tsupport _ (Function.mem_support.mpr hy)
      have hyball := Metric.mem_closedBall.mp (hψ₀δsupport hyts)
      have hnorm : ‖y‖ ≤ 2 * δ.1 := by simpa only [dist_zero_right] using hyball
      have hdist : dist z.2 (z.2-y) ≤ 2 * δ.1 := by
        rw [dist_eq_norm]
        simpa using hnorm
      have htyC := kineticForceCommutator_phasePairMemThickening K r z hz
        (z.2-y) (hdist.trans h2δr.le)
      have hfy : f (z.2-y) = w (z.1,z.2-y) := hw₀_eq (z.1,z.2-y) htyC
      simp [hfy]
  calc
    commutator w direction γ φ δ z.1 z.2 =
        A * ((kineticForceCommutator_average ψ δ (fun q => f q.2) (z.1,z.2) - f z.2) -
          (kineticForceCommutator_average ψ₀ δ (fun q => f q.2) (z.1,z.2) - f z.2)) :=
      hcommTrunc.trans hInt
    _ = A *
        ((kineticForceCommutator_average ψ δ w (z.1, z.2) - w z) -
          (kineticForceCommutator_average ψ₀ δ w (z.1, z.2) - w z)) := by
      rw [havgψ, havgψ₀, hfx]

private theorem kineticForceCommutator_commutatorSmallCore
    (γ : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {Ω : Set (ℝ × Phase d)} (hΩ : IsOpen Ω)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) Ω w)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hmean : ∀ δ : {δ : ℝ // 0 < δ},
      ∫ x, commutatorKernel direction γ φ δ x ∂volume = 0)
    (hsupport : ∀ δ : {δ : ℝ // 0 < δ},
      tsupport (commutatorKernel direction γ φ δ) ⊆ Metric.closedBall 0 δ.1)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < r →
      eLpNorm (fun z => commutator w direction γ φ δ z.1 z.2) 2
        (volume.restrict K) < η := by
  let Ω' : Opens (ℝ × Phase d) := ⟨Ω, hΩ⟩
  obtain ⟨r, hr, hrCΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let C : Set (ℝ × Phase d) := Metric.cthickening r K
  have hCcompact : IsCompact C := hK.cthickening
  have hCmeas : MeasurableSet C := hCcompact.measurableSet
  have hCΩ : C ⊆ Ω := hrCΩ
  let w₀ : ℝ × Phase d → ℝ := C.indicator w
  let instCFiniteFact : Fact ((volume.prod volume) C < (⊤ : ℝ≥0∞)) :=
    ⟨hCcompact.measure_lt_top⟩
  let instCFinite : IsFiniteMeasure ((volume.prod volume).restrict C) := inferInstance
  have hwC := hw C hCcompact hCΩ
  have hwC1 : MemLp w 1 ((volume.prod volume).restrict C) :=
    hwC.mono_exponent (by norm_num)
  have hIntC : Integrable w ((volume.prod volume).restrict C) :=
    memLp_one_iff_integrable.mp hwC1
  have hIntw₀ : Integrable w₀ (volume.prod volume) := by
    exact (integrable_indicator_iff hCmeas).2 hIntC
  have hw₀ : MemLp w₀ 2 (volume.prod volume) :=
    (memLp_indicator_iff_restrict hCmeas.nullMeasurableSet).2
      hwC
  let S : Set (Phase d) := Prod.snd '' C
  have hScompact : IsCompact S := hCcompact.image continuous_snd
  have hsliceGlobal := kineticForceCommutator_aeMemLpGlobalSlice hw₀ hIntw₀
  let Kt : Set ℝ := Prod.fst '' K
  have hKt : IsCompact Kt := hK.image continuous_fst
  have hsliceGlobal' : ∀ᵐ t ∂volume,
      t ∈ Kt → MemLp (fun x => w₀ (t, x)) 2 volume :=
    hsliceGlobal.mono fun t ht _ => ht
  have hKsubset : K ⊆ Kt ×ˢ (Set.univ : Set (Phase d)) := by
    rintro z hz
    exact ⟨⟨z, hz, rfl⟩, Set.mem_univ _⟩
  have hsliceK := kineticForceCommutator_liftTimeAE hKt hK hKsubset
    (fun t => MemLp (fun x => w₀ (t, x)) 2 volume) hsliceGlobal'
  obtain ⟨ψ, ψ₀, A, hA, hψsmooth, hψnonneg, hψmass, hψsupport,
    hψ₀smooth, hψ₀nonneg, hψ₀mass, hψ₀support, hkernelEq⟩ :=
    kineticForceCommutator_kernelProfile γ φ hφ direction
      (hmean ⟨1, zero_lt_one⟩) (hsupport ⟨1, zero_lt_one⟩)
  have hψδsupport (δ : {δ : ℝ // 0 < δ}) :
      tsupport (phaseMollifier ψ δ) ⊆ Metric.closedBall 0 (2 * δ.1) :=
    kineticForceCommutator_phaseMollifier_tsupport_subset ψ 2 (by norm_num)
      hψsupport δ
  have hψ₀δsupport (δ : {δ : ℝ // 0 < δ}) :
      tsupport (phaseMollifier ψ₀ δ) ⊆ Metric.closedBall 0 (2 * δ.1) :=
    kineticForceCommutator_phaseMollifier_tsupport_subset ψ₀ 2 (by norm_num)
      hψ₀support δ
  have hψδsmooth (δ : {δ : ℝ // 0 < δ}) :=
    kineticForceCommutator_scaledProfileSmooth ψ hψsmooth δ
  have hψ₀δsmooth (δ : {δ : ℝ // 0 < δ}) :=
    kineticForceCommutator_scaledProfileSmooth ψ₀ hψ₀smooth δ
  have hkernelδsupport (δ : {δ : ℝ // 0 < δ}) := hsupport δ
  obtain ⟨ε, hεpos, hεtop, hε⟩ :=
    kineticForceCommutator_smallTolerance η hη (2 * A) (by positivity)
  obtain ⟨rψ, hrψ, hsmallψ⟩ := kineticForceCommutator_localConvolutionSmall
    Ω' K hK hKΩ w hw ψ hψsmooth hψnonneg hψmass hψsupport ε hεpos
  obtain ⟨rψ₀, hrψ₀, hsmallψ₀⟩ := kineticForceCommutator_localConvolutionSmall
    Ω' K hK hKΩ w hw ψ₀ hψ₀smooth hψ₀nonneg hψ₀mass hψ₀support ε hεpos
  refine ⟨min (r / 4) (min rψ rψ₀),
    lt_min (by positivity) (lt_min hrψ hrψ₀), ?_⟩
  intro δ hδ
  have hδr4 : δ.1 < r / 4 := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδr : δ.1 < r := by nlinarith [hδr4, hr]
  have h2δr : 2 * δ.1 < r := by nlinarith [hδr4, hr]
  have hδψ : δ.1 < rψ := lt_of_lt_of_le hδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδψ₀ : δ.1 < rψ₀ := lt_of_lt_of_le hδ (le_trans (min_le_right _ _) (min_le_right _ _))
  let eψ : ℝ × Phase d → ℝ := fun z =>
    kineticForceCommutator_average ψ δ w z - w z
  let eψ₀ : ℝ × Phase d → ℝ := fun z =>
    kineticForceCommutator_average ψ₀ δ w z - w z
  have hEψ : eLpNorm eψ 2 (volume.restrict K) < ε := by
    simpa [eψ, kineticForceCommutator_average] using hsmallψ δ hδψ
  have hEψ₀ : eLpNorm eψ₀ 2 (volume.restrict K) < ε := by
    simpa [eψ₀, kineticForceCommutator_average] using hsmallψ₀ δ hδψ₀
  have hkernelEqFun : commutatorKernel direction γ φ δ = fun y =>
      A * (phaseMollifier ψ δ y - phaseMollifier ψ₀ δ y) := by
    funext y
    exact hkernelEq δ y
  have hkernelCont : Continuous (commutatorKernel direction γ φ δ) := by
    rw [hkernelEqFun]
    exact (hψδsmooth δ).continuous.sub (hψ₀δsmooth δ).continuous |>.const_mul A
  have hkernelCompact : HasCompactSupport (commutatorKernel direction γ φ δ) := by
    apply (ProperSpace.isCompact_closedBall (0 : Phase d) δ.1).of_isClosed_subset
      (isClosed_tsupport _)
    exact hkernelδsupport δ
  have hψδcont : Continuous (phaseMollifier ψ δ) := (hψδsmooth δ).continuous
  have hψ₀δcont : Continuous (phaseMollifier ψ₀ δ) := (hψ₀δsmooth δ).continuous
  have hψδcompact : HasCompactSupport (phaseMollifier ψ δ) := by
    apply (ProperSpace.isCompact_closedBall (0 : Phase d) (2 * δ.1)).of_isClosed_subset
      (isClosed_tsupport _)
    exact hψδsupport δ
  have hψ₀δcompact : HasCompactSupport (phaseMollifier ψ₀ δ) := by
    apply (ProperSpace.isCompact_closedBall (0 : Phase d) (2 * δ.1)).of_isClosed_subset
      (isClosed_tsupport _)
    exact hψ₀δsupport δ
  have hw₀_eq (q : ℝ × Phase d) (hq : q ∈ C) : w₀ q = w q := by
    simp [w₀, hq]
  have hcommEq : ∀ᵐ z ∂(volume.restrict K),
      commutator w direction γ φ δ z.1 z.2 = A * (eψ z - eψ₀ z) := by
    filter_upwards [hsliceK, ae_restrict_mem hK.measurableSet] with z hslice hz
    have hf : MemLp (fun y => w₀ (z.1, y)) 2 (volume.restrict S) :=
      hslice.mono_measure Measure.restrict_le_self
    have hEq := kineticForceCommutator_commutatorEqAt γ direction φ w δ K r hδr h2δr
      ψ ψ₀ A (fun y => hkernelEq δ y) (hkernelδsupport δ) (hψδsupport δ)
      (hψ₀δsupport δ) hkernelCont hkernelCompact hψδcont hψδcompact hψ₀δcont
      hψ₀δcompact (hmean δ) S hScompact rfl w₀ hw₀_eq z hz hf
    simpa [eψ, eψ₀] using hEq
  have hcommEqFun : (fun z => commutator w direction γ φ δ z.1 z.2) =ᵐ[volume.restrict K]
      (fun z => A * (eψ z - eψ₀ z)) := hcommEq
  calc
    eLpNorm (fun z => commutator w direction γ φ δ z.1 z.2) 2
        (volume.restrict K) = eLpNorm (fun z => A * (eψ z - eψ₀ z)) 2
          (volume.restrict K) := eLpNorm_congr_ae hcommEqFun
    _ ≤ ENNReal.ofReal A * eLpNorm (fun z => eψ z - eψ₀ z) 2
          (volume.restrict K) := by
      have hfun : (fun z => A * (eψ z - eψ₀ z)) = A • (fun z => eψ z - eψ₀ z) := by
        funext z
        simp [smul_eq_mul]
      calc
        eLpNorm (fun z => A * (eψ z - eψ₀ z)) 2 (volume.restrict K) ≤
            ‖A‖ₑ * eLpNorm (fun z => eψ z - eψ₀ z) 2 (volume.restrict K) := by
          rw [hfun]
          exact eLpNorm_const_smul_le
        _ = ENNReal.ofReal A * eLpNorm (fun z => eψ z - eψ₀ z) 2
            (volume.restrict K) := by rw [Real.eNorm_of_nonneg hA.le]
    _ ≤ ENNReal.ofReal A *
          (eLpNorm eψ 2 (volume.restrict K) + eLpNorm eψ₀ 2 (volume.restrict K)) := by
      gcongr
      exact eLpNorm_sub_le (by norm_num : 1 ≤ (2 : ℝ≥0∞))
    _ < ENNReal.ofReal A * (ε + ε) := by
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hA).ne'
        ENNReal.ofReal_ne_top (ENNReal.add_lt_add hEψ hEψ₀)
    _ = ENNReal.ofReal (2 * A) * ε := by
      have htwice : ENNReal.ofReal (2 * A) = 2 * ENNReal.ofReal A := by
        rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ))]
        norm_num
      rw [htwice]
      ring
    _ < η := lt_of_le_of_lt
      (le_add_of_nonneg_right (by positivity : 0 ≤ ε)) hε

private theorem kineticForceCommutator_commutatorSmallOn
    (γ : ℝ) (direction : GKEK.KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {Ω : Set (ℝ × Phase d)} (hΩ : IsOpen Ω)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) Ω w)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < r →
      eLpNorm (fun z => commutator w direction γ φ δ z.1 z.2) 2
        (volume.restrict K) < η := by
  exact kineticForceCommutator_commutatorSmallCore γ direction φ hφ hΩ w hw K hK hKΩ
    (fun δ => commutatorKernel_meanZero direction γ φ hφ δ)
    (fun δ => commutatorKernel_support direction γ φ hφ δ) η hη

private theorem kineticForceCommutator_commutatorSmall
    (hd : 1 ≤ d) (γ : ℝ) (hγ : 0 < γ)
    (direction : GKEK.KineticOperatorDirection)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    {I : Set ℝ} {D : Set (Phase d)} (hI : IsOpen I) (hD : IsOpen D)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K)
    (hKD : K ⊆ I ×ˢ D) (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < r →
      eLpNorm (fun z => commutator w direction γ φ δ z.1 z.2) 2
        (volume.restrict K) < η := by
  have hkernel := kineticCommutator hd γ hγ φ hφ
  obtain ⟨_, _, hkernelProps⟩ := hkernel
  have hmean : ∀ δ : {δ : ℝ // 0 < δ},
      ∫ x, commutatorKernel direction γ φ δ x ∂volume = 0 := by
    intro δ
    exact (hkernelProps direction δ).1
  have hsupport : ∀ δ : {δ : ℝ // 0 < δ},
      tsupport (commutatorKernel direction γ φ δ) ⊆ Metric.closedBall 0 δ.1 := by
    intro δ
    exact (hkernelProps direction δ).2.1
  let Ω : Opens (ℝ × Phase d) := ⟨I ×ˢ D, hI.prod hD⟩
  exact kineticForceCommutator_commutatorSmallCore γ direction φ hφ Ω.2 w hw K hK hKD
    hmean hsupport η hη

private theorem kineticForceCommutator_compactPhaseCollarOn
    {Ω : Set (ℝ × Phase d)} (hΩ : IsOpen Ω)
    (K : Set (ℝ × Phase d)) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ : ℝ, 0 < δ → δ < r →
      ∀ z ∈ K, Metric.closedBall z.2 δ ⊆ {x : Phase d | (z.1, x) ∈ Ω} := by
  obtain ⟨r, hr, hrΩ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  refine ⟨r, hr, ?_⟩
  intro δ hδ hδr z hz x hx
  have hx' : dist z.2 x ≤ δ := by
    simpa [dist_comm] using (Metric.mem_closedBall.mp hx)
  exact hrΩ (kineticForceCommutator_phasePairMemThickening K r z hz x
    (hx'.trans hδr.le))

/-- Source-local convergence for arbitrary open spacetime domains (equation
(ca:eq:kinetic-force-commutator)). -/
theorem kineticForceCommutatorOn {d : ℕ}
    (U : Pos d → ℝ) (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (_hγ : 0 < γ)
    (Ω : Set (ℝ × Phase d)) (hΩ : IsOpen Ω)
    (hLip : LocallyLipschitzOn (GKEK.projQ (Prod.snd '' Ω)) U)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) Ω w) :
    ∀ K : Set (ℝ × Phase d), IsCompact K → K ⊆ Ω →
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        (∀ z ∈ K, Metric.closedBall z.2 δ.1 ⊆
          {x : Phase d | (z.1, x) ∈ Ω}) ∧
        eLpNorm (fun z => commutator w direction γ φ δ z.1 z.2) 2
          (volume.restrict K) < η ∧
        eLpNorm (fun z => forceCommutator U φ δ w z.1 z.2) 2
          (volume.restrict K) < η := by
  intro K hK hKΩ η hη
  let ηF : ℝ≥0∞ := min η 1
  have hηF : 0 < ηF := lt_min hη (by norm_num)
  obtain ⟨rCollar, hrCollar, hcollar⟩ :=
    kineticForceCommutator_compactPhaseCollarOn hΩ K hK hKΩ
  let V : Set (Pos d) := GKEK.projQ (Prod.snd '' Ω)
  have hVopen : IsOpen V := kineticForceCommutator_phaseProjectionOpen Ω hΩ
  obtain ⟨rForce, hrForce, hforce⟩ :=
    kineticForceCommutator_forceSmall U V hVopen hLip hΩ (Set.Subset.rfl)
      φ hφ w hw K hK hKΩ ηF hηF
  obtain ⟨rComm, hrComm, hcomm⟩ :=
    kineticForceCommutator_commutatorSmallOn γ direction φ hφ hΩ w hw K hK hKΩ η hη
  refine ⟨min rCollar (min rForce rComm),
    lt_min hrCollar (lt_min hrForce hrComm), ?_⟩
  intro δ hδ
  have hδCollar : δ.1 < rCollar := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδForce : δ.1 < rForce :=
    lt_of_lt_of_le hδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδComm : δ.1 < rComm :=
    lt_of_lt_of_le hδ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hforceData := hforce δ hδForce
  let force : ℝ × Phase d → Pos d := fun z => forceCommutator U φ δ w z.1 z.2
  have hforceNorm : eLpNorm (fun z => ‖force z‖) 2 (volume.restrict K) < ηF := by
    simpa [force] using hforceData.1
  have hforceNormEq : eLpNorm (fun z => ‖force z‖) 2 (volume.restrict K) =
      eLpNorm force 2 (volume.restrict K) := eLpNorm_norm force hforceData.2
  have hforceVec : eLpNorm force 2 (volume.restrict K) < η := by
    rw [← hforceNormEq]
    exact lt_of_lt_of_le hforceNorm (min_le_left η 1)
  exact ⟨hcollar δ.1 δ.2 hδCollar, hcomm δ hδComm, hforceVec⟩

/-- Local `L²` convergence of the kinetic and force commutators (equation
(ca:eq:kinetic-force-commutator)). -/
theorem kineticForceCommutator {d : ℕ}
    (hd : 1 ≤ d) (U : Pos d → ℝ) (hLip : LocallyLipschitz U)
    (φ : Phase d → ℝ) (hφ : IsPhaseMollifier φ)
    (direction : GKEK.KineticOperatorDirection) (γ : ℝ) (hγ : 0 < γ)
    (I : Set ℝ) (D : Set (Phase d)) (hI : IsOpen I) (hD : IsOpen D)
    (w : ℝ × Phase d → ℝ)
    (hw : LocallyMemLpOn (volume.prod volume) (I ×ˢ D) w) :
    ∀ K : Set (ℝ × Phase d), IsCompact K → K ⊆ I ×ˢ D →
    ∀ η : ℝ≥0∞, 0 < η → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ δ : {δ : ℝ // 0 < δ}, δ.1 < δ₀ →
        K ⊆ I ×ˢ phaseδInterior D δ.1 ∧
        eLpNorm (fun z => commutator w direction γ φ δ z.1 z.2) 2
          (volume.restrict K) < η ∧
        eLpNorm
          (fun z => ‖GKEK.Internal.Cauchy.forceCommutator U φ δ w z.1 z.2‖) 2
          (volume.restrict K) < η := by
  intro K hK hKD η hη
  let ηF : ℝ≥0∞ := min η 1
  have hηF : 0 < ηF := lt_min hη (by norm_num)
  let V : Set (Pos d) := GKEK.projQ (Prod.snd '' (I ×ˢ D))
  have hVopen : IsOpen V :=
    kineticForceCommutator_phaseProjectionOpen (I ×ˢ D) (hI.prod hD)
  have hLipOn : LocallyLipschitzOn
      V U :=
    hLip.locallyLipschitzOn
  obtain ⟨rCollar, hrCollar, hcollar⟩ :=
    kineticForceCommutator_compactCollar hD K hK hKD
  obtain ⟨rForce, hrForce, hforce⟩ :=
    kineticForceCommutator_forceSmall U V hVopen hLipOn (hI.prod hD)
      (Set.Subset.rfl) φ hφ w hw K hK hKD ηF hηF
  obtain ⟨rComm, hrComm, hcomm⟩ :=
    kineticForceCommutator_commutatorSmall hd γ hγ direction φ hφ hI hD w hw K hK hKD η hη
  refine ⟨min rCollar (min rForce rComm),
    lt_min hrCollar (lt_min hrForce hrComm), ?_⟩
  intro δ hδ
  have hδCollar : δ.1 < rCollar := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδForce : δ.1 < rForce :=
    lt_of_lt_of_le hδ (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδComm : δ.1 < rComm :=
    lt_of_lt_of_le hδ (le_trans (min_le_right _ _) (min_le_right _ _))
  have hforceData := hforce δ hδForce
  have hforceSmall : eLpNorm
      (fun z => ‖GKEK.Internal.Cauchy.forceCommutator U φ δ w z.1 z.2‖) 2
        (volume.restrict K) < η := by
    exact lt_of_lt_of_le hforceData.1 (min_le_left η 1)
  exact ⟨hcollar δ.1 δ.2 hδCollar, hcomm δ hδComm, hforceSmall⟩

end GKEK.Internal.Cauchy

end
