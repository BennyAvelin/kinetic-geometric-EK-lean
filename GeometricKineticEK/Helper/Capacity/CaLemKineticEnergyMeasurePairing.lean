/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Capacity.CaLemKineticEnergyMollifiedMeasureEquation
public import GeometricKineticEK.Helper.Std.StdApproximateIdentity
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Limit of the mollified measure pairing
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology
open Metric
open scoped ENNReal ContDiff Convolution Pointwise
set_option linter.style.haveILetI false

namespace GKEK.Internal.Capacity

set_option linter.style.haveILetI false in
private instance instCapacityMeasurePairingPhaseVolumeNegInvariant {d : ℕ} :
    Measure.IsNegInvariant (volume : Measure (GKEK.Phase d)) := by
  letI instCapacityMeasurePairingPhasePseudoMetrizable :
      TopologicalSpace.PseudoMetrizableSpace (GKEK.Phase d) := inferInstance
  letI instCapacityMeasurePairingPhaseInnerRegular :
      (volume : Measure (GKEK.Phase d)).InnerRegular :=
    Measure.instInnerRegularOfPseudoMetrizableSpaceOfSigmaCompactSpaceOfBorelSpaceOfSigmaFinite
      volume
  exact Measure.IsAddHaarMeasure.isNegInvariant_of_innerRegular volume

private theorem kineticEnergyMeasurePairing_uniformMollification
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
    hK'.uniformContinuousOn_of_continuous (hf.continuousOn.mono (by exact hrK))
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

private theorem kineticEnergyMeasurePairing_uniformPerturbation
    {d : ℕ} (f : GKEK.Phase d → ℝ) (hf : Continuous f)
    (K : Set (GKEK.Phase d)) (hK : IsCompact K)
    (fδ : ℝ → GKEK.Phase d → ℝ)
    (hfδ : ∀ δ, 0 < δ → Continuous (fδ δ))
    (hfu : TendstoUniformlyOn fδ f (nhdsWithin 0 (Ioi 0))
      (Metric.cthickening 1 K))
    (k : ℝ → GKEK.Phase d → ℝ)
    (hkNonneg : ∀ δ, 0 < δ → ∀ x, 0 ≤ k δ x)
    (hkIntegral : ∀ δ, 0 < δ → ∫ x, k δ x ∂volume = 1)
    (hkSupport : ∀ δ, 0 < δ → tsupport (k δ) ⊆ Metric.closedBall 0 δ) :
    TendstoUniformlyOn
      (fun δ x => ∫ y, fδ δ (x-y) * k δ y ∂volume) f
      (nhdsWithin 0 (Ioi 0)) K := by
  apply Metric.tendstoUniformlyOn_iff.2
  intro η hη
  have hu : UniformContinuousOn f (Metric.cthickening 1 K) := by
    apply (hK.cthickening : IsCompact (Metric.cthickening 1 K)).uniformContinuousOn_of_continuous
    exact hf.continuousOn
  obtain ⟨s, hs, hmod⟩ := Metric.uniformContinuousOn_iff.mp hu (η / 4) (by positivity)
  let δ₀ : ℝ := min (1 / 4) (s / 4)
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    exact lt_min (by norm_num) (by positivity)
  have hsmall : ∀ᶠ δ : ℝ in nhdsWithin 0 (Ioi 0), δ < δ₀ := by
    have hIio : ∀ᶠ δ : ℝ in nhds 0, δ ∈ Iio δ₀ := Iio_mem_nhds hδ₀
    have h' : ∀ᶠ δ : ℝ in nhds 0, δ < δ₀ := by
      simpa only [mem_Iio] using hIio
    exact h'.filter_mono nhdsWithin_le_nhds
  have hclose := Metric.tendstoUniformlyOn_iff.mp hfu (η / 4) (by positivity)
  filter_upwards [hsmall, self_mem_nhdsWithin, hclose] with δ hδsmall hδpos hfuδ x hx
  let R : ℝ := 2 * δ
  have hδpos' : 0 < δ := hδpos
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hR1 : R < 1 := by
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
  have hnear : ∀ y ∈ Metric.ball x R, dist (fδ δ y) (f x) ≤ η / 2 := by
    intro y hy
    have hxy : dist y x < R := Metric.mem_ball.mp hy
    have hyK : y ∈ Metric.cthickening 1 K := by
      apply Metric.thickening_subset_cthickening_of_le (le_of_lt hR1)
      rw [Metric.mem_thickening_iff]
      exact ⟨x, hx, hxy⟩
    have hxK : x ∈ Metric.cthickening 1 K :=
      closure_subset_cthickening 1 K (subset_closure hx)
    have hclose' : dist (f y) (fδ δ y) < η / 4 := hfuδ y hyK
    have hmod' : dist (f y) (f x) < η / 4 := hmod y hyK x hxK (hxy.trans hRs)
    calc
      dist (fδ δ y) (f x) ≤ dist (fδ δ y) (f y) + dist (f y) (f x) := dist_triangle _ _ _
      _ = dist (f y) (fδ δ y) + dist (f y) (f x) := by rw [dist_comm]
      _ ≤ η / 4 + η / 4 := by exact add_le_add hclose'.le hmod'.le
      _ ≤ η / 2 := by ring_nf; exact le_of_eq rfl
  have hconv := MeasureTheory.dist_convolution_le
    (f := k δ) (g := fδ δ) (x₀ := x) (R := R) (ε := η / 2)
    (by positivity) hkernelSupport (hkNonneg δ hδpos') (hkIntegral δ hδpos')
    (hfδ δ hδpos').aestronglyMeasurable hnear
  have hconvEq :
      (∫ y, fδ δ (x-y) * k δ y ∂volume) = ((k δ) ⋆ fδ δ) x := by
    rw [convolution_def]
    apply integral_congr_ae
    filter_upwards with y
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    ring
  rw [hconvEq, dist_comm]
  exact lt_of_le_of_lt hconv (by linarith)

private theorem kineticEnergyMeasurePairing_compactBound
    {α : Type*} [TopologicalSpace α] [R1Space α]
    (f : α → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨K, hK, hKzero⟩ := exists_compact_iff_hasCompactSupport.mpr hfc
  have himage : IsCompact ((fun x => ‖f x‖) '' K) := hK.image (continuous_norm.comp hf)
  obtain ⟨M, hM⟩ := himage.bddAbove
  refine ⟨max 0 M, le_max_left _ _, ?_⟩
  intro x
  by_cases hx : x ∈ K
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · simp [hKzero x hx]

private theorem kineticEnergyMeasurePairing_integrableBounded
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : AEStronglyMeasurable f μ)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ := by
  apply (MemLp.of_bound (p := 2) hf C (Filter.Eventually.of_forall hC)).integrable
  norm_num

private theorem kineticEnergyMeasurePairing_integralUniformLimit
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ι : Type*} {l : Filter ι} (f : α → ℝ) (F : ι → α → ℝ)
    (hf : Integrable f μ) (hFi : ∀ᶠ i in l, Integrable (F i) μ)
    (hU : TendstoUniformlyOn F f l Set.univ) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let M : ℝ := μ.real Set.univ
  let η : ℝ := ε / (M + 1)
  have hM : 0 ≤ M := by simp [M]
  have hη : 0 < η := div_pos hε (by linarith)
  have hclose := Metric.tendstoUniformlyOn_iff.mp hU η hη
  filter_upwards [hclose, hFi] with i hi hFi
  have hdiff : Integrable (fun x => F i x - f x) μ := hFi.sub hf
  have hnorm : Integrable (fun x => ‖F i x - f x‖) μ := hdiff.norm
  have hconst : Integrable (fun _ : α => η) μ := integrable_const η
  have hbound : ∀ᵐ x ∂μ, ‖F i x - f x‖ ≤ η := by
    filter_upwards [ae_of_all μ (fun x => hi x)] with x hx
    have hx' : ‖f x - F i x‖ < η := by simpa [dist_eq_norm] using hx
    simpa [norm_sub_rev] using hx'.le
  have hmono := integral_mono_ae hnorm hconst hbound
  calc
    dist (∫ x, F i x ∂μ) (∫ x, f x ∂μ) = ‖∫ x, (F i x - f x) ∂μ‖ := by
      rw [dist_eq_norm, ← integral_sub hFi hf]
    _ ≤ ∫ x, ‖F i x - f x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, η ∂μ := hmono
    _ = η * M := by simp [M, integral_const, smul_eq_mul, mul_comm]
    _ < ε := by
      have hM' : 0 ≤ μ.real Set.univ := by simp
      have hden : 0 < μ.real Set.univ + 1 := by linarith
      calc
        η * M = ε * (μ.real Set.univ / (μ.real Set.univ + 1)) := by
          dsimp [η, M]
          ring
        _ < ε * 1 := by
          apply (mul_lt_mul_of_pos_left _ hε)
          exact (div_lt_one hden).2 (by linarith)
        _ = ε := by ring

set_option linter.style.haveILetI false in
set_option linter.style.haveILetI false in
private theorem kineticEnergyMeasurePairing_singleConvolutionPairing
    {d : ℕ}
    (μ : Measure {y : GKEK.Phase d // y ∈ (Set.univ : Set (GKEK.Phase d))})
    [IsFiniteMeasure μ]
    (k ψ : GKEK.Phase d → ℝ) (hk : Continuous k) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) (B : ℝ) (hB : ∀ y, |k y| ≤ B) :
    Integrable (fun x : GKEK.Phase d => ψ x *
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ)) volume ∧
    (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
      (∫ x, ψ x * k (x-y.1) ∂volume) ∂μ) =
      ∫ x, ψ x * (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
        k (x-y.1) ∂μ) ∂volume := by
  let K : Set (GKEK.Phase d) := tsupport ψ
  let F : GKEK.Phase d × {y : GKEK.Phase d // y ∈ Set.univ} → ℝ :=
    fun z => ψ z.1 * k (z.1-z.2.1)
  have hK : IsCompact K := hψc
  have hFcont : Continuous F := by fun_prop
  have hψbound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖ψ x‖ ≤ M :=
    kineticEnergyMeasurePairing_compactBound ψ hψ hψc
  obtain ⟨M, hM0, hM⟩ := hψbound
  have hFsupport : Function.support F ⊆ K ×ˢ Set.univ := by
    rintro ⟨x,y⟩ hxy
    change ψ x * k (x-y.1) ≠ 0 at hxy
    have hψx : ψ x ≠ 0 := by
      intro hz
      apply hxy
      simp [hz]
    have hxK : x ∈ K := by
      change x ∈ closure (Function.support ψ)
      exact subset_closure (by simpa [Function.mem_support] using hψx)
    exact ⟨hxK, Set.mem_univ _⟩
  have hFbound : ∀ᵐ z ∂((volume.prod μ).restrict (K ×ˢ Set.univ)),
      ‖F z‖ ≤ M * max 0 B := by
    filter_upwards [ae_restrict_mem (hK.measurableSet.prod MeasurableSet.univ)] with z hz
    have hψz := hM z.1
    have hkz : ‖k (z.1-z.2.1)‖ ≤ max 0 B := by
      rw [Real.norm_eq_abs]
      exact (hB _).trans (le_max_right _ _)
    dsimp [F]
    rw [abs_mul]
    exact mul_le_mul hψz hkz (abs_nonneg _) hM0
  letI instCapacityKEMMPhaseCompactFinite : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hK.measure_lt_top⟩
  letI instCapacityKEMMProductFinite : IsFiniteMeasure ((volume.restrict K).prod μ) := inferInstance
  have hproductFinite : IsFiniteMeasure ((volume.prod μ).restrict (K ×ˢ Set.univ)) := by
    rw [← Measure.prod_restrict]
    infer_instance
  have hproductMemLp : MemLp F (2 : ℝ≥0∞)
      ((volume.prod μ).restrict (K ×ˢ Set.univ)) := by
    exact MemLp.of_bound hFcont.aestronglyMeasurable.restrict (M * max 0 B) hFbound
  have hproductIntOn : IntegrableOn F (K ×ˢ Set.univ) (volume.prod μ) := by
    letI instCapacityKEMMProductFinite' :
        IsFiniteMeasure ((volume.prod μ).restrict (K ×ˢ Set.univ)) := hproductFinite
    change Integrable F ((volume.prod μ).restrict (K ×ˢ Set.univ))
    exact hproductMemLp.integrable (by norm_num)
  have hproductInt : Integrable F (volume.prod μ) :=
    (integrableOn_iff_integrable_of_support_subset hFsupport).mp hproductIntOn
  have hswap :
      (∫ y, ∫ x, F (x,y) ∂volume ∂μ) =
        ∫ x, ∫ y, F (x,y) ∂μ ∂volume :=
    (integral_prod_symm F hproductInt).symm.trans (integral_prod F hproductInt)
  have hfactor (x : GKEK.Phase d) :
      (∫ y, F (x,y) ∂μ) = ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ) := by
    dsimp [F]
    rw [integral_const_mul]
  have htargetInt : Integrable (fun x : GKEK.Phase d => ψ x *
      (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ)) volume := by
    have hinner := hproductInt.swap.integral_prod_right
    exact hinner.congr (Filter.Eventually.of_forall (fun x => by
      simpa [Function.comp_def] using hfactor x))
  refine ⟨htargetInt, ?_⟩
  calc
    (∫ y, (∫ x, ψ x * k (x-y.1) ∂volume) ∂μ) =
        ∫ y, ∫ x, F (x,y) ∂volume ∂μ := by
      apply integral_congr_ae
      filter_upwards with y
      rfl
    _ = ∫ x, ∫ y, F (x,y) ∂μ ∂volume := hswap
    _ = ∫ x, ψ x *
        (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k (x-y.1) ∂μ) ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      exact hfactor x

set_option linter.unusedVariables false in
/-- The mollified measure pairing converges to the original signed pairing (the measure pairing step
in the proof of Lemma (ca:lem:kinetic-energy)). -/
theorem kineticEnergyMeasurePairing
    {d : ℕ} (dpos : 1 ≤ d) (U : GKEK.Pos d → ℝ)
    (hUlip : LocallyLipschitz U) (hU0 : ∀ q, 0 ≤ U q)
    (hUconf : ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ q, c * ‖q‖ ^ 2 - C ≤ U q)
    (γ ε : ℝ) (hγ : 0 < γ) (hε : 0 < ε)
    (u : GKEK.Phase d → ℝ) (hu : Continuous u)
    (hbounded : ∃ C : ℝ, ∀ x, |u x| ≤ C)
    (σ : GKEK.SignedRadonMeasureOn Set.univ)
    (hσ : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn σ)
    (ν : GKEK.SignedRadonMeasureOn Set.univ)
    (hνfinite : GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn ν)
    (hν : ∀ φ, GKEK.IsPhaseTest φ →
      GKEK.signedRadonPairing σ (fun x => φ x / GKEK.gibbsDensity U ε x) =
        GKEK.signedRadonPairing ν φ)
    (φ₀ : GKEK.Phase d → ℝ) (hφ₀ : GKEK.Internal.Cauchy.IsPhaseMollifier φ₀)
    (φ : ℝ → GKEK.Phase d → ℝ)
    (hφfixed : ∀ δ (hδ : 0 < δ) x,
      φ δ x = GKEK.Internal.Cauchy.phaseMollifier φ₀ ⟨δ, hδ⟩ x)
    (hφ : ∀ δ, 0 < δ → GKEK.IsPhaseTest (φ δ))
    (hφeven : ∀ δ, 0 < δ → ∀ x, φ δ (-x) = φ δ x)
    (hφunit : ∀ δ, 0 < δ → ∫ x, φ δ x ∂volume = 1)
    (hφsupp : ∀ δ, 0 < δ → tsupport (φ δ) ⊆ closedBall 0 δ) :
    ∀ χ, GKEK.IsPhaseTest χ →
      Tendsto
        (fun δ : ℝ => ∫ x,
          χ x * (∫ y, u (x-y) * φ δ y ∂volume) * GKEK.gibbsDensity U ε x *
            ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.positive) -
              (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.negative)) ∂volume)
        (nhdsWithin 0 (Ioi 0))
        (𝓝 (GKEK.signedRadonPairing σ (fun x => χ x * u x))) := by
  intro χ hχ
  classical
  let ρ : GKEK.Phase d → ℝ := GKEK.gibbsDensity U ε
  have hUcont : Continuous U := hUlip.continuous
  have hρcont : Continuous ρ := by
    have hUq : Continuous (fun x : GKEK.Phase d => U x.q) := by
      exact hUcont.comp (WithLp.continuous_fst 2 (GKEK.Pos d) (GKEK.Pos d))
    have hp : Continuous (fun x : GKEK.Phase d => ‖x.p‖) := by
      exact continuous_norm.comp (WithLp.continuous_snd 2 (GKEK.Pos d) (GKEK.Pos d))
    have hkin : Continuous (fun x : GKEK.Phase d => ‖x.p‖ ^ 2 / 2) :=
      ((continuous_pow 2).comp hp).div_const 2
    have hham : Continuous (fun x : GKEK.Phase d => U x.q + ‖x.p‖ ^ 2 / 2) :=
      hUq.add hkin
    have hexp : Continuous (fun y : ℝ => Real.exp (-y / ε)) := by fun_prop
    change Continuous (fun x : GKEK.Phase d =>
      Real.exp (-(U x.q + ‖x.p‖ ^ 2 / 2) / ε))
    exact hexp.comp hham
  have hρpos (x : GKEK.Phase d) : 0 < ρ x := by
    change 0 < GKEK.gibbsDensity U ε x
    rw [GKEK.gibbsDensity]
    exact Real.exp_pos _
  have hρinv : Continuous (fun x => (ρ x)⁻¹) :=
    hρcont.inv₀ (fun x => (hρpos x).ne')
  let l : Filter ℝ := nhdsWithin 0 (Ioi 0)
  let k : ℝ → GKEK.Phase d → ℝ := φ
  have hkNonneg : ∀ δ, 0 < δ → ∀ x, 0 ≤ k δ x := by
    intro δ hδ x
    change 0 ≤ φ δ x
    rw [hφfixed δ hδ x, GKEK.Internal.Cauchy.phaseMollifier]
    exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ.le) _) (hφ₀.2.1 _)
  have hkIntegral : ∀ δ, 0 < δ → ∫ x, k δ x ∂volume = 1 := hφunit
  have hkSupport : ∀ δ, 0 < δ → tsupport (k δ) ⊆ Metric.closedBall 0 δ := hφsupp
  let uδ : ℝ → GKEK.Phase d → ℝ := fun δ x => ∫ y, u (x-y) * k δ y ∂volume
  have huδcont (δ : ℝ) (hδ : 0 < δ) : Continuous (uδ δ) := by
    have htest := hφ δ hδ
    have hconv : Continuous ((k δ) ⋆ u) := by
      exact htest.2.continuous_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) htest.1.continuous hu.locallyIntegrable
    have heq : uδ δ = fun x => ((k δ) ⋆ u) x := by
      funext x
      dsimp [uδ]
      rw [convolution_def]
      apply integral_congr_ae
      filter_upwards with y
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact hconv
  have hχcompact : IsCompact (tsupport χ) := hχ.2
  let K : Set (GKEK.Phase d) :=
    Metric.closedBall (0 : GKEK.Phase d) (1 : ℝ) + tsupport χ
  have hK : IsCompact K := (isCompact_closedBall (0 : GKEK.Phase d) (1 : ℝ)).add hχcompact
  let K' : Set (GKEK.Phase d) := Metric.cthickening 1 K
  have hK' : IsCompact K' := hK.cthickening
  have huδuniform : TendstoUniformlyOn uδ u l K' :=
    kineticEnergyMeasurePairing_uniformMollification u hu K' hK' k hkNonneg hkIntegral hkSupport
  let a : GKEK.Phase d → ℝ := fun x => χ x * u x * ρ x
  let aδ : ℝ → GKEK.Phase d → ℝ := fun δ x => χ x * uδ δ x * ρ x
  have haδcont (δ : ℝ) (hδ : 0 < δ) : Continuous (aδ δ) :=
    (hχ.1.continuous.mul (huδcont δ hδ)).mul hρcont
  have haδsupport (δ : ℝ) : Function.support (aδ δ) ⊆ Function.support χ := by
    intro x hx
    change aδ δ x ≠ 0 at hx
    by_contra hχx
    have hχzero : χ x = 0 := by
      by_contra hne
      exact hχx (by simpa [Function.mem_support] using hne)
    apply hx
    simp [aδ, hχzero]
  have haδcompact (δ : ℝ) : HasCompactSupport (aδ δ) :=
    HasCompactSupport.of_support_subset_isCompact hχcompact
      ((haδsupport δ).trans subset_closure)
  have hmultBound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K', |χ x * ρ x| ≤ C := by
    have hcont : Continuous (fun x : GKEK.Phase d => |χ x * ρ x|) :=
      continuous_abs.comp (hχ.1.continuous.mul hρcont)
    have himage : IsCompact ((fun x : GKEK.Phase d => |χ x * ρ x|) '' K') :=
      hK'.image hcont
    obtain ⟨M, hM⟩ := himage.bddAbove
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro x hx
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  obtain ⟨Cχρ, hCχρ, hχρbound⟩ := hmultBound
  have haδuniform : TendstoUniformlyOn aδ a l K' := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro η hη
    have hclose := Metric.tendstoUniformlyOn_iff.mp huδuniform
      (η / (Cχρ + 1)) (by positivity)
    filter_upwards [hclose] with δ hclose x hx
    have hdiff : |uδ δ x - u x| < η / (Cχρ + 1) := by
      simpa [Real.dist_eq, abs_sub_comm] using hclose x hx
    have hfactor :
        a x - aδ δ x = (χ x * ρ x) * (u x - uδ δ x) := by
      dsimp [aδ, a]
      ring
    have hdist : dist (a x) (aδ δ x) =
        |χ x * ρ x| * |uδ δ x - u x| := by
      rw [Real.dist_eq, hfactor, abs_mul]
      rw [abs_sub_comm]
    rw [hdist]
    calc
      |χ x * ρ x| * |uδ δ x - u x| ≤ (Cχρ + 1) * |uδ δ x - u x| := by
        have hbound := le_trans (hχρbound x hx) (le_add_of_nonneg_right zero_le_one)
        exact mul_le_mul_of_nonneg_right hbound
          (abs_nonneg _)
      _ < η := by
        calc
          (Cχρ + 1) * |uδ δ x - u x| < (Cχρ + 1) * (η / (Cχρ + 1)) :=
            mul_lt_mul_of_pos_left hdiff (by linarith)
          _ = η := by field_simp
  let ψδ : ℝ → GKEK.Phase d → ℝ := fun δ x => ((k δ) ⋆ (aδ δ)) x
  have hψuniform : TendstoUniformlyOn ψδ a l K := by
    simpa [ψδ, convolution_def, mul_comm] using
      kineticEnergyMeasurePairing_uniformPerturbation a
        ((hχ.1.continuous.mul hu).mul hρcont) K hK aδ haδcont haδuniform
        k hkNonneg hkIntegral hkSupport
  have hψtest (δ : ℝ) (hδ : 0 < δ) : GKEK.IsPhaseTest (ψδ δ) := by
    have htest := hφ δ hδ
    refine ⟨?_, ?_⟩
    · simpa [ψδ] using htest.2.contDiff_convolution_left
        (ContinuousLinearMap.lsmul ℝ ℝ) htest.1
        (haδcont δ hδ).locallyIntegrable
    · simpa [ψδ] using htest.2.convolution
        (ContinuousLinearMap.lsmul ℝ ℝ) (haδcompact δ)
  have hψsupport (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
      Function.support (ψδ δ) ⊆ K := by
    have hkernel : Function.support (k δ) ⊆
        Metric.closedBall (0 : GKEK.Phase d) (1 : ℝ) := by
      intro x hx
      have hts : x ∈ tsupport (k δ) := subset_closure hx
      exact Metric.closedBall_subset_closedBall hδ1 (hkSupport δ hδ hts)
    have hconv := MeasureTheory.support_convolution_subset
      (ContinuousLinearMap.lsmul ℝ ℝ :
        ℝ →L[ℝ] ℝ →L[ℝ] ℝ) (f := k δ) (g := aδ δ) (μ := volume)
    intro x hx
    have hxsum : x ∈ Function.support (k δ) + Function.support (aδ δ) := hconv hx
    rcases hxsum with ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hkernel hy, z, (haδsupport δ).trans subset_closure hz, rfl⟩
  have hρinvBound : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, |(ρ x)⁻¹| ≤ B := by
    have hcont : Continuous (fun x : GKEK.Phase d => |(ρ x)⁻¹|) :=
      continuous_abs.comp hρinv
    have himage : IsCompact ((fun x : GKEK.Phase d => |(ρ x)⁻¹|) '' K) :=
      hK.image hcont
    obtain ⟨M, hM⟩ := himage.bddAbove
    refine ⟨max 0 M, le_max_left _ _, ?_⟩
    intro x hx
    exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  obtain ⟨Bρ, hBρ, hρbound⟩ := hρinvBound
  let f : GKEK.Phase d → ℝ := fun x => χ x * u x
  let F : ℝ → GKEK.Phase d → ℝ := fun δ x => ψδ δ x / ρ x
  have hquotUniform : TendstoUniformlyOn F f l Set.univ := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro η hη
    have hclose := Metric.tendstoUniformlyOn_iff.mp hψuniform
      (η / (Bρ + 1)) (by positivity)
    have hδsmall : ∀ᶠ δ : ℝ in l, δ ≤ 1 := by
      have hIio : ∀ᶠ δ : ℝ in nhds 0, δ ∈ Iio (1 : ℝ) := Iio_mem_nhds (by norm_num)
      have h' : ∀ᶠ δ : ℝ in nhds 0, δ < 1 := by simpa only [mem_Iio] using hIio
      exact (h'.filter_mono nhdsWithin_le_nhds).mono (fun _ h => le_of_lt h)
    filter_upwards [hclose, hδsmall, self_mem_nhdsWithin] with δ hclose hδsmall hδpos x _
    by_cases hx : x ∈ K
    · have hdiff : |ψδ δ x - a x| < η / (Bρ + 1) := by
        simpa [Real.dist_eq, abs_sub_comm] using hclose x hx
      have hquot : F δ x - f x = (ψδ δ x - a x) * (ρ x)⁻¹ := by
        dsimp [F, f, a]
        field_simp [ne_of_gt (hρpos x)]
      have hdist : dist (f x) (F δ x) =
          |ψδ δ x - a x| * |(ρ x)⁻¹| := by
        rw [Real.dist_eq, abs_sub_comm, hquot, abs_mul]
      rw [hdist]
      calc
        |ψδ δ x - a x| * |(ρ x)⁻¹| ≤ (η / (Bρ + 1)) * |(ρ x)⁻¹| :=
          mul_le_mul_of_nonneg_right hdiff.le (abs_nonneg _)
        _ ≤ (η / (Bρ + 1)) * Bρ :=
          mul_le_mul_of_nonneg_left (hρbound x hx) (by positivity)
        _ < η := by
          have hden : 0 < Bρ + 1 := by linarith
          have hfrac : Bρ / (Bρ + 1) < 1 := (div_lt_one hden).2 (by linarith)
          calc
            (η / (Bρ + 1)) * Bρ = η * (Bρ / (Bρ + 1)) := by ring
            _ < η * 1 := mul_lt_mul_of_pos_left hfrac hη
            _ = η := by ring
    · have hψzero : ψδ δ x = 0 := by
        have hxnot : x ∉ Function.support (ψδ δ) :=
          fun h => hx (hψsupport δ hδpos hδsmall h)
        by_contra hne
        exact hxnot (by simpa [Function.mem_support] using hne)
      have hχzero : χ x = 0 := by
        have hxnot : x ∉ Function.support χ := by
          intro hxχ
          apply hx
          exact ⟨0, by simp, x, subset_closure hxχ, by simp⟩
        by_contra hne
        exact hxnot (by simpa [Function.mem_support] using hne)
      simpa [F, f, hψzero, hχzero] using hη
  have hσmass :=
    GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top σ hσ
  have hνmass :=
    GKEK.IsFiniteCompactlySupportedSignedRadonMeasureOn.measure_univ_lt_top ν hνfinite
  letI instCapacityMeasurePairingSigmaPositiveFinite : IsFiniteMeasure σ.positive := ⟨hσmass.1⟩
  letI instCapacityMeasurePairingSigmaNegativeFinite : IsFiniteMeasure σ.negative := ⟨hσmass.2⟩
  letI instCapacityMeasurePairingNuPositiveFinite : IsFiniteMeasure ν.positive := ⟨hνmass.1⟩
  letI instCapacityMeasurePairingNuNegativeFinite : IsFiniteMeasure ν.negative := ⟨hνmass.2⟩
  let fpos : {x : GKEK.Phase d // x ∈ Set.univ} → ℝ := fun x => f x.1
  let Fpos : ℝ → {x : GKEK.Phase d // x ∈ Set.univ} → ℝ := fun δ x => F δ x.1
  have hfcont : Continuous f := hχ.1.continuous.mul hu
  have hfcompact : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact hχcompact
    intro x hx
    by_contra hχx
    have hχzero : χ x = 0 := by
      by_contra hne
      exact hχx (subset_closure (by simpa [Function.mem_support] using hne))
    apply hx
    simp [f, hχzero]
  have hfbound := kineticEnergyMeasurePairing_compactBound f hfcont hfcompact
  obtain ⟨Cf, hCf, hfbound⟩ := hfbound
  have hfposInt : Integrable fpos σ.positive := by
    apply kineticEnergyMeasurePairing_integrableBounded fpos
      (hfcont.comp continuous_subtype_val).aestronglyMeasurable Cf
    intro x
    exact hfbound x.1
  have hFcont (δ : ℝ) (hδ : 0 < δ) : Continuous (F δ) := by
    exact (hψtest δ hδ).1.continuous.div hρcont (fun x => (hρpos x).ne')
  have hFcompact (δ : ℝ) (hδ : 0 < δ) : HasCompactSupport (F δ) := by
    apply HasCompactSupport.of_support_subset_isCompact (hψtest δ hδ).2
    intro x hx
    by_contra hψx
    have hψzero : ψδ δ x = 0 := by
      by_contra hne
      exact hψx (subset_closure (by simpa [Function.mem_support] using hne))
    apply hx
    simp [F, hψzero]
  have hFposInt : ∀ᶠ δ in l, Integrable (Fpos δ) σ.positive := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hbound := kineticEnergyMeasurePairing_compactBound (F δ) (hFcont δ hδ)
      (hFcompact δ hδ)
    obtain ⟨CF, hCF, hFbound⟩ := hbound
    apply kineticEnergyMeasurePairing_integrableBounded (Fpos δ)
      ((hFcont δ hδ).comp continuous_subtype_val).aestronglyMeasurable CF
    intro x
    exact hFbound x.1
  have hUniformPos : TendstoUniformlyOn Fpos fpos l Set.univ := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro η hη
    have hclose := Metric.tendstoUniformlyOn_iff.mp hquotUniform η hη
    filter_upwards [hclose] with δ hδ x _
    exact hδ x.1 (by simp)
  have hσpos := kineticEnergyMeasurePairing_integralUniformLimit
    fpos Fpos hfposInt hFposInt hUniformPos
  let fneg : {x : GKEK.Phase d // x ∈ Set.univ} → ℝ := fun x => f x.1
  let Fneg : ℝ → {x : GKEK.Phase d // x ∈ Set.univ} → ℝ := fun δ x => F δ x.1
  have hfnegInt : Integrable fneg σ.negative := by
    apply kineticEnergyMeasurePairing_integrableBounded fneg
      (hfcont.comp continuous_subtype_val).aestronglyMeasurable Cf
    intro x
    exact hfbound x.1
  have hFnegInt : ∀ᶠ δ in l, Integrable (Fneg δ) σ.negative := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hbound := kineticEnergyMeasurePairing_compactBound (F δ) (hFcont δ hδ)
      (hFcompact δ hδ)
    obtain ⟨CF, hCF, hFbound⟩ := hbound
    apply kineticEnergyMeasurePairing_integrableBounded (Fneg δ)
      ((hFcont δ hδ).comp continuous_subtype_val).aestronglyMeasurable CF
    intro x
    exact hFbound x.1
  have hUniformNeg : TendstoUniformlyOn Fneg fneg l Set.univ := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro η hη
    have hclose := Metric.tendstoUniformlyOn_iff.mp hquotUniform η hη
    filter_upwards [hclose] with δ hδ x _
    exact hδ x.1 (by simp)
  have hσneg := kineticEnergyMeasurePairing_integralUniformLimit
    fneg Fneg hfnegInt hFnegInt hUniformNeg
  have hσlimit : Tendsto (fun δ => GKEK.signedRadonPairing σ (F δ)) l
      (𝓝 (GKEK.signedRadonPairing σ f)) := by
    simpa [GKEK.signedRadonPairing, fpos, Fpos, fneg, Fneg] using hσpos.sub hσneg
  have hkernelBound (δ : ℝ) (hδ : 0 < δ) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |k δ x| ≤ B := by
    have htest := hφ δ hδ
    exact kineticEnergyMeasurePairing_compactBound (k δ) htest.1.continuous htest.2
  have hpairingIdentity (δ : ℝ) (hδ : 0 < δ) :
      (∫ x,
        χ x * (∫ y, u (x-y) * k δ y ∂volume) * ρ x *
          ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              k δ (x-y.1) ∂ν.positive) -
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              k δ (x-y.1) ∂ν.negative)) ∂volume) =
      GKEK.signedRadonPairing σ (F δ) := by
    have htest := hψtest δ hδ
    have hkernelTest := hφ δ hδ
    obtain ⟨B, hB, hBbound⟩ := hkernelBound δ hδ
    have hpos := kineticEnergyMeasurePairing_singleConvolutionPairing
      ν.positive (k δ) (aδ δ) hkernelTest.1.continuous (haδcont δ hδ) (haδcompact δ)
      B hBbound
    have hneg := kineticEnergyMeasurePairing_singleConvolutionPairing
      ν.negative (k δ) (aδ δ) hkernelTest.1.continuous (haδcont δ hδ) (haδcompact δ)
      B hBbound
    have hψformula (y : {y : GKEK.Phase d // y ∈ Set.univ}) :
        ψδ δ y.1 = ∫ x, aδ δ x * k δ (x-y.1) ∂volume := by
      have hconv := MeasureTheory.convolution_eq_swap
        (ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ)
        (f := k δ) (g := aδ δ) (x := y.1) (μ := volume)
      calc
        ψδ δ y.1 = ∫ x, k δ (y.1-x) * aδ δ x ∂volume := by
          dsimp [ψδ]
          exact hconv
        _ = ∫ x, aδ δ x * k δ (x-y.1) ∂volume := by
          apply integral_congr_ae
          filter_upwards with x
          have heven : k δ (-(x-y.1)) = k δ (x-y.1) := by
            simpa [k] using hφeven δ hδ (x-y.1)
          rw [show y.1 - x = -(x-y.1) by abel, heven]
          ring
    have hposEq :
        ∫ x, aδ δ x *
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.positive)
          ∂volume = ∫ y, ψδ δ y.1 ∂ν.positive := by
      calc
        ∫ x, aδ δ x *
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.positive)
            ∂volume =
          ∫ y, (∫ x, aδ δ x * k δ (x-y.1) ∂volume) ∂ν.positive := hpos.2.symm
        _ = ∫ y, ψδ δ y.1 ∂ν.positive := by
          apply integral_congr_ae
          filter_upwards with y
          exact hψformula y |>.symm
    have hnegEq :
        ∫ x, aδ δ x *
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.negative)
          ∂volume = ∫ y, ψδ δ y.1 ∂ν.negative := by
      calc
        ∫ x, aδ δ x *
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.negative)
            ∂volume =
          ∫ y, (∫ x, aδ δ x * k δ (x-y.1) ∂volume) ∂ν.negative := hneg.2.symm
        _ = ∫ y, ψδ δ y.1 ∂ν.negative := by
          apply integral_congr_ae
          filter_upwards with y
          exact hψformula y |>.symm
    have hsourceInt : Integrable (fun x : GKEK.Phase d =>
        aδ δ x *
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.positive)) volume :=
      hpos.1
    have hsourceIntNeg : Integrable (fun x : GKEK.Phase d =>
        aδ δ x *
          (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.negative)) volume :=
      hneg.1
    have hsourceSplit :
        (∫ x, aδ δ x *
          ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.positive) -
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.negative))
          ∂volume) =
          (∫ x, aδ δ x *
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.positive)
            ∂volume) -
          (∫ x, aδ δ x *
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.negative)
            ∂volume) := by
      rw [← integral_sub hsourceInt hsourceIntNeg]
      apply integral_congr_ae
      filter_upwards with x
      ring
    have htarget :
        (∫ x,
          χ x * (∫ y, u (x-y) * k δ y ∂volume) * ρ x *
            ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                k δ (x-y.1) ∂ν.positive) -
              (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                k δ (x-y.1) ∂ν.negative)) ∂volume) =
        ∫ x, aδ δ x *
          ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.positive) -
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ}, k δ (x-y.1) ∂ν.negative))
          ∂volume := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [aδ, uδ]
    rw [htarget, hsourceSplit, hposEq, hnegEq]
    unfold GKEK.signedRadonPairing
    have hνtest := hν (ψδ δ) htest
    exact hνtest.symm
  have hmainEq : ∀ᶠ δ in l,
      (∫ x,
        χ x * (∫ y, u (x-y) * φ δ y ∂volume) * ρ x *
          ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              φ δ (x-y.1) ∂ν.positive) -
            (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
              φ δ (x-y.1) ∂ν.negative)) ∂volume) =
      GKEK.signedRadonPairing σ (F δ) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδpos : 0 < δ := hδ
    simpa [k] using hpairingIdentity δ hδpos
  have hmainEq' : ∀ᶠ δ in l,
      GKEK.signedRadonPairing σ (F δ) =
        (∫ x,
          χ x * (∫ y, u (x-y) * φ δ y ∂volume) * ρ x *
            ((∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.positive) -
              (∫ y : {y : GKEK.Phase d // y ∈ Set.univ},
                φ δ (x-y.1) ∂ν.negative)) ∂volume) := by
    filter_upwards [hmainEq] with δ hδ
    exact hδ.symm
  have hmainLimit := Filter.Tendsto.congr' hmainEq' hσlimit
  simpa [f, F, ρ] using hmainLimit

end GKEK.Internal.Capacity
