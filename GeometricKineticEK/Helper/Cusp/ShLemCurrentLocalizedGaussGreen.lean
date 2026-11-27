/-
Copyright (c) 2026 Benny Avelin, Marçal Font i Elias. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benny Avelin, Marçal Font i Elias
-/
module

public import GeometricKineticEK.Helper.Cusp.Defs
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentHalfGaussian
public import GeometricKineticEK.Helper.Cusp.ShLemCurrentProjectDivergence
public import GeometricKineticEK.Helper.Std.StdGaussGreen
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenNormalField
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenBoundaryIntegrable
public import GeometricKineticEK.Helper.Std.StdGaussGreen.GaussGreenGlobalFluxIdentity

/-!
# Localized Gauss–Green identity for the selected saddle current

The localized gauss green step in the proof of Lemma (sh:lem:current). The continuous configuration
current is mollified, the divergence theorem is applied to the compactly supported smooth field
`ζ jₙ`, and the mollification limit is taken. The measure term is computed by Fubini, using that the
projected supports have positive distance from the boundary. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal ContDiff Convolution Gradient

namespace GKEK.Internal.Cusp

section LggGeneric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]



/-- Mollified current `q ↦ ∫ η(q - y) j(y) dy`. -/
private noncomputable def lggMollify (φ : ContDiffBump (0 : E)) (j : E → E) : E → E :=
  fun q => ∫ y, (φ.normed volume (q - y)) • j y

private theorem lggMollify_eq_conv (φ : ContDiffBump (0 : E)) (j : E → E) :
    lggMollify φ j = (φ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] j := by
  funext q
  rw [convolution_eq_swap]
  rfl

private theorem lggMollify_contDiff (φ : ContDiffBump (0 : E)) {j : E → E} (hj : Continuous j) :
    ContDiff ℝ ∞ (lggMollify φ j) := by
  rw [lggMollify_eq_conv]
  exact (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left _
    (φ.contDiff_normed (μ := volume))
    (hj.locallyIntegrable : LocallyIntegrable j volume)

private theorem lggMollify_hasFDerivAt (φ : ContDiffBump (0 : E)) {j : E → E}
    (hj : Continuous j) (q : E) :
    HasFDerivAt (lggMollify φ j)
      (∫ y, ContinuousLinearMap.precompL E (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
        (fderiv ℝ (φ.normed volume) (q - y)) (j y)) q := by
  rw [lggMollify_eq_conv]
  have := (φ.hasCompactSupport_normed (μ := volume)).hasFDerivAt_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) (φ.contDiff_normed (μ := volume))
    (hj.locallyIntegrable : LocallyIntegrable j volume) q
  rw [convolution_eq_swap] at this
  exact this


private theorem lggMollify_deriv_integrand_continuous (φ : ContDiffBump (0 : E)) {j : E → E}
    (hj : Continuous j) (q : E) :
    Continuous (fun y => ContinuousLinearMap.precompL E
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
        (fderiv ℝ (φ.normed volume) (q - y)) (j y)) := by
  have hd : Continuous (fderiv ℝ (φ.normed (volume : Measure E))) :=
    (φ.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  have h1 : Continuous (fun y => fderiv ℝ (φ.normed (volume : Measure E)) (q - y)) :=
    hd.comp (continuous_const.sub continuous_id)
  exact ((ContinuousLinearMap.precompL E
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)).continuous.comp h1).clm_apply hj


private theorem lggMollify_fderiv_apply (φ : ContDiffBump (0 : E)) {j : E → E}
    (hj : Continuous j) (q v : E) :
    fderiv ℝ (lggMollify φ j) q v =
      ∫ y, (fderiv ℝ (φ.normed volume) (q - y) v) • j y := by
  rw [(lggMollify_hasFDerivAt φ hj q).fderiv]
  have hint : Integrable (fun y => ContinuousLinearMap.precompL E
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)
        (fderiv ℝ (φ.normed volume) (q - y)) (j y)) volume := by
    refine (lggMollify_deriv_integrand_continuous φ hj q).integrable_of_hasCompactSupport ?_
    have hc : HasCompactSupport (fun y => fderiv ℝ (φ.normed (volume : Measure E)) (q - y)) := by
      have := ((φ.hasCompactSupport_normed (μ := volume)).fderiv ℝ)
      have h2 := this.comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft q))
      convert h2 using 1
      funext y
      simp [sub_eq_add_neg]
    refine hc.mono (fun y hy => ?_)
    intro h0
    apply hy
    simp [h0]
  rw [ContinuousLinearMap.integral_apply hint]
  rfl


private theorem lggMollify_fderiv_smul_integrable (φ : ContDiffBump (0 : E)) {j : E → E}
    (hj : Continuous j) (q v : E) :
    Integrable (fun y => (fderiv ℝ (φ.normed volume) (q - y) v) • j y) volume := by
  have hd : Continuous (fderiv ℝ (φ.normed (volume : Measure E))) :=
    (φ.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).continuous_fderiv (by simp)
  have h1 : Continuous (fun y => fderiv ℝ (φ.normed (volume : Measure E)) (q - y)) :=
    hd.comp (continuous_const.sub continuous_id)
  have hc : HasCompactSupport (fun y => fderiv ℝ (φ.normed (volume : Measure E)) (q - y)) := by
    have := ((φ.hasCompactSupport_normed (μ := volume)).fderiv ℝ)
    have h2 := this.comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft q))
    convert h2 using 1
    funext y
    simp [sub_eq_add_neg]
  refine (((h1.clm_apply continuous_const).smul hj)).integrable_of_hasCompactSupport ?_
  refine hc.mono (fun y hy => ?_)
  intro h0
  apply hy
  simp [h0]

private theorem lggMollify_trace (φ : ContDiffBump (0 : E)) {j : E → E}
    (hj : Continuous j) (q : E) :
    LinearMap.trace ℝ E (fderiv ℝ (lggMollify φ j) q).toLinearMap =
      ∫ y, fderiv ℝ (φ.normed volume) (q - y) (j y) := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  have hterm : ∀ i, inner ℝ (b i) ((fderiv ℝ (lggMollify φ j) q).toLinearMap (b i)) =
      ∫ y, fderiv ℝ (φ.normed volume) (q - y) (b i) * inner ℝ (b i) (j y) := by
    intro i
    simp only [ContinuousLinearMap.coe_coe]
    rw [lggMollify_fderiv_apply φ hj,
      ← integral_inner (lggMollify_fderiv_smul_integrable φ hj q (b i))]
    congr 1
    funext y
    rw [inner_smul_right]
  have hintg : ∀ i, Integrable (fun y => fderiv ℝ (φ.normed volume) (q - y) (b i) *
      inner ℝ (b i) (j y)) volume := by
    intro i
    have := (innerSL ℝ (b i)).integrable_comp (lggMollify_fderiv_smul_integrable φ hj q (b i))
    simpa [inner_smul_right] using this
  simp_rw [hterm]
  rw [← integral_finsetSum _ (fun i _ => hintg i)]
  congr 1
  funext y
  conv_rhs => rw [← b.sum_repr' (j y)]
  simp [map_sum, mul_comm]


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem lgg_fderiv_comp_const_sub (η : E → ℝ) (q y v : E)
    (h : DifferentiableAt ℝ η (q - y)) :
    fderiv ℝ (fun y => η (q - y)) y v = - fderiv ℝ η (q - y) v := by
  have h1 : HasFDerivAt (fun y => q - y) (-ContinuousLinearMap.id ℝ E) y := by
    simpa using (hasFDerivAt_id y).const_sub q
  have := h.hasFDerivAt.comp y h1
  have h2 : HasFDerivAt (fun y => η (q - y)) _ y := this
  rw [h2.fderiv]
  simp

private theorem lgg_mollifier_shift_contDiff (φ : ContDiffBump (0 : E)) (q : E) :
    ContDiff ℝ ∞ (fun y => φ.normed (volume : Measure E) (q - y)) :=
  (φ.contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id)

private theorem lgg_mollifier_shift_hasCompactSupport (φ : ContDiffBump (0 : E)) (q : E) :
    HasCompactSupport (fun y => φ.normed (volume : Measure E) (q - y)) := by
  have := (φ.hasCompactSupport_normed (μ := volume))
  have h2 := this.comp_homeomorph ((Homeomorph.neg E).trans (Homeomorph.addLeft q))
  convert h2 using 1
  funext y
  simp [sub_eq_add_neg]

/-- The divergence of the mollified current is the mollified. -/
private theorem lggMollify_trace_eq_measures (φ : ContDiffBump (0 : E)) {j : E → E}
    (hj : Continuous j)
    (α β : Measure E)
    (hdiv : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      -∫ q, inner ℝ (j q) (gradient f q) ∂volume = (∫ q, f q ∂α) - ∫ q, f q ∂β) (q : E) :
    LinearMap.trace ℝ E (fderiv ℝ (lggMollify φ j) q).toLinearMap =
      (∫ y, φ.normed (volume : Measure E) (q - y) ∂α) -
        ∫ y, φ.normed (volume : Measure E) (q - y) ∂β := by
  rw [lggMollify_trace φ hj q, ← hdiv _ (lgg_mollifier_shift_contDiff φ q)
    (lgg_mollifier_shift_hasCompactSupport φ q)]
  rw [← integral_neg]
  congr 1
  funext y
  have hη : Differentiable ℝ (φ.normed (volume : Measure E)) :=
    (φ.contDiff_normed (μ := volume) (n := (⊤ : ℕ∞))).differentiable (by simp)
  rw [real_inner_comm, inner_gradient_left, lgg_fderiv_comp_const_sub _ q y (j y) (hη _)]
  ring



omit [MeasurableSpace E] [BorelSpace E] in
private theorem lgg_trace_fderiv_fun_smul (ζ : E → ℝ) (m : E → E) (x : E)
    (hζ : DifferentiableAt ℝ ζ x) (hm : DifferentiableAt ℝ m x) :
    LinearMap.trace ℝ E (fderiv ℝ (fun y => ζ y • m y) x).toLinearMap =
      ζ x * LinearMap.trace ℝ E (fderiv ℝ m x).toLinearMap + fderiv ℝ ζ x (m x) := by
  rw [fderiv_fun_smul hζ hm]
  have : ((ζ x • fderiv ℝ m x + (fderiv ℝ ζ x).smulRight (m x) : E →L[ℝ] E)).toLinearMap =
      ζ x • (fderiv ℝ m x).toLinearMap + (fderiv ℝ ζ x).toLinearMap.smulRight (m x) := rfl
  rw [this, map_add, map_smul, LinearMap.trace_smulRight]
  rfl




/-- Fubini for the mollified source term. -/
private theorem lgg_fubini (φ : ContDiffBump (0 : E)) (O : Set E)
    (ζ : E → ℝ) (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (α : Measure E) [IsFiniteMeasure α] :
    Integrable (fun q => ζ q * ∫ y, φ.normed (volume : Measure E) (q - y) ∂α)
        (volume.restrict O) ∧
      ∫ q in O, ζ q * ∫ y, φ.normed (volume : Measure E) (q - y) ∂α =
        ∫ y, ∫ q in O, ζ q * φ.normed (volume : Measure E) (q - y) ∂volume ∂α ∧
      Integrable (fun y => ∫ q in O, ζ q * φ.normed (volume : Measure E) (q - y) ∂volume) α := by
  set η : E → ℝ := φ.normed (volume : Measure E) with hηdef
  have hηc : Continuous η := φ.continuous_normed
  have hηs : HasCompactSupport η := φ.hasCompactSupport_normed
  obtain ⟨Cζ, hCζ⟩ := hζ.bounded_above_of_compact_support hζc
  obtain ⟨Cη, hCη⟩ := hηc.bounded_above_of_compact_support hηs
  let F : E × E → ℝ := fun p => ζ p.1 * η (p.1 - p.2)
  have hFcont : Continuous F :=
    (hζ.comp continuous_fst).mul (hηc.comp (continuous_fst.sub continuous_snd))
  have hK : IsCompact (tsupport ζ) := hζc
  have hmeasK : MeasurableSet (tsupport ζ ×ˢ (univ : Set E)) :=
    (isClosed_tsupport ζ).measurableSet.prod MeasurableSet.univ
  have hfin : ((volume.restrict O).prod α) (tsupport ζ ×ˢ (univ : Set E)) < ⊤ := by
    rw [Measure.prod_prod]
    refine ENNReal.mul_lt_top ?_ (measure_lt_top _ _)
    exact lt_of_le_of_lt (Measure.restrict_apply_le _ _) hK.measure_lt_top
  have hFint : Integrable F ((volume.restrict O).prod α) := by
    refine Integrable.mono' (g := (tsupport ζ ×ˢ (univ : Set E)).indicator
      (fun _ => Cζ * Cη)) ?_ hFcont.aestronglyMeasurable ?_
    · exact (integrable_indicator_iff hmeasK).2 (integrableOn_const hfin.ne)
    · refine Filter.Eventually.of_forall (fun p => ?_)
      by_cases hp : p ∈ tsupport ζ ×ˢ (univ : Set E)
      · rw [indicator_of_mem hp]
        simp only [F, norm_mul]
        exact mul_le_mul (hCζ _) (hCη _) (norm_nonneg _) ((norm_nonneg _).trans (hCζ p.1))
      · rw [indicator_of_notMem hp]
        have : ζ p.1 = 0 := by
          by_contra h
          exact hp ⟨subset_tsupport _ h, mem_univ _⟩
        simp [F, this]
  refine ⟨?_, ?_, hFint.integral_prod_right⟩
  · have := hFint.integral_prod_left
    simpa only [F, integral_const_mul] using this
  · have h1 := integral_prod F hFint
    have h2 := integral_prod_symm F hFint
    simp only [F, integral_const_mul] at h1 h2
    rw [← h1, h2]


private theorem lgg_integral_shift_normed (φ : ContDiffBump (0 : E)) (y : E) :
    ∫ q, φ.normed (volume : Measure E) (q - y) = 1 := by
  rw [integral_sub_right_eq_self (fun q => φ.normed (volume : Measure E) q) y]
  exact φ.integral_normed

private theorem lgg_inner_bound (φ : ContDiffBump (0 : E)) (O : Set E) (ζ : E → ℝ) (Cζ : ℝ)
    (hCζ : ∀ q, ‖ζ q‖ ≤ Cζ) (y : E) :
    ‖∫ q in O, ζ q * φ.normed (volume : Measure E) (q - y) ∂volume‖ ≤ Cζ := by
  have hint : Integrable (fun q => Cζ * φ.normed (volume : Measure E) (q - y)) volume :=
    (φ.integrable_normed.comp_sub_right y).const_mul Cζ
  have hCnn : 0 ≤ Cζ := (norm_nonneg _).trans (hCζ 0)
  calc ‖∫ q in O, ζ q * φ.normed (volume : Measure E) (q - y) ∂volume‖
      ≤ ∫ q in O, Cζ * φ.normed (volume : Measure E) (q - y) ∂volume := by
        refine norm_integral_le_of_norm_le hint.integrableOn ?_
        refine Filter.Eventually.of_forall (fun q => ?_)
        rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed _)]
        exact mul_le_mul_of_nonneg_right (hCζ q) (φ.nonneg_normed _)
    _ ≤ ∫ q, Cζ * φ.normed (volume : Measure E) (q - y) ∂volume :=
        setIntegral_le_integral hint (Filter.Eventually.of_forall
          (fun q => mul_nonneg hCnn (φ.nonneg_normed _)))
    _ = Cζ := by rw [integral_const_mul, lgg_integral_shift_normed, mul_one]


/-- The shrinking family of mollifier bumps with `rOut = 1/(n+1)`. -/
private noncomputable def lggBump (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) : ContDiffBump (0 : E) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩

private theorem lggBump_rOut (n : ℕ) : (lggBump E n).rOut = 1 / ((n : ℝ) + 1) := rfl

private theorem lggBump_rOut_tendsto : Tendsto (fun n => (lggBump E n).rOut) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem lggBump_rOut_le_one (n : ℕ) : (lggBump E n).rOut ≤ 1 := by
  rw [lggBump_rOut]
  rw [div_le_one (by positivity)]
  linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]


private theorem lgg_inner_eq_convolution (φ : ContDiffBump (0 : E)) (ζ : E → ℝ) (y : E) :
    ∫ q, ζ q * φ.normed (volume : Measure E) (q - y) =
      (φ.normed (volume : Measure E) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] ζ) y := by
  rw [convolution_eq_swap]
  congr 1
  funext q
  rw [← neg_sub, φ.normed_neg]
  simp [mul_comm]

private theorem lgg_measure_tendsto_inside (O : Set E) (hO : IsOpen O)
    (ζ : E → ℝ) (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (α : Measure E) [IsFiniteMeasure α]
    (KA : Set E) (hKA : IsCompact KA) (hKAO : KA ⊆ O) (hα : α KAᶜ = 0) :
    Tendsto (fun n => ∫ q in O, ζ q *
        ∫ y, (lggBump E n).normed (volume : Measure E) (q - y) ∂α) atTop
      (𝓝 (∫ y, ζ y ∂α)) := by
  obtain ⟨Cζ, hCζ⟩ := hζ.bounded_above_of_compact_support hζc
  obtain ⟨r, hr, hrO⟩ := hKA.exists_cthickening_subset_open hO hKAO
  have hfub := fun n => lgg_fubini (lggBump E n) O ζ hζ hζc α
  simp_rw [fun n => (hfub n).2.1]
  have hae : ∀ᵐ y ∂α, y ∈ KA := by
    rw [ae_iff]; exact hα
  refine tendsto_integral_of_dominated_convergence (fun _ => Cζ)
    (fun n => (hfub n).2.2.aestronglyMeasurable) (integrable_const Cζ)
    (fun n => Filter.Eventually.of_forall (fun y => lgg_inner_bound _ O ζ Cζ hCζ y)) ?_
  filter_upwards [hae] with y hy
  have hev : ∀ᶠ n in atTop, (lggBump E n).rOut < r :=
    lggBump_rOut_tendsto.eventually (gt_mem_nhds hr)
  have hconv := ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure E)) (φ := lggBump E) (l := atTop) lggBump_rOut_tendsto hζ y
  refine hconv.congr' ?_
  filter_upwards [hev] with n hn
  rw [← lgg_inner_eq_convolution]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hzero : (lggBump E n).normed (volume : Measure E) (q - y) = 0 := by
    by_contra hne
    have hsupp : q - y ∈ Function.support ((lggBump E n).normed (volume : Measure E)) := hne
    rw [ContDiffBump.support_normed_eq] at hsupp
    have hd : dist q y < (lggBump E n).rOut := by
      simpa [dist_eq_norm] using hsupp
    exact hq (hrO (Metric.mem_cthickening_of_dist_le q y r KA hy
      ((hd.trans hn).le)))
  simp [hzero]


private theorem lgg_measure_eventually_zero_outside (O : Set E)
    (ζ : E → ℝ) (hζ : Continuous ζ) (hζc : HasCompactSupport ζ)
    (β : Measure E) [IsFiniteMeasure β]
    (KB : Set E) (hKB : IsCompact KB) (hKBO : KB ⊆ (closure O)ᶜ) (hβ : β KBᶜ = 0) :
    ∀ᶠ n in atTop, ∫ q in O, ζ q *
        ∫ y, (lggBump E n).normed (volume : Measure E) (q - y) ∂β = 0 := by
  obtain ⟨r, hr, hrO⟩ := hKB.exists_cthickening_subset_open
    (isClosed_closure (s := O)).isOpen_compl hKBO
  have hae : ∀ᵐ y ∂β, y ∈ KB := by
    rw [ae_iff]; exact hβ
  filter_upwards [(lggBump_rOut_tendsto (E := E)).eventually (gt_mem_nhds hr)] with n hn
  rw [(lgg_fubini (lggBump E n) O ζ hζ hζc β).2.1]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hae] with y hy
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro q hq
  have hzero : (lggBump E n).normed (volume : Measure E) (q - y) = 0 := by
    by_contra hne
    have hsupp : q - y ∈ Function.support ((lggBump E n).normed (volume : Measure E)) := hne
    rw [ContDiffBump.support_normed_eq] at hsupp
    have hd : dist q y < (lggBump E n).rOut := by
      simpa [dist_eq_norm] using hsupp
    exact hrO (Metric.mem_cthickening_of_dist_le q y r KB hy ((hd.trans hn).le))
      (subset_closure hq)
  simp [hzero]





private theorem lgg_mollify_norm_le {j : E → E} (hj : Continuous j) (K : Set E) (hK : IsCompact K) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ K, ‖lggMollify (lggBump E n) j x‖ ≤ M := by
  have hK' : IsCompact (cthickening 1 K) := hK.cthickening
  obtain ⟨C, hC⟩ := hK'.exists_bound_of_continuousOn hj.continuousOn
  refine ⟨3 * max C 0, by positivity, fun n x hx => ?_⟩
  have hxK : x ∈ cthickening 1 K := self_subset_cthickening _ hx
  have hdist : dist (lggMollify (lggBump E n) j x) (j x) ≤ 2 * max C 0 := by
    rw [lggMollify_eq_conv]
    refine ContDiffBump.dist_normed_convolution_le (μ := (volume : Measure E))
      (hj.aestronglyMeasurable) (fun y hy => ?_)
    have hy' : y ∈ cthickening 1 K := by
      refine mem_cthickening_of_dist_le y x 1 K hx ?_
      have : dist y x < (lggBump E n).rOut := hy
      exact (this.trans_le (lggBump_rOut_le_one n)).le
    calc dist (j y) (j x) ≤ ‖j y‖ + ‖j x‖ := dist_le_norm_add_norm _ _
      _ ≤ max C 0 + max C 0 := add_le_add ((hC y hy').trans (le_max_left _ _))
          ((hC x hxK).trans (le_max_left _ _))
      _ = 2 * max C 0 := by ring
  calc ‖lggMollify (lggBump E n) j x‖ ≤ ‖j x‖ + dist (lggMollify (lggBump E n) j x) (j x) := by
        rw [dist_eq_norm]; exact norm_le_insert' _ _
    _ ≤ max C 0 + 2 * max C 0 := add_le_add ((hC x hxK).trans (le_max_left _ _)) hdist
    _ = 3 * max C 0 := by ring

private theorem lgg_mollify_tendsto {j : E → E} (hj : Continuous j) (x : E) :
    Tendsto (fun n => lggMollify (lggBump E n) j x) atTop (𝓝 (j x)) := by
  simp_rw [lggMollify_eq_conv]
  exact ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure E)) (φ := lggBump E) (l := atTop) lggBump_rOut_tendsto hj x


/-- `ν` is the chart outward unit normal on the frontier of `O`: unit length, and equal to the
normalized `(1, -∇h)` of every one-sided `C¹` chart (the conclusion of
`GKEK.Internal.Std.gaussGreenNormalField`). -/
private def LggNormalField {m : ℕ} (O : Set E) (ν : E → E) : Prop :=
  ∀ x ∈ frontier O, ‖ν x‖ = 1 ∧
    ∀ (Ψ : E ≃ᵃⁱ[ℝ] GKEK.Chart m)
      (h : EuclideanSpace ℝ (Fin m) → ℝ) (V : Set E),
      V ∈ 𝓝 x → ContDiff ℝ 1 h →
      (∀ y ∈ V,
        (y ∈ O ↔ (WithLp.ofLp (Ψ y)).1 < h (WithLp.ofLp (Ψ y)).2) ∧
        (y ∈ frontier O ↔ (WithLp.ofLp (Ψ y)).1 = h (WithLp.ofLp (Ψ y)).2)) →
      ν x = ‖Ψ.linear.symm
          (WithLp.toLp 2 ((1 : ℝ), -gradient h (WithLp.ofLp (Ψ x)).2))‖⁻¹ •
        Ψ.linear.symm (WithLp.toLp 2 ((1 : ℝ),
          -gradient h (WithLp.ofLp (Ψ x)).2))

/-- A smooth compactly supported function has integrable absolute value over the boundary of a
`C¹` domain (local finiteness of the boundary area). -/
private theorem lgg_boundary_abs_integrable {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (O : Set E) (hO : GKEK.IsC1Domain O hm) (ν : E → E) (hν : LggNormalField (m := m) O ν)
    (ζ : E → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    IntegrableOn (fun x => ‖ζ x‖) (frontier O) μHE[m] := by
  classical
  let b := stdOrthonormalBasis ℝ E
  have hX : ∀ i, ContDiff ℝ 1 (fun x => ζ x • b i) := fun i =>
    ((hζ.smul contDiff_const).of_le (by simp))
  have hXs : ∀ i, HasCompactSupport (fun x => ζ x • b i) := fun i =>
    hζc.smul_right
  have hi : ∀ i, IntegrableOn (fun x => inner ℝ (ζ x • b i) (ν x)) (frontier O) μHE[m] :=
    fun i => GKEK.Internal.Std.gaussGreenBoundaryIntegrable hm O hO (fun x => ζ x • b i)
      (hX i) (hXs i) ν (fun x hx => (hν x hx).2)
  have hsum : IntegrableOn (fun x => ∑ i, ‖inner ℝ (ζ x • b i) (ν x)‖) (frontier O) μHE[m] :=
    integrable_finsetSum _ (fun i _ => (hi i).norm)
  refine hsum.mono' ?_ ?_
  · exact hζ.continuous.norm.aestronglyMeasurable
  · refine (ae_restrict_iff' isClosed_frontier.measurableSet).2
      (Filter.Eventually.of_forall (fun x hx => ?_))
    have h1 : ‖ν x‖ ≤ ∑ i, ‖inner ℝ (b i) (ν x)‖ := by
      calc ‖ν x‖ = ‖∑ i, inner ℝ (b i) (ν x) • b i‖ := by rw [b.sum_repr']
        _ ≤ ∑ i, ‖inner ℝ (b i) (ν x) • b i‖ := norm_sum_le _ _
        _ = ∑ i, ‖inner ℝ (b i) (ν x)‖ := by simp [norm_smul]
    have h2 : ∑ i, ‖inner ℝ (ζ x • b i) (ν x)‖ = ‖ζ x‖ * ∑ i, ‖inner ℝ (b i) (ν x)‖ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [real_inner_smul_left, norm_mul]
    rw [h2]
    have := (hν x hx).1
    rw [norm_norm]
    calc ‖ζ x‖ = ‖ζ x‖ * ‖ν x‖ := by rw [this, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Compact support of `x ↦ fderiv ζ x (m x)`. -/
private theorem lgg_fderiv_apply_hasCompactSupport (ζ : E → ℝ) (hζc : HasCompactSupport ζ)
    (m : E → E) : HasCompactSupport (fun x => fderiv ℝ ζ x (m x)) := by
  refine (hζc.fderiv ℝ).mono (fun x hx => ?_)
  intro h0
  apply hx
  simp [h0]

/-- The identity of the divergence theorem for the compactly supported smooth field `ζ jₙ`. -/
private theorem lgg_step {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (O : Set E) (hO : GKEK.IsC1Domain O hm) (ν : E → E) (hν : LggNormalField (m := m) O ν)
    {j : E → E} (hj : Continuous j) (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (hdiv : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      -∫ q, inner ℝ (j q) (gradient f q) ∂volume = (∫ q, f q ∂α) - ∫ q, f q ∂β)
    (ζ : E → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) (φ : ContDiffBump (0 : E)) :
    ((∫ q in O, ζ q * ∫ y, φ.normed (volume : Measure E) (q - y) ∂α) -
        ∫ q in O, ζ q * ∫ y, φ.normed (volume : Measure E) (q - y) ∂β) +
      ∫ q in O, fderiv ℝ ζ q (lggMollify φ j q) =
    ∫ q in frontier O, ζ q * inner ℝ (lggMollify φ j q) (ν q) ∂μHE[m] := by
  have hmc : ContDiff ℝ ∞ (lggMollify φ j) := lggMollify_contDiff φ hj
  have hX : ContDiff ℝ 1 (fun x => ζ x • lggMollify φ j x) :=
    (hζ.smul hmc).of_le (by simp)
  have hXs : HasCompactSupport (fun x => ζ x • lggMollify φ j x) :=
    hζc.smul_right
  have hGG := GKEK.Internal.Std.gaussGreenGlobalFluxIdentity hm O hO _ hX hXs ν
    (fun x hx => (hν x hx).2)
  have htr : ∀ x, LinearMap.trace ℝ E (fderiv ℝ (fun y => ζ y • lggMollify φ j y) x).toLinearMap =
      ζ x * ((∫ y, φ.normed (volume : Measure E) (x - y) ∂α) -
        ∫ y, φ.normed (volume : Measure E) (x - y) ∂β) +
        fderiv ℝ ζ x (lggMollify φ j x) := by
    intro x
    rw [lgg_trace_fderiv_fun_smul ζ _ x (hζ.differentiable (by simp) x)
      (hmc.differentiable (by simp) x), lggMollify_trace_eq_measures φ hj α β hdiv x]
  simp_rw [htr] at hGG
  have hI1 := lgg_fubini φ O ζ hζ.continuous hζc α
  have hI2 := lgg_fubini φ O ζ hζ.continuous hζc β
  have hI3 : Integrable (fun x => fderiv ℝ ζ x (lggMollify φ j x)) (volume.restrict O) := by
    refine Continuous.integrable_of_hasCompactSupport ?_
      (lgg_fderiv_apply_hasCompactSupport ζ hζc _) |>.restrict
    exact ((hζ.continuous_fderiv (by simp)).clm_apply (hmc.continuous))
  have hsplit : ∀ x, ζ x * ((∫ y, φ.normed (volume : Measure E) (x - y) ∂α) -
        ∫ y, φ.normed (volume : Measure E) (x - y) ∂β) =
      ζ x * (∫ y, φ.normed (volume : Measure E) (x - y) ∂α) -
        ζ x * ∫ y, φ.normed (volume : Measure E) (x - y) ∂β := fun x => by ring
  simp_rw [hsplit] at hGG
  have hI12 : Integrable (fun q => ζ q * ∫ y, φ.normed (volume : Measure E) (q - y) ∂α -
      ζ q * ∫ y, φ.normed (volume : Measure E) (q - y) ∂β) (volume.restrict O) :=
    hI1.1.sub hI2.1
  have hsum := integral_add hI12 hI3
  rw [integral_sub hI1.1 hI2.1] at hsum
  rw [← hsum, hGG]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp [real_inner_smul_left]

/-- Volume term of the localized identity: convergence of the mollified integrals. -/
private theorem lgg_volume_tendsto (O : Set E) {j : E → E} (hj : Continuous j)
    (ζ : E → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    Tendsto (fun n => ∫ q in O, fderiv ℝ ζ q (lggMollify (lggBump E n) j q)) atTop
      (𝓝 (∫ q in O, fderiv ℝ ζ q (j q))) := by
  obtain ⟨M, hM0, hM⟩ := lgg_mollify_norm_le hj (tsupport ζ) hζc
  have hfd : Continuous (fderiv ℝ ζ) := hζ.continuous_fderiv (by simp)
  have hbound : Integrable (fun q => M * ‖fderiv ℝ ζ q‖) (volume.restrict O) := by
    refine (Continuous.integrable_of_hasCompactSupport (μ := volume)
      (continuous_const.mul hfd.norm) ?_).restrict
    exact (hζc.fderiv ℝ).norm.mul_left
  refine tendsto_integral_of_dominated_convergence (fun q => M * ‖fderiv ℝ ζ q‖)
    (fun n => ?_) hbound (fun n => ?_) ?_
  · exact (hfd.clm_apply (lggMollify_contDiff (lggBump E n) hj).continuous).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun q => ?_)
    by_cases hq : q ∈ tsupport ζ
    · calc ‖fderiv ℝ ζ q (lggMollify (lggBump E n) j q)‖
          ≤ ‖fderiv ℝ ζ q‖ * ‖lggMollify (lggBump E n) j q‖ := (fderiv ℝ ζ q).le_opNorm _
        _ ≤ ‖fderiv ℝ ζ q‖ * M := mul_le_mul_of_nonneg_left (hM n q hq) (norm_nonneg _)
        _ = M * ‖fderiv ℝ ζ q‖ := mul_comm _ _
    · have h0 : fderiv ℝ ζ q = 0 := by
        by_contra h
        exact hq (support_fderiv_subset ℝ h)
      simp [h0]
  · refine Filter.Eventually.of_forall (fun q => ?_)
    exact ((fderiv ℝ ζ q).continuous.tendsto _).comp (lgg_mollify_tendsto hj q)

/-- Boundary term of the localized identity: convergence of the mollified boundary fluxes. -/
private theorem lgg_boundary_tendsto {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (O : Set E) (hO : GKEK.IsC1Domain O hm) (ν : E → E) (hν : LggNormalField (m := m) O ν)
    {j : E → E} (hj : Continuous j)
    (ζ : E → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    Tendsto (fun n => ∫ q in frontier O, ζ q * inner ℝ (lggMollify (lggBump E n) j q) (ν q)
        ∂μHE[m]) atTop
      (𝓝 (∫ q in frontier O, ζ q * inner ℝ (j q) (ν q) ∂μHE[m])) := by
  obtain ⟨M, hM0, hM⟩ := lgg_mollify_norm_le hj (tsupport ζ) hζc
  have hbound : Integrable (fun q => M * ‖ζ q‖) (μHE[m].restrict (frontier O)) :=
    (lgg_boundary_abs_integrable hm O hO ν hν ζ hζ hζc).const_mul M
  refine tendsto_integral_of_dominated_convergence (fun q => M * ‖ζ q‖)
    (fun n => ?_) hbound (fun n => ?_) ?_
  · have hmc := lggMollify_contDiff (lggBump E n) hj
    have hX : ContDiff ℝ 1 (fun x => ζ x • lggMollify (lggBump E n) j x) :=
      (hζ.smul hmc).of_le (by simp)
    have hXs : HasCompactSupport (fun x => ζ x • lggMollify (lggBump E n) j x) :=
      hζc.smul_right
    have := (GKEK.Internal.Std.gaussGreenBoundaryIntegrable hm O hO _ hX hXs ν
      (fun x hx => (hν x hx).2)).aestronglyMeasurable
    simpa [real_inner_smul_left] using this
  · refine (ae_restrict_iff' isClosed_frontier.measurableSet).2
      (Filter.Eventually.of_forall (fun q hq => ?_))
    by_cases hz : ζ q = 0
    · simp [hz]
    · have hqs : q ∈ tsupport ζ := subset_tsupport _ hz
      calc ‖ζ q * inner ℝ (lggMollify (lggBump E n) j q) (ν q)‖
          = ‖ζ q‖ * ‖inner ℝ (lggMollify (lggBump E n) j q) (ν q)‖ := norm_mul _ _
        _ ≤ ‖ζ q‖ * (‖lggMollify (lggBump E n) j q‖ * ‖ν q‖) :=
          mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ ‖ζ q‖ * (M * 1) := by
          rw [(hν q hq).1]
          exact mul_le_mul_of_nonneg_left (by simpa using hM n q hqs) (norm_nonneg _)
        _ = M * ‖ζ q‖ := by ring
  · refine Filter.Eventually.of_forall (fun q => ?_)
    exact ((lgg_mollify_tendsto hj q).inner tendsto_const_nhds).const_mul (ζ q)

/-- The localized Gauss–Green identity in a general finite-dimensional inner product space,
for a fixed chart-normal field `ν`. -/
private theorem lgg_core {m : ℕ} (hm : Module.finrank ℝ E = m + 1)
    (O : Set E) (hO : GKEK.IsC1Domain O hm) (ν : E → E) (hν : LggNormalField (m := m) O ν)
    {j : E → E} (hj : Continuous j) (α β : Measure E) [IsFiniteMeasure α] [IsFiniteMeasure β]
    (KA KB : Set E) (hKA : IsCompact KA) (hKAO : KA ⊆ O) (hα : α KAᶜ = 0)
    (hKB : IsCompact KB) (hKBO : KB ⊆ (closure O)ᶜ) (hβ : β KBᶜ = 0)
    (hdiv : ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      -∫ q, inner ℝ (j q) (gradient f q) ∂volume = (∫ q, f q ∂α) - ∫ q, f q ∂β)
    (ζ : E → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    (∫ q in O, ζ q ∂α) - ∫ q in O, ζ q ∂β =
      ∫ q in frontier O, ζ q * inner ℝ (j q) (ν q) ∂μHE[m] -
        ∫ q in O, inner ℝ (j q) (gradient ζ q) ∂volume := by
  have hMα := lgg_measure_tendsto_inside O hO.1 ζ hζ.continuous hζc α KA hKA hKAO hα
  have hMβ : Tendsto (fun n => ∫ q in O, ζ q *
      ∫ y, (lggBump E n).normed (volume : Measure E) (q - y) ∂β) atTop (𝓝 0) :=
    tendsto_const_nhds.congr'
      ((lgg_measure_eventually_zero_outside O ζ hζ.continuous hζc β KB hKB hKBO hβ).mono
        (fun n hn => hn.symm))
  have hV := lgg_volume_tendsto O hj ζ hζ hζc
  have hB := lgg_boundary_tendsto hm O hO ν hν hj ζ hζ hζc
  have hstep := fun n => lgg_step hm O hO ν hν hj α β hdiv ζ hζ hζc (lggBump E n)
  have hlim : Tendsto (fun n => ((∫ q in O, ζ q *
        ∫ y, (lggBump E n).normed (volume : Measure E) (q - y) ∂α) -
      ∫ q in O, ζ q * ∫ y, (lggBump E n).normed (volume : Measure E) (q - y) ∂β) +
      ∫ q in O, fderiv ℝ ζ q (lggMollify (lggBump E n) j q)) atTop
      (𝓝 (((∫ y, ζ y ∂α) - 0) + ∫ q in O, fderiv ℝ ζ q (j q))) :=
    (hMα.sub hMβ).add hV
  have hlim2 := hB
  simp_rw [← hstep] at hlim2
  have heq := tendsto_nhds_unique hlim hlim2
  have hαO : α.restrict O = α := Measure.restrict_eq_self_of_ae_mem (by
    have : ∀ᵐ y ∂α, y ∈ KA := by rw [ae_iff]; exact hα
    exact this.mono (fun y hy => hKAO hy))
  have hβO : β.restrict O = 0 := by
    refine Measure.restrict_eq_zero.2 (measure_mono_null (show O ⊆ KBᶜ from fun y hy hyB => ?_) hβ)
    exact (hKBO hyB) (subset_closure hy)
  have hgrad : ∀ q, inner ℝ (j q) (gradient ζ q) = fderiv ℝ ζ q (j q) := fun q => by
    rw [real_inner_comm, inner_gradient_left]
  simp_rw [hgrad]
  rw [hαO, hβO]
  simp only [integral_zero_measure, sub_zero] at heq ⊢
  linarith

end LggGeneric

section LggTerminal

variable {d : ℕ}

private theorem lgg_phase_q_continuous :
    Continuous (GKEK.Phase.q : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).1)
  exact continuous_fst.comp
    (WithLp.prod_continuous_ofLp (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d))

private theorem lgg_phase_p_continuous :
    Continuous (GKEK.Phase.p : GKEK.Phase d → GKEK.Pos d) := by
  change Continuous (fun x : GKEK.Phase d => (WithLp.ofLp x).2)
  exact continuous_snd.comp
    (WithLp.prod_continuous_ofLp (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d))

private theorem lgg_tilted_closed (q₀ : GKEK.Pos d) (θ r : ℝ) :
    IsClosed (GKEK.tiltedEllipsoid q₀ θ r) := by
  have hq := lgg_phase_q_continuous (d := d)
  have hp := lgg_phase_p_continuous (d := d)
  have h1 : Continuous (fun x : GKEK.Phase d => x.q - q₀) := hq.sub continuous_const
  have h2 : Continuous (fun x : GKEK.Phase d => θ • (x.q - q₀)) :=
    (continuous_const : Continuous (fun _ : GKEK.Phase d => θ)).smul h1
  have h3 : Continuous (fun x : GKEK.Phase d => x.p + θ • (x.q - q₀)) := hp.add h2
  have hc : Continuous (fun x : GKEK.Phase d =>
      ‖x.q - q₀‖ ^ 2 + ‖x.p + θ • (x.q - q₀)‖ ^ 2) :=
    (h1.norm.pow 2).add (h3.norm.pow 2)
  exact isClosed_le hc continuous_const

private theorem lgg_tilted_compact (q₀ : GKEK.Pos d) (θ r : ℝ) :
    IsCompact (GKEK.tiltedEllipsoid q₀ θ r) := by
  have hK : IsCompact ((fun p : GKEK.Pos d × GKEK.Pos d => (WithLp.toLp 2 p : GKEK.Phase d)) ''
      (closedBall q₀ |r| ×ˢ closedBall (0 : GKEK.Pos d) (|r| + |θ| * |r|))) :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
      (WithLp.prod_continuous_toLp (p := 2) (α := GKEK.Pos d) (β := GKEK.Pos d))
  refine hK.of_isClosed_subset (lgg_tilted_closed q₀ θ r) (fun (x : GKEK.Phase d) hx => ?_)
  have hx' : ‖x.q - q₀‖ ^ 2 + ‖x.p + θ • (x.q - q₀)‖ ^ 2 ≤ r ^ 2 := hx
  have h1 : ‖x.q - q₀‖ ≤ |r| := by
    have : ‖x.q - q₀‖ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg ‖x.p + θ • (x.q - q₀)‖]
    have := sq_le_sq.1 this
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  have h2 : ‖x.p + θ • (x.q - q₀)‖ ≤ |r| := by
    have : ‖x.p + θ • (x.q - q₀)‖ ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg ‖x.q - q₀‖]
    have := sq_le_sq.1 this
    rwa [abs_of_nonneg (norm_nonneg _)] at this
  refine ⟨WithLp.ofLp x, ⟨?_, ?_⟩, WithLp.toLp_ofLp 2 x⟩
  · rw [mem_closedBall, dist_eq_norm]; exact h1
  · rw [mem_closedBall, dist_zero_right]
    calc ‖x.p‖ = ‖(x.p + θ • (x.q - q₀)) - θ • (x.q - q₀)‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x.p + θ • (x.q - q₀)‖ + ‖θ • (x.q - q₀)‖ := norm_sub_le _ _
      _ ≤ |r| + |θ| * |r| := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add h2 (mul_le_mul_of_nonneg_left h1 (abs_nonneg θ))

private theorem lgg_terminal_isCompact {U : GKEK.Pos d → ℝ} {lam : ℝ} {q₀ : GKEK.Pos d}
    {A : Set (GKEK.Phase d)} (hA : GKEK.IsTerminal U lam q₀ A) : IsCompact A := by
  obtain ⟨θ, r, -, -, rfl⟩ := hA.1
  exact lgg_tilted_compact q₀ θ r

private theorem lgg_proj_null {A : Set (GKEK.Phase d)} (hAc : IsCompact A)
    (μ : Measure (GKEK.Phase d)) (hsupp : μ (frontier A)ᶜ = 0) :
    (Measure.map GKEK.Phase.q μ) (GKEK.projQ A)ᶜ = 0 := by
  have hqcont := lgg_phase_q_continuous (d := d)
  have hKA : IsCompact (GKEK.projQ A) := hAc.image hqcont
  rw [Measure.map_apply hqcont.measurable hKA.isClosed.measurableSet.compl]
  refine measure_mono_null (show GKEK.Phase.q ⁻¹' (GKEK.projQ A)ᶜ ⊆ (frontier A)ᶜ from
    fun x hx hfr => ?_) hsupp
  exact hx ⟨x, hAc.isClosed.frontier_subset hfr, rfl⟩

end LggTerminal

/-- The localized gauss green step in the proof of Lemma (sh:lem:current): for every admissible
one-sided `C¹` cut `O`, one outward unit normal `ν` (chosen before the cutoffs) satisfies the
localized Gauss–Green identity for the selected saddle current against every compactly supported
smooth cutoff `ζ`, with no global area-finiteness premise. -/
theorem cuspLocalizedGaussGreen {d : ℕ} (hd : Module.finrank ℝ (Pos d) = (d - 1) + 1)
    (U : Pos d → ℝ) (qa qb : Pos d) (hstand : GKEK.Standing U qa qb) (lam γ ε : ℝ)
    (hlam : lam < GKEK.Raw.commHeight U (Phase.mk qa 0) (Phase.mk qb 0))
    (hlevel : GKEK.IsLevel U qa qb lam) (hγ : 0 < γ) (hε : 0 < ε) (A B : Set (Phase d))
    (hA : GKEK.IsTerminal U lam qa A) (hB : GKEK.IsTerminal U lam qb B) (hAB : Disjoint A B)
    (μA μB : Measure (Phase d)) (hμAfin : IsFiniteMeasure μA) (hμBfin : IsFiniteMeasure μB)
    (hμAsupp : μA ((frontier A)ᶜ) = 0) (hμBsupp : μB ((frontier B)ᶜ) = 0)
    (hdiv : ∀ f, ContDiff ℝ ∞ f → HasCompactSupport f →
      -∫ q, inner ℝ ((cuspCurrentData U ε
        (GKEK.Internal.Wells.selectedForwardPotential U γ ε A B)).current q)
          (gradient f q) ∂volume =
        (∫ q, f q ∂(Measure.map Phase.q μA)) - ∫ q, f q ∂(Measure.map Phase.q μB)) :
    let h := GKEK.Internal.Wells.selectedForwardPotential U γ ε A B
    let j := (cuspCurrentData U ε h).current
    ∀ O, IsOpen O → GKEK.IsC1Domain O hd → GKEK.projQ A ⊆ O → GKEK.projQ B ⊆ (closure O)ᶜ →
      ∃ ν, CuspOutwardUnitNormal O hd ν ∧
        ∀ (ζ : (Pos d → ℝ)), ContDiff ℝ ∞ ζ → HasCompactSupport ζ →
          (∫ q in O, ζ q ∂(Measure.map Phase.q μA)) -
              ∫ q in O, ζ q ∂(Measure.map Phase.q μB) =
            ∫ q in frontier O, ζ q * inner ℝ (j q) (ν q) ∂μHE[d - 1] -
              ∫ q in O, inner ℝ (j q) (gradient ζ q) ∂volume := by
  have _ := hlam -- source premise; the argument does not use it beyond `hlevel`
  intro h j O hO hC1 hAO hBO
  have hhalf := cuspCurrentHalfGaussian U qa qb hstand lam γ ε hlevel A B hA hB hAB hγ hε
  have hjcont : Continuous j := hhalf.2.2.2.1
  have hqcont := lgg_phase_q_continuous (d := d)
  have hAc := lgg_terminal_isCompact hA
  have hBc := lgg_terminal_isCompact hB
  have hKA : IsCompact (GKEK.projQ A) := hAc.image hqcont
  have hKB : IsCompact (GKEK.projQ B) := hBc.image hqcont
  have := hμAfin
  have := hμBfin
  obtain ⟨ν, hν⟩ := GKEK.Internal.Std.gaussGreenNormalField hd O hC1
  refine ⟨ν, ?_, ?_⟩
  · intro x hx
    obtain ⟨Ψ, h', hh', V, hV, hchart⟩ := hC1.2 x hx
    refine ⟨Ψ, h', hh', V, hV, hchart, ?_⟩
    rw [(hν x hx).2 Ψ h' V hV hh' hchart]
    have hnorm : ∀ v : GKEK.Chart (d - 1), ‖Ψ.linear.symm v‖ = ‖v‖ := fun v =>
      Ψ.linearIsometryEquiv.symm.norm_map v
    rw [hnorm]
    rfl
  · intro ζ hζ hζc
    exact lgg_core hd O hC1 ν hν hjcont _ _ _ _ hKA hAO
      (lgg_proj_null hAc μA hμAsupp) hKB hBO (lgg_proj_null hBc μB hμBsupp) hdiv ζ hζ hζc

end GKEK.Internal.Cusp

end
